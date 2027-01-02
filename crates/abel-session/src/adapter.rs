//! Components through which a session calls functions of other components and of the host.
//!
//! The host could pass only values whose types it knew when it was compiled, or convert each one.
//! An adapter instead gets bytes: the arguments, as the session's code passed them, with everything
//! that they refer to. It adds the address at which they arrived to each address in them, and
//! calls the function. So Wasmtime reads the values there, and writes the result to the adapter's
//! memory, from which the host copies it in the same way.
//!
//! It also has what the session knows only by a number: resources, and the ends of streams and
//! futures. So the numbers in arguments and results are those of its own handles.
//!
//! Once the host has called a function of a component, it can't cancel the call. A component can
//! cancel the calls that it makes, though. So an async function of an adapter also calls `stop`,
//! which the host provides and which returns only if the call must be cancelled. The one that
//! still runs after the other is cancelled. Operations of streams and futures do the same.

use crate::asm::{Code, Func, Global, Local, Module};
use crate::copy::{Handle, Layout, Types};
use abel_compiler::layout::abi;
use abel_compiler::wit::Import;
use abel_wit::Packages;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write;
use wasm_encoder::ValType::{self, F32, F64, I32, I64};
use wasm_encoder::{Instruction, MemArg};
use wasmtime::{Result, format_err};
use wit_component::{ComponentEncoder, StringEncoding, embed_component_metadata};
use wit_parser::abi::{AbiVariant, WasmType};
use wit_parser::{
    Function, FunctionKind, Handle as OfResource, Resolve, SizeAlign, Type, TypeDefKind, TypeId,
    TypeOwner, WorldItem,
};

/// The interface of `stop`.
pub const SIGNAL: &str = "abel:adapter/signal";
/// What an adapter exports.
pub const INTERFACE: &str = "abel:adapter/adapter";
/// The module of functions that belong to a world.
pub const ROOT: &str = "$root";

/// The answer of a call that was cancelled. Nothing is left of it.
pub const CANCELLED: u32 = 0;
/// The same if it hadn't even started, so that it has taken nothing.
pub const UNSTARTED: u32 = 1;
/// The answer of a call without a result.
pub const DONE: u32 = 2;
/// The state of a call that has returned.
const RETURNED: i32 = 2;
/// The state of a call that was cancelled before it started.
const CANCELLED_UNSTARTED: i32 = 3;
/// What a function returns to wait for a set, whose number is in the higher bits.
const WAIT: i32 = 2;
/// Operations return this if they must wait.
const BLOCKED: i32 = -1;
/// The event for a change of a call, which for operations is that of `stop`.
const EVENT_SUBTASK: i32 = 1;

pub struct Adapter {
    pub bytes: Vec<u8>,
    pub functions: HashMap<Import, Called>,
    /// The kinds of streams and futures that it has.
    pub sources: Vec<Source>,
    /// How many kinds of resources it has.
    pub resources: usize,
}

/// A function that an adapter calls.
pub struct Called {
    /// The adapter's functions have numbers, because not every name can be used again.
    number: usize,
    /// How the session passes the arguments, and how many core values they are.
    pub params: Layout,
    pub count: usize,
    /// The result in memory.
    pub result: Option<Layout>,
    /// Whether it isn't a core value.
    pub is_in_memory: bool,
    /// The streams and futures in its type, in the order of their numbers.
    pub sources: Vec<usize>,
}

impl Called {
    /// The name of the adapter's function.
    pub fn name(&self) -> String {
        format!("call{}", self.number)
    }
}

/// A kind of stream or future.
pub struct Source {
    pub is_future: bool,
    /// The type of the items in WIT, if they have data.
    text: Option<String>,
    pub item: Option<Layout>,
}

impl Source {
    /// How many bytes an item has.
    pub fn size(&self) -> u32 {
        self.item.as_ref().map_or(0, |item| item.size)
    }
}

/// The names of types that belong to interfaces, by those and their names there.
#[derive(Default)]
struct Names(BTreeMap<(String, String), String>);

impl Names {
    /// What makes the names known to an interface or world.
    fn uses(&self) -> String {
        let all = self.0.iter();
        all.map(|((interface, name), own)| format!("  use {interface}.{{%{name} as {own}}};\n"))
            .collect()
    }

    /// Writes a type in WIT, or returns `None` for one that Abel can't pass.
    fn show(&mut self, resolve: &Resolve, ty: &Type) -> Option<String> {
        let Type::Id(id) = ty else {
            return match ty {
                Type::ErrorContext => None,
                _ => Some(format!("{ty:?}").to_lowercase()),
            };
        };
        let def = &resolve.types[*id];
        let mut all = |types: &[Type]| -> Option<String> {
            let all: Option<Vec<_>> = types.iter().map(|ty| self.show(resolve, ty)).collect();
            Some(all?.join(", "))
        };
        Some(match &def.kind {
            TypeDefKind::Type(ty) => self.show(resolve, ty)?,
            TypeDefKind::List(item) => format!("list<{}>", all(&[*item])?),
            TypeDefKind::Option(some) => format!("option<{}>", all(&[*some])?),
            TypeDefKind::Tuple(tuple) => format!("tuple<{}>", all(&tuple.types)?),
            TypeDefKind::Map(key, value) => format!("map<{}>", all(&[*key, *value])?),
            TypeDefKind::Result(result) => match (result.ok, result.err) {
                (None, None) => "result".into(),
                (Some(ok), None) => format!("result<{}>", all(&[ok])?),
                (None, Some(err)) => format!("result<_, {}>", all(&[err])?),
                (Some(ok), Some(err)) => format!("result<{}>", all(&[ok, err])?),
            },
            TypeDefKind::Stream(None) => "stream".into(),
            TypeDefKind::Future(None) => "future".into(),
            TypeDefKind::Stream(Some(item)) => format!("stream<{}>", all(&[*item])?),
            TypeDefKind::Future(Some(item)) => format!("future<{}>", all(&[*item])?),
            TypeDefKind::Handle(OfResource::Own(id)) => self.show(resolve, &Type::Id(*id))?,
            TypeDefKind::Handle(OfResource::Borrow(id)) => {
                format!("borrow<{}>", self.show(resolve, &Type::Id(*id))?)
            }
            TypeDefKind::Record(_)
            | TypeDefKind::Variant(_)
            | TypeDefKind::Enum(_)
            | TypeDefKind::Flags(_)
            | TypeDefKind::Resource => {
                let TypeOwner::Interface(interface) = def.owner else { return None };
                let key = (resolve.id_of(interface)?, def.name.clone()?);
                let next = format!("t{}", self.0.len());
                self.0.entry(key).or_insert(next).clone()
            }
            _ => return None,
        })
    }
}

pub fn core_type(ty: &WasmType) -> ValType {
    match ty {
        WasmType::I64 | WasmType::PointerOrI64 => I64,
        WasmType::F32 => F32,
        WasmType::F64 => F64,
        WasmType::I32 | WasmType::Pointer | WasmType::Length => I32,
    }
}

/// The functions that can be imported from an interface or, without one, a world.
pub fn functions_of<'r>(resolve: &'r Resolve, module: &str) -> Vec<&'r Function> {
    if module != ROOT {
        let is_same = |id| resolve.id_of(id).as_deref() == Some(module);
        let interface = resolve.interfaces.iter().find(|(id, _)| is_same(*id));
        return interface.iter().flat_map(|(_, interface)| interface.functions.values()).collect();
    }
    let mut found: Vec<&Function> = Vec::new();
    let items = resolve.worlds.iter().flat_map(|(_, world)| world.imports.values());
    for item in items {
        if let WorldItem::Function(function) = item
            && matches!(function.kind, FunctionKind::Freestanding | FunctionKind::AsyncFreestanding)
            && found.iter().all(|known| known.name != function.name)
        {
            found.push(function);
        }
    }
    found
}

/// The interface and name of a resource, which can have other names elsewhere.
pub fn resource(resolve: &Resolve, mut id: TypeId) -> Option<(String, String)> {
    while let TypeDefKind::Type(Type::Id(other)) = resolve.types[id].kind {
        id = other;
    }
    let def = &resolve.types[id];
    let TypeOwner::Interface(interface) = def.owner else { return None };
    Some((resolve.id_of(interface)?, def.name.clone()?))
}

/// Whether it is a future, and what it has: as text and as a type.
type Items = (bool, Option<String>, Option<Type>);

/// The kinds of handles in the functions of an adapter, in the order in which they were found.
struct Known<'a> {
    resolve: &'a Resolve,
    names: RefCell<Names>,
    /// For each stream and future whether it is a future, and its items.
    sources: RefCell<Vec<Items>>,
    resources: RefCell<Vec<(String, String)>>,
}

impl Known<'_> {
    fn handle(&self, kind: &TypeDefKind) -> Option<Handle> {
        let resource = |id| {
            let found = resource(self.resolve, id)?;
            let mut all = self.resources.borrow_mut();
            let known = all.iter().position(|one| *one == found);
            Some(known.unwrap_or_else(|| {
                all.push(found);
                all.len() - 1
            }))
        };
        let (is_future, item) = match kind {
            TypeDefKind::Handle(OfResource::Own(id)) => return Some(Handle::Own(resource(*id)?)),
            TypeDefKind::Handle(OfResource::Borrow(id)) => {
                return Some(Handle::Borrow(resource(*id)?));
            }
            TypeDefKind::Stream(item) => (false, item),
            TypeDefKind::Future(item) => (true, item),
            _ => return None,
        };
        let text = match item {
            Some(ty) => Some(self.names.borrow_mut().show(self.resolve, ty)?),
            None => None,
        };
        let mut all = self.sources.borrow_mut();
        let known = all.iter().position(|(kind, known, _)| (*kind, known) == (is_future, &text));
        Some(Handle::End(known.unwrap_or_else(|| {
            all.push((is_future, text, *item));
            all.len() - 1
        })))
    }
}

/// Makes an adapter for some functions. Those with types that Abel can't pass are left out. If
/// there are no others, this returns `None`.
pub fn adapter(packages: &Packages, all: &[(String, &Function)]) -> Result<Option<Adapter>> {
    let resolve = packages.resolve();
    let mut sizes = SizeAlign::default();
    sizes.fill(resolve);
    let known = Known {
        resolve,
        names: RefCell::default(),
        sources: RefCell::default(),
        resources: RefCell::default(),
    };
    let handle = |kind: &TypeDefKind| known.handle(kind);
    let types = Types { resolve, sizes: &sizes, handle: &handle };

    let mut core = Module::default();
    let common = Common::new(&mut core);
    let mut functions = HashMap::new();
    let (mut signatures, mut imports) = (String::new(), String::new());
    let (mut modules, mut of_world) = (BTreeSet::new(), Names::default());
    for (module, function) in all {
        let mut shown = Names::default();
        let mut is_known = |ty: &Type| shown.show(resolve, ty).is_some();
        if !function.params.iter().map(|p| &p.ty).chain(&function.result).all(&mut is_known) {
            continue;
        }
        let (number, is_async) = (functions.len(), function.kind.is_async());
        let params: Vec<_> = function.params.iter().map(|param| param.ty).collect();
        let max = if is_async { abi::MAX_ASYNC_PARAMS } else { abi::MAX_PARAMS };
        let (params, count) = types.params(&params, max)?;
        let result = function.result.map(|ty| types.layout(&ty, false)).transpose()?;
        let flat = function.result.map_or(0, |ty| types.flat_count(&ty));
        let sources = function.find_futures_and_streams(resolve).into_iter().map(|id| match known
            .handle(&resolve.types[id].kind)
        {
            Some(Handle::End(source)) => source,
            _ => unreachable!("its type is known"),
        });
        let called = Called {
            number,
            params,
            count,
            result,
            is_in_memory: if is_async { flat > 0 } else { flat > 1 },
            sources: sources.collect(),
        };
        let size = called.result.as_ref().map_or(0, |result| result.size);
        let passed = "passed: list<u8>, addresses: u32, count: u32, freed-at: u32, freed: u32";
        if is_async {
            writeln!(signatures, "  call{number}: async func(ticket: u32, {passed}) -> u64;")?;
            call(&mut core, &common, resolve, (module, function), number, size);
        } else {
            writeln!(signatures, "  call{number}: func({passed}) -> u64;")?;
            forward(&mut core, &common, resolve, (module, function), number, size);
        }
        if module == ROOT {
            let mut show = |ty: &Type| of_world.show(resolve, ty).expect("it is known");
            let params = function.params.iter().enumerate();
            let params: Vec<_> = params.map(|(i, p)| format!("p{i}: {}", show(&p.ty))).collect();
            let result = function.result.iter().map(|ty| format!(" -> {}", show(ty)));
            let (params, result) = (params.join(", "), result.collect::<String>());
            let kind = if is_async { "async func" } else { "func" };
            writeln!(imports, "  import %{}: {kind}({params}){result};", function.name)?;
        } else {
            modules.insert(module.clone());
        }
        let name = function.name.clone();
        functions.insert(Import { module: module.clone(), name, suspends: is_async }, called);
    }
    if functions.is_empty() {
        return Ok(None);
    }

    let mut sources = Vec::new();
    // The items of one can have others.
    loop {
        let next = known.sources.borrow().get(sources.len()).cloned();
        let Some((is_future, text, item)) = next else { break };
        let item = item.map(|ty| types.layout(&ty, false)).transpose()?;
        sources.push(Source { is_future, text, item });
    }
    for (number, source) in sources.iter().enumerate() {
        let kind = if source.is_future { "future" } else { "stream" };
        let ty = source.text.as_ref().map_or(kind.to_owned(), |item| format!("{kind}<{item}>"));
        writeln!(
            signatures,
            "  adopt{number}: func(end: {ty}) -> u32;
  release{number}: func(handle: u32) -> {ty};
  make{number}: func() -> u64;
  read{number}: async func(ticket: u32, handle: u32, count: u32, freed-at: u32, freed: u32) -> u64;
  write{number}: async func(ticket: u32, passed: list<u8>, addresses: u32, count: u32,
    freed-at: u32, freed: u32, handle: u32, items: u32) -> u64;
  drop-reader{number}: func(handle: u32);
  drop-writer{number}: func(handle: u32);"
        )?;
        channel(&mut core, &common, number, source);
    }
    let resources = known.resources.borrow();
    for (number, (module, name)) in resources.iter().enumerate() {
        let drop = core.import(module, &format!("[resource-drop]{name}"), &[I32], &[]);
        pass_on(&mut core, &format!("drop{number}"), drop);
        writeln!(signatures, "  drop{number}: func(handle: u32);")?;
        modules.insert(module.clone());
    }
    imports.extend(modules.iter().map(|module| format!("  import {module};\n")));
    let wit = format!(
        "package abel:adapter;
interface signal {{ stop: async func(ticket: u32); }}
interface adapter {{\n{}  memory: func(freed-at: u32, freed: u32) -> list<u8>;\n{signatures}}}
world adapting {{\n  import signal;\n{}{imports}  export adapter;\n}}",
        known.names.borrow().uses(),
        of_world.uses(),
    );
    let fail = |what: &str, error: String| {
        let (module, _) = &all[0];
        format_err!("can't make an adapter for `{module}`: {what}: {error}")
    };
    let mut resolve = resolve.clone();
    let package =
        resolve.push_source("adapter.wit", &wit).map_err(|e| fail("its WIT", format!("{e:?}")))?;
    let world = resolve
        .select_world(&[package], Some("adapting"))
        .map_err(|e| fail("its world", format!("{e:#}")))?;
    let mut wasm = core.finish();
    let bytes = embed_component_metadata(&mut wasm, &resolve, world, StringEncoding::UTF8)
        .and_then(|()| ComponentEncoder::default().validate(true).module(&wasm)?.encode())
        .map_err(|e| fail("encoding", format!("{e:#}")))?;
    Ok(Some(Adapter { bytes, functions, sources, resources: resources.len() }))
}

/// Memory is a list of arenas, each with a header. New blocks follow each other in one of them, and
/// each arena counts its blocks. Once it has none, all of it is free again. So a call that stays
/// open for long keeps only its own arena.
///
/// The host counts the blocks of a result, which is easy while it copies them, and says so with the
/// next call. A call just for that would take as long as a small call itself.
pub mod arena {
    /// Where the address of the first one is.
    pub const FIRST: u32 = 16;
    pub const NEXT: u32 = 0;
    pub const END: u32 = 4;
    pub const COUNT: u32 = 8;
    pub const HEADER: u32 = 16;
}

/// The parts of a call's block in memory.
mod block {
    /// The set of what the call waits for.
    pub const SET: u32 = 0;
    /// The call itself, or the end for an operation.
    pub const TASK: u32 = 4;
    /// The call of `stop`.
    pub const STOP: u32 = 8;
    /// Whether it was cancelled before it started.
    pub const IS_UNSTARTED: u32 = 12;
    /// What was passed, or zero if it was nothing.
    pub const PASSED: u32 = 16;
    pub const RESULT: u32 = 24;
}

/// Where the items of a read are, after the code of its result.
pub const ITEMS: u32 = 8;

/// The functions that all others use.
struct Common {
    set_drop: Func,
    /// Puts something in a set, or takes it out of any.
    join: Func,
    cancel: Func,
    drop: Func,
    context_get: Func,
    /// Gives up some blocks, given an address in their arena and their number.
    release: Func,
    /// Makes the block of a call, with room for a result of some size. The other parameters are the
    /// address and size of what was passed.
    begin: Func,
    /// Gives up what was passed to a call.
    forget: Func,
    keep_waiting: Func,
    /// Starts to wait for a call or `stop`.
    wait: Func,
    /// Ends both, given which one has returned. Returns whether there is a result.
    finish: Func,
    /// Adds the address of what was passed to the addresses in it.
    correct: Func,
    /// Makes the answer from an address, with the size of memory in its upper half.
    answer: Func,
}

/// The arena where the next block goes, where that is, and where the arena ends.
#[derive(Clone, Copy)]
struct Current {
    arena: Global,
    top: Global,
    end: Global,
}

fn op(code: &mut Code, all: &[Instruction<'static>]) {
    all.iter().for_each(|one| _ = code.op(one.clone()));
}

/// Puts the address of the first arena on the stack.
fn first(code: &mut Code) -> &mut Code {
    let first = MemArg { offset: arena::FIRST.into(), align: 2, memory_index: 0 };
    code.number(0).op(Instruction::I32Load(first))
}

impl Current {
    /// Lets the next blocks go to an arena that has none.
    fn change(&self, code: &mut Code, arena: Local) {
        code.get(arena).set_global(self.arena);
        code.get(arena).number(arena::HEADER as i32).add().set_global(self.top);
        code.load(arena, arena::END).set_global(self.end);
    }

    fn release(self, core: &mut Module) -> Func {
        core.function([I32; 2], &[], |code, [at, count]| {
            let arena = code.local();
            first(code).set(arena);
            code.repeat(|code| {
                code.get(arena).is_zero().when(|code| _ = code.op(Instruction::Unreachable));
                code.get(at).get(arena).op(Instruction::I32GeU);
                code.get(at).load(arena, arena::END).op(Instruction::I32LtU).and().when(|code| {
                    code.store(arena, arena::COUNT, |code| {
                        code.load(arena, arena::COUNT).get(count).sub()
                    });
                    code.load(arena, arena::COUNT).is_zero();
                    code.get(arena).get_global(self.arena).equals().and();
                    code.when(|code| self.change(code, arena));
                    code.ret();
                });
                code.load(arena, arena::NEXT).set(arena);
            });
        })
    }

    /// Makes a block that isn't empty.
    fn reserve(self, core: &mut Module) -> Func {
        use Instruction::*;
        core.function([I32], &[I32], |code, [size]| {
            let (arena, best, room) = (code.local(), code.local(), code.local());
            code.get(size).number(i32::MAX - (1 << 20)).op(I32GtU);
            code.when(|code| _ = code.op(Unreachable));
            code.get(size).number(7).add().number(-8).and().set(size);
            code.repeat(|code| {
                code.get_global(self.end).get_global(self.top).sub().get(size).op(I32GeU);
                code.when(|code| {
                    code.get_global(self.arena).set(arena);
                    code.store(arena, arena::COUNT, |code| {
                        code.load(arena, arena::COUNT).number(1).add()
                    });
                    code.get_global(self.top);
                    code.get_global(self.top).get(size).add().set_global(self.top);
                    code.ret();
                });
                // The smallest empty one that has enough room.
                code.number(0).set(best).number(-1).set(room);
                first(code).set(arena);
                code.op(Block(wasm_encoder::BlockType::Empty));
                code.repeat(|code| {
                    code.get(arena).is_zero().op(BrIf(1));
                    code.load(arena, arena::COUNT).is_zero();
                    code.load(arena, arena::END).get(arena).sub().number(arena::HEADER as i32);
                    code.sub().get(size).op(I32GeU).and();
                    code.load(arena, arena::END).get(arena).sub().get(room).op(I32LtU).and();
                    code.when(|code| {
                        code.get(arena).set(best);
                        code.load(arena, arena::END).get(arena).sub().set(room);
                    });
                    code.load(arena, arena::NEXT).set(arena);
                });
                code.op(End);
                code.get(best).is_zero().when(|code| {
                    code.get(size).number((arena::HEADER + 0xffff) as i32).add().shift_right(16);
                    code.set(room).get(room).op(MemoryGrow(0)).set(best);
                    code.get(best).number(-1).equals().when(|code| _ = code.op(Unreachable));
                    code.get(best).shift_left(16).set(best);
                    code.store(best, arena::NEXT, first);
                    code.store(best, arena::END, |code| {
                        code.get(best).get(room).shift_left(16).add()
                    });
                    code.number(0).get(best).op(I32Store(MemArg {
                        offset: arena::FIRST.into(),
                        align: 2,
                        memory_index: 0,
                    }));
                });
                self.change(code, best);
            });
            code.op(Unreachable);
        })
    }
}

impl Common {
    fn new(core: &mut Module) -> Self {
        use Instruction::{I64ExtendI32U, I64Or};
        let mut built_in = |name: &str, params: &[ValType], results: &[ValType]| {
            core.import(ROOT, name, params, results)
        };
        let set_new = built_in("[waitable-set-new]", &[], &[I32]);
        let set_drop = built_in("[waitable-set-drop]", &[I32], &[]);
        let join = built_in("[waitable-join]", &[I32, I32], &[]);
        let cancel = built_in("[subtask-cancel]", &[I32], &[I32]);
        let drop = built_in("[subtask-drop]", &[I32], &[]);
        let context_get = built_in("[context-get-0]", &[], &[I32]);
        let context_set = built_in("[context-set-0]", &[I32], &[]);
        let stop = core.import(SIGNAL, "[async-lower]stop", &[I32], &[I32]);

        let current = Current { arena: core.global(0), top: core.global(0), end: core.global(0) };
        let (reserve, release) = (current.reserve(core), current.release(core));
        let allocate = core.function([I32; 4], &[I32], |code, [old, old_size, _, size]| {
            let at = code.local();
            // Nobody writes to an empty block, and it isn't counted.
            code.number(8).set(at);
            code.get(size).when(|code| _ = code.get(size).call(reserve).set(at));
            code.get(old_size).when(|code| {
                code.get(at).get(old).get(old_size).get(size);
                code.get(old_size).get(size).op(Instruction::I32LtU).op(Instruction::Select);
                code.op(Instruction::MemoryCopy { src_mem: 0, dst_mem: 0 });
                code.get(old).number(1).call(release);
            });
            code.get(at);
        });
        core.export("cabi_realloc", allocate);

        let begin = core.function([I32; 3], &[I32], |code, [size, passed, length]| {
            let call = code.local();
            code.get(size).number(block::RESULT as i32).add().call(reserve).set(call);
            code.store(call, block::PASSED, |code| {
                code.get(passed).number(0).get(length).op(Instruction::Select)
            });
            code.get(call);
        });
        let forget = core.function([I32], &[], |code, [call]| {
            let passed = code.local();
            code.load(call, block::PASSED).set(passed);
            code.get(passed).when(|code| _ = code.get(passed).number(1).call(release));
        });
        let keep_waiting = core.function([I32], &[I32], |code, [call]| {
            code.load(call, block::SET).shift_left(4).number(WAIT).or();
        });
        let wait = core.function([I32; 3], &[I32], |code, [call, task, ticket]| {
            code.get(call).call(context_set);
            code.store(call, block::SET, |code| code.call(set_new));
            code.store(call, block::TASK, |code| code.get(task));
            // The host never returns from `stop` at once.
            code.store(call, block::STOP, |code| code.get(ticket).call(stop).shift_right(4));
            code.load(call, block::TASK).load(call, block::SET).call(join);
            code.load(call, block::STOP).load(call, block::SET).call(join);
            code.get(call).call(keep_waiting);
        });
        let finish = core.function([I32; 2], &[I32], |code, [call, done]| {
            let (other, is_stopped, state) = (code.local(), code.local(), code.local());
            code.get(done).load(call, block::STOP).equals().set(is_stopped);
            code.load(call, block::TASK).load(call, block::STOP).get(is_stopped);
            code.op(Instruction::Select).set(other);
            code.get(other).number(0).call(join);
            code.get(other).call(cancel).set(state);
            code.get(done).number(0).call(join);
            code.get(done).call(drop);
            code.get(other).call(drop);
            code.store(call, block::IS_UNSTARTED, |code| {
                code.get(is_stopped).get(state).number(CANCELLED_UNSTARTED).equals().and()
            });
            code.load(call, block::SET).call(set_drop);
            // The call can have returned before it was cancelled.
            code.get(is_stopped).is_zero().get(state).number(RETURNED).equals().or();
        });
        let correct = core.function([I32; 3], &[], |code, [passed, from, count]| {
            let (next, end, at) = (code.local(), code.local(), code.local());
            code.get(passed).get(from).add().set(next);
            code.get(next).get(count).shift_left(2).add().set(end);
            code.repeat(|code| {
                code.get(next).get(end).equals().when(|code| _ = code.ret());
                code.load(next, 0).get(passed).add().set(at);
                code.store(at, 0, |code| code.load(at, 0).get(passed).add());
                code.get(next).number(4).add().set(next);
            });
        });
        let pages = [Instruction::MemorySize(0), I64ExtendI32U];
        let answer = core.function([I32], &[I64], |code, [address]| {
            op(code, &pages);
            op(code, &[Instruction::I64Const(32), Instruction::I64Shl]);
            code.get(address);
            op(code, &[I64ExtendI32U, I64Or]);
        });
        let memory = core.function([I32; 2], &[I32], |code, [freed_at, freed]| {
            code.get(freed).when(|code| _ = code.get(freed_at).get(freed).call(release));
            // Nothing else uses this address.
            let at = code.local();
            code.number(8).set(at);
            code.store(at, 0, |code| code.number(0));
            code.store(at, 4, |code| code.op(Instruction::MemorySize(0)).shift_left(16));
            code.get(at);
        });
        core.export(format!("{INTERFACE}#memory"), memory);
        Self {
            set_drop,
            join,
            cancel,
            drop,
            context_get,
            release,
            begin,
            forget,
            keep_waiting,
            wait,
            finish,
            correct,
            answer,
        }
    }

    /// Gives up the blocks of earlier results, given their number in `all[1]`.
    fn free(&self, code: &mut Code, all: [Local; 2]) {
        code.get(all[1]).when(|code| _ = code.get(all[0]).get(all[1]).call(self.release));
    }
}

/// Exports an import that takes a handle.
fn pass_on(core: &mut Module, name: &str, import: Func) {
    let own = core.function([I32], &[], |code, [handle]| _ = code.get(handle).call(import));
    core.export(format!("{INTERFACE}#{name}"), own);
}

fn task_return(core: &mut Module, name: &str) -> Func {
    core.import(&format!("[export]{INTERFACE}"), &format!("[task-return]{name}"), &[I64], &[])
}

/// Puts the flat arguments on the stack.
fn arguments(code: &mut Code, passed: Local, types: &[ValType]) {
    for (i, ty) in types.iter().enumerate() {
        let memory = MemArg { offset: 8 * i as u64, align: 2, memory_index: 0 };
        code.get(passed).op(match ty {
            I64 => Instruction::I64Load(memory),
            F32 => Instruction::F32Load(memory),
            F64 => Instruction::F64Load(memory),
            _ => Instruction::I32Load(memory),
        });
    }
}

fn result_of(code: &mut Code, call: Local) -> &mut Code {
    code.get(call).number(block::RESULT as i32).add()
}

/// Adds the function for one that isn't async. A result that isn't in memory is the answer itself.
fn forward(
    core: &mut Module,
    common: &Common,
    resolve: &Resolve,
    (module, function): (&str, &Function),
    number: usize,
    size: u32,
) {
    let abi = resolve.wasm_signature(AbiVariant::GuestImport, function);
    let mut params: Vec<_> = abi.params.iter().map(core_type).collect();
    let results: Vec<_> = abi.results.iter().map(core_type).collect();
    let callee = core.import(module, &function.name, &params, &results);
    if abi.retptr {
        params.pop();
    }
    let own = core.function([I32; 6], &[I64], |code, all| {
        let [passed, length, from, count, freed_at, freed] = all;
        let (call, answer) = (code.local(), code.local_as(I64));
        common.free(code, [freed_at, freed]);
        code.get(passed).get(from).get(count).call(common.correct);
        if abi.retptr {
            code.number(size as i32).number(0).number(0).call(common.begin).set(call);
        }
        arguments(code, passed, &params);
        if abi.retptr {
            result_of(code, call).call(callee);
            result_of(code, call).call(common.answer);
        } else {
            code.call(callee);
            match results.first() {
                None => _ = code.op(Instruction::I64Const(0)),
                Some(&I64) => {}
                Some(&F32) => {
                    op(code, &[Instruction::I32ReinterpretF32, Instruction::I64ExtendI32U])
                }
                Some(&F64) => _ = code.op(Instruction::I64ReinterpretF64),
                Some(_) => _ = code.op(Instruction::I64ExtendI32U),
            }
        }
        code.set(answer);
        code.get(length).when(|code| _ = code.get(passed).number(1).call(common.release));
        code.get(answer);
    });
    core.export(format!("{INTERFACE}#call{number}"), own);
}

/// Adds the function for an async one.
fn call(
    core: &mut Module,
    common: &Common,
    resolve: &Resolve,
    (module, function): (&str, &Function),
    number: usize,
    size: u32,
) {
    let abi = resolve.wasm_signature(AbiVariant::GuestImportAsync, function);
    let mut params: Vec<_> = abi.params.iter().map(core_type).collect();
    let callee = core.import(module, &format!("[async-lower]{}", function.name), &params, &[I32]);
    if abi.retptr {
        params.pop();
    }
    let task_return = task_return(core, &format!("call{number}"));
    // Ends a call that has returned.
    let finish = |code: &mut Code, call: Local| {
        if abi.retptr {
            result_of(code, call).call(common.answer);
        } else {
            code.get(call).number(1).call(common.release);
            code.op(Instruction::I64Const(DONE.into()));
        }
        code.call(task_return);
    };
    let start = core.function([I32; 7], &[I32], |code, all| {
        let [ticket, passed, length, from, count, freed_at, freed] = all;
        let (call, status) = (code.local(), code.local());
        common.free(code, [freed_at, freed]);
        code.number(size as i32).get(passed).get(length).call(common.begin).set(call);
        code.get(passed).get(from).get(count).call(common.correct);
        arguments(code, passed, &params);
        if abi.retptr {
            result_of(code, call);
        }
        code.call(callee).set(status);
        code.get(status).number(15).and().number(RETURNED).equals().when(|code| {
            code.get(call).call(common.forget);
            finish(code, call);
            code.number(0).ret();
        });
        code.get(call).get(status).shift_right(4).get(ticket).call(common.wait);
    });
    core.export(format!("[async-lift]{INTERFACE}#call{number}"), start);
    let callback = core.function([I32; 3], &[I32], |code, [_, index, state]| {
        let (call, answer) = (code.local(), code.local());
        code.call(common.context_get).set(call);
        code.get(state).number(RETURNED).differs().when(|code| {
            code.get(call).call(common.keep_waiting).ret();
        });
        code.get(call).get(index).call(common.finish).set(answer);
        code.get(call).call(common.forget);
        code.get(answer).when_else(
            |code| finish(code, call),
            |code| {
                debug_assert_eq!([CANCELLED, UNSTARTED], [0, 1]);
                code.load(call, block::IS_UNSTARTED).set(answer);
                code.get(call).number(1).call(common.release);
                code.get(answer).op(Instruction::I64ExtendI32U).call(task_return);
            },
        );
        code.number(0);
    });
    core.export(format!("[callback][async-lift]{INTERFACE}#call{number}"), callback);
}

/// Adds the operations of a kind of stream or future.
fn channel(core: &mut Module, common: &Common, number: usize, source: &Source) {
    let (is_future, size) = (source.is_future, source.size());
    let kind = if is_future { "future" } else { "stream" };
    let index = if source.item.is_some() { "0" } else { "unit" };
    let module = format!("[export]{INTERFACE}");
    let new = format!("[{kind}-new-{index}]adopt{number}");
    let new = core.import(&module, &new, &[], &[I64]);
    let make = core.function([], &[I64], |code, []| _ = code.call(new));
    core.export(format!("{INTERFACE}#make{number}"), make);
    for name in ["adopt", "release"] {
        let own = core.function([I32], &[I32], |code, [handle]| _ = code.get(handle));
        core.export(format!("{INTERFACE}#{name}{number}"), own);
    }
    for (name, end) in [("drop-reader", "readable"), ("drop-writer", "writable")] {
        let drop = format!("[{kind}-drop-{end}-{index}]adopt{number}");
        let drop = core.import(&module, &drop, &[I32], &[]);
        pass_on(core, &format!("{name}{number}"), drop);
    }
    // A future has only one item, so its operations don't take a number.
    let transfer: &[_] = if is_future { &[I32; 2] } else { &[I32; 3] };
    let mut import = |name: &str| {
        let own = format!("[async-lower][{kind}-{name}-{index}]adopt{number}");
        let own = core.import(&module, &own, transfer, &[I32]);
        let cancel = format!("[{kind}-cancel-{name}-{index}]adopt{number}");
        (own, core.import(&module, &cancel, &[I32], &[I32]))
    };
    let (read, cancel_read) = import("read");
    let (write, cancel_write) = import("write");

    let own = Operation { name: format!("read{number}"), params: 5, cancel: cancel_read };
    own.add(
        core,
        common,
        |code, all, call| {
            let [_, handle, count, freed_at, freed] = all[..] else { unreachable!("it has five") };
            common.free(code, [freed_at, freed]);
            code.get(count).number(size as i32).mul().number(ITEMS as i32).add();
            code.number(0).number(0).call(common.begin).set(call);
            code.get(handle);
            result_of(code, call).number(ITEMS as i32).add();
            if !is_future {
                code.get(count);
            }
            code.call(read);
            handle
        },
        |code, call, result| {
            code.store(call, block::RESULT, |code| code.get(result));
            result_of(code, call).call(common.answer);
        },
    );
    let own = Operation { name: format!("write{number}"), params: 9, cancel: cancel_write };
    own.add(
        core,
        common,
        |code, all, call| {
            let [_, passed, length, from, count, freed_at, freed, handle, items] = all[..] else {
                unreachable!("it has nine")
            };
            common.free(code, [freed_at, freed]);
            code.number(0).get(passed).get(length).call(common.begin).set(call);
            code.get(passed).get(from).get(count).call(common.correct);
            code.get(handle).get(passed);
            if !is_future {
                code.get(items);
            }
            code.call(write);
            handle
        },
        |code, call, result| {
            code.get(call).call(common.forget);
            code.get(call).number(1).call(common.release);
            code.get(result).op(Instruction::I64ExtendI32U);
        },
    );
}

/// An operation that can wait and be cancelled.
struct Operation {
    name: String,
    /// How many parameters it has. The first one is the number of the call.
    params: usize,
    cancel: Func,
}

impl Operation {
    /// Adds its functions. `start` sets the block of the call, puts the first result on the stack and
    /// returns the handle. `finish` makes the answer from the last one.
    fn add(
        &self,
        core: &mut Module,
        common: &Common,
        start: impl FnOnce(&mut Code, &[Local], Local) -> Local,
        finish: impl Fn(&mut Code, Local, Local),
    ) {
        let task_return = task_return(core, &self.name);
        let function = core.function_of(&vec![I32; self.params], &[I32], |code, all| {
            let (call, result) = (code.local(), code.local());
            let handle = start(code, all, call);
            code.set(result);
            code.get(result).number(BLOCKED).differs().when(|code| {
                finish(code, call, result);
                code.call(task_return).number(0).ret();
            });
            code.get(call).get(handle).get(all[0]).call(common.wait);
        });
        core.export(format!("[async-lift]{INTERFACE}#{}", self.name), function);
        let callback = core.function([I32; 3], &[I32], |code, [event, _, result]| {
            let (call, stop) = (code.local(), code.local());
            code.call(common.context_get).set(call);
            code.load(call, block::STOP).set(stop);
            let leave_set = |code: &mut Code| {
                code.load(call, block::TASK).number(0).call(common.join);
                code.get(stop).number(0).call(common.join);
            };
            code.get(event).number(EVENT_SUBTASK).equals().when_else(
                |code| {
                    code.get(result).number(RETURNED).differs().when(|code| {
                        code.get(call).call(common.keep_waiting).ret();
                    });
                    leave_set(code);
                    code.load(call, block::TASK).call(self.cancel).set(result);
                },
                |code| {
                    leave_set(code);
                    code.get(stop).call(common.cancel).drop();
                },
            );
            code.get(stop).call(common.drop);
            code.load(call, block::SET).call(common.set_drop);
            finish(code, call, result);
            code.call(task_return).number(0);
        });
        core.export(format!("[callback][async-lift]{INTERFACE}#{}", self.name), callback);
    }
}
