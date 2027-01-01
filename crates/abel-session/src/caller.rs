//! Components through which the host makes async calls that it can cancel.
//!
//! Once the host has called a function of a component, it can't cancel the call. A
//! component can cancel the calls that it makes, though. So for each interface with async
//! functions there is a small component with similar functions. Each of them calls the
//! real one, and at the same time `stop`, which the host provides. `stop` returns only if
//! the call must be cancelled. The one that is still running after the other is cancelled.
//!
//! Another kind of component calls functions that aren't async, because the host can call
//! those of a component, but not those that it defines for one.
//!
//! Such a component never looks at the values that it passes on. Results are returned as
//! a list with one item, or none if the call was cancelled, because a list is only the
//! address of what the call left in memory. Arguments that have to be in memory are passed
//! as a list too.

use crate::asm::{Code, Func, Global, Local, Module};
use abel_wit::Packages;
use std::collections::BTreeMap;
use std::fmt::Write;
use wasm_encoder::Instruction;
use wasm_encoder::ValType::{self, I32};
use wasmtime::{Result, format_err};
use wit_component::{ComponentEncoder, StringEncoding, embed_component_metadata};
use wit_parser::abi::{AbiVariant, FlatTypes, WasmSignature, WasmType};
use wit_parser::{
    Function, FunctionKind, Handle, Int, Resolve, SizeAlign, Type, TypeDefKind, TypeId, TypeOwner,
    WorldItem,
};

/// The interface of `stop`.
pub const SIGNAL: &str = "abel:caller/signal";
/// The module of functions that belong to a world.
const ROOT: &str = "$root";

pub struct Caller {
    pub bytes: Vec<u8>,
    /// The interface that it exports.
    pub interface: String,
    pub functions: BTreeMap<String, Shape>,
}

/// How to call one of its functions. The first argument is the number of the call.
#[derive(Clone, Copy, Debug)]
pub struct Shape {
    /// Its functions have numbers, because not every name can be used again, such as those of methods.
    number: usize,
    /// Whether the others are in a list with one tuple.
    pub in_memory: bool,
    /// Whether the item in the resulting list means something.
    pub has_result: bool,
}

impl Shape {
    /// The name of the function for it.
    pub fn name(&self) -> String {
        format!("call{}", self.number)
    }
}

/// The names of types that belong to interfaces, by those and their names there.
#[derive(Default)]
pub struct Names {
    all: BTreeMap<(String, String), String>,
    pub has_resources: bool,
}

impl Names {
    /// What makes the names known to an interface or world.
    pub fn uses(&self) -> String {
        let all = self.all.iter();
        all.map(|((interface, name), own)| format!("  use {interface}.{{%{name} as {own}}};\n"))
            .collect()
    }

    /// Writes a type in WIT, or returns `None` for one that Abel can't pass.
    pub fn show(&mut self, resolve: &Resolve, ty: &Type) -> Option<String> {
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
            TypeDefKind::Handle(Handle::Own(id)) => self.show(resolve, &Type::Id(*id))?,
            TypeDefKind::Handle(Handle::Borrow(id)) => {
                format!("borrow<{}>", self.show(resolve, &Type::Id(*id))?)
            }
            TypeDefKind::Record(_)
            | TypeDefKind::Variant(_)
            | TypeDefKind::Enum(_)
            | TypeDefKind::Flags(_)
            | TypeDefKind::Resource => {
                self.has_resources |= matches!(def.kind, TypeDefKind::Resource);
                let TypeOwner::Interface(interface) = def.owner else { return None };
                let key = (resolve.id_of(interface)?, def.name.clone()?);
                let next = format!("t{}", self.all.len());
                self.all.entry(key).or_insert(next).clone()
            }
            _ => return None,
        })
    }
}

fn is_free(function: &Function) -> bool {
    matches!(function.kind, FunctionKind::Freestanding | FunctionKind::AsyncFreestanding)
}

pub fn core_type(ty: &WasmType) -> ValType {
    match ty {
        WasmType::I64 | WasmType::PointerOrI64 => ValType::I64,
        WasmType::F32 => ValType::F32,
        WasmType::F64 => ValType::F64,
        WasmType::I32 | WasmType::Pointer | WasmType::Length => ValType::I32,
    }
}

/// The functions that can be imported from an interface or, without one, a world.
pub fn functions_of<'r>(resolve: &'r Resolve, module: &str) -> Vec<&'r Function> {
    let mut found: Vec<&Function> = Vec::new();
    if module == ROOT {
        let items = resolve.worlds.iter().flat_map(|(_, world)| world.imports.values());
        for item in items {
            if let WorldItem::Function(function) = item
                && found.iter().all(|known| known.name != function.name)
            {
                found.push(function);
            }
        }
    } else {
        let is_same = |id| resolve.id_of(id).as_deref() == Some(module);
        let interface = resolve.interfaces.iter().find(|(id, _)| is_same(*id));
        found.extend(interface.iter().flat_map(|(_, interface)| interface.functions.values()));
    }
    found
}

/// Imports the function that drops a resource.
fn drop_function(resolve: &Resolve, module: &mut Module, mut id: TypeId) -> Option<Func> {
    while let TypeDefKind::Type(Type::Id(other)) = resolve.types[id].kind {
        id = other;
    }
    let def = &resolve.types[id];
    let TypeOwner::Interface(interface) = def.owner else { return None };
    let name = format!("[resource-drop]{}", def.name.as_ref()?);
    Some(module.import(&resolve.id_of(interface)?, &name, &[I32], &[]))
}

/// Drops what the arguments of a call own if it was cancelled before it started.
struct Dropper<'a> {
    resolve: &'a Resolve,
    sizes: &'a SizeAlign,
    /// The module and name of the function that is called.
    function: (&'a str, &'a str),
    module: &'a mut Module,
    /// How many streams and futures came before, which are numbered.
    channels: usize,
    /// Where the arguments are, in a local.
    args: Local,
    /// Whether they are laid out as in memory. Otherwise each of the flat ones has eight bytes.
    in_memory: bool,
    code: Code,
}

impl Dropper<'_> {
    fn flat_size(&self, ty: &Type) -> usize {
        let mut storage = [WasmType::I32; 64];
        let mut parts = FlatTypes::new(&mut storage);
        match self.resolve.push_flat(ty, &mut parts) {
            true => 8 * parts.to_vec().len(),
            false => 0,
        }
    }

    fn fields(&mut self, types: &[Type], mut at: usize) {
        let offsets: Vec<_> = self.sizes.field_offsets(types).into_iter().map(|(o, _)| o).collect();
        for (ty, offset) in types.iter().zip(offsets) {
            if self.in_memory {
                self.add(ty, at + offset.size_wasm32());
            } else {
                self.add(ty, at);
                at += self.flat_size(ty);
            }
        }
    }

    fn cases(&mut self, tag: Int, cases: &[Option<Type>], at: usize) {
        let payload = match self.in_memory {
            true => {
                at + self.sizes.payload_offset(tag, cases.iter().map(Option::as_ref)).size_wasm32()
            }
            false => at + 8,
        };
        let tag = match (self.in_memory, tag) {
            (true, Int::U8) => 1,
            (true, Int::U16) => 2,
            _ => 4,
        };
        let args = self.args;
        for (index, ty) in cases.iter().enumerate() {
            let Some(ty) = ty else { continue };
            let mut code = std::mem::take(&mut self.code);
            code.when_needed(
                |code| _ = code.load_sized(args, at as u32, tag).number(index as i32).equals(),
                |code| {
                    std::mem::swap(code, &mut self.code);
                    self.add(ty, payload);
                    std::mem::swap(code, &mut self.code);
                },
            );
            self.code = code;
        }
    }

    fn drop(&mut self, function: Func, at: usize) {
        self.code.load(self.args, at as u32).call(function);
    }

    /// Adds the code for a value at an address.
    fn add(&mut self, ty: &Type, at: usize) {
        let Type::Id(id) = ty else { return };
        let resolve = self.resolve;
        match &resolve.types[*id].kind {
            TypeDefKind::Type(ty) => self.add(ty, at),
            TypeDefKind::Handle(Handle::Own(id)) => {
                if let Some(function) = drop_function(resolve, self.module, *id) {
                    self.drop(function, at);
                }
            }
            kind @ (TypeDefKind::Stream(_) | TypeDefKind::Future(_)) => {
                let kind = if matches!(kind, TypeDefKind::Stream(_)) { "stream" } else { "future" };
                let (module, name) = self.function;
                let name = format!("[{kind}-drop-readable-{}]{name}", self.channels);
                self.channels += 1;
                let function = self.module.import(module, &name, &[I32], &[]);
                self.drop(function, at);
            }
            TypeDefKind::Record(record) => {
                self.fields(&record.fields.iter().map(|field| field.ty).collect::<Vec<_>>(), at);
            }
            TypeDefKind::Tuple(tuple) => self.fields(&tuple.types, at),
            TypeDefKind::Variant(variant) => {
                let cases: Vec<_> = variant.cases.iter().map(|case| case.ty).collect();
                self.cases(variant.tag(), &cases, at);
            }
            TypeDefKind::Option(ty) => self.cases(Int::U8, &[None, Some(*ty)], at),
            TypeDefKind::Result(result) => self.cases(Int::U8, &[result.ok, result.err], at),
            // Abel supports no others with something that must be dropped.
            _ => {}
        }
    }
}

/// The function that drops what a parameter borrows, if it is a resource.
fn borrowed(resolve: &Resolve, module: &mut Module, ty: &Type) -> Option<Func> {
    let Type::Id(id) = ty else { return None };
    match &resolve.types[*id].kind {
        TypeDefKind::Type(ty) => borrowed(resolve, module, ty),
        TypeDefKind::Handle(Handle::Borrow(id)) => drop_function(resolve, module, *id),
        _ => None,
    }
}

/// A borrowed handle, which must be dropped before the function returns. Until then, it is
/// kept after the result.
struct Borrowed {
    drop: Func,
    /// Its place in what belongs to the call.
    place: u32,
    /// Where it is in the arguments: an offset if they are in memory, or else a parameter.
    from: usize,
}

/// Makes the component for some functions of an interface, either the async ones or the
/// others, unless it has none of them. `number` tells it from others.
pub fn caller(
    packages: &Packages,
    module: &str,
    number: usize,
    is_async: bool,
    is_wanted: impl Fn(&str) -> bool,
) -> Result<Option<Caller>> {
    let resolve = packages.resolve();
    let own = format!("{}{number}", if is_async { "calls" } else { "forwards" });
    let interface = format!("abel:caller/{own}");
    let mut sizes = SizeAlign::default();
    sizes.fill(resolve);
    let (mut names, mut shapes) = (Names::default(), BTreeMap::new());
    let (mut signatures, mut imports) = (String::new(), String::new());
    let mut core = Module::default();
    let shared = Shared::new(&mut core);
    let all = functions_of(resolve, module).into_iter();
    let all = all.filter(|f| f.kind.is_async() == is_async && (module != ROOT || is_free(f)));
    for function in all.filter(|f| is_wanted(&f.name)) {
        let name = &function.name;
        let params = function.params.iter().map(|param| names.show(resolve, &param.ty));
        let params: Option<Vec<_>> = params.collect();
        let result = function.result.as_ref().map(|ty| names.show(resolve, ty));
        let (Some(params), false) = (params, result == Some(None)) else { continue };
        let result = result.flatten();
        let variant = match is_async {
            true => AbiVariant::GuestImportAsync,
            false => AbiVariant::GuestImport,
        };
        let abi = resolve.wasm_signature(variant, function);
        let shape = Shape {
            number: shapes.len(),
            in_memory: is_async && abi.indirect_params,
            has_result: result.is_some(),
        };
        let own_name = shape.name();
        let own_params = match shape.in_memory {
            true => format!("all: list<tuple<{}>>", params.join(", ")),
            false => {
                let params = params.iter().enumerate();
                params.map(|(i, ty)| format!("p{i}: {ty}")).collect::<Vec<_>>().join(", ")
            }
        };
        let item = result.as_deref().unwrap_or("u8");
        match (is_async, &result) {
            (true, _) => writeln!(
                signatures,
                "  {own_name}: async func(ticket: u32, {own_params}) -> list<{item}>;"
            )?,
            (false, Some(ty)) => writeln!(signatures, "  {own_name}: func({own_params}) -> {ty};")?,
            (false, None) => writeln!(signatures, "  {own_name}: func({own_params});")?,
        }
        if module == ROOT {
            let params = params.iter().enumerate().map(|(i, ty)| format!("p{i}: {ty}"));
            let result = result.iter().map(|ty| format!(" -> {ty}")).collect::<String>();
            let params = params.collect::<Vec<_>>().join(", ");
            let kind = if is_async { "async func" } else { "func" };
            writeln!(imports, "  import %{name}: {kind}({params}){result};")?;
        }
        let build = Build {
            resolve,
            sizes: &sizes,
            shared: &shared,
            module,
            interface: &interface,
            function,
            shape,
            abi: &abi,
        };
        build.function(&mut core, is_async);
        shapes.insert(name.clone(), shape);
    }
    if shapes.is_empty() {
        return Ok(None);
    }
    if module != ROOT {
        writeln!(imports, "  import {module};")?;
    }
    let uses = names.uses();
    let world_uses = if module == ROOT { &uses[..] } else { "" };
    let wit = format!(
        "package abel:caller;
interface signal {{ stop: async func(ticket: u32); }}
interface {own} {{\n{uses}{signatures}}}
world caller {{\n  import signal;\n{world_uses}{imports}  export {own};\n}}"
    );
    let fail = |what: &str, error: String| {
        format_err!("can't make a caller for `{module}`: {what}: {error}")
    };
    let mut resolve = resolve.clone();
    let package =
        resolve.push_source("caller.wit", &wit).map_err(|e| fail("its WIT", format!("{e:?}")))?;
    let world = resolve
        .select_world(&[package], Some("caller"))
        .map_err(|e| fail("its world", format!("{e:#}")))?;
    let mut wasm = core.finish();
    let bytes = embed_component_metadata(&mut wasm, &resolve, world, StringEncoding::UTF8)
        .and_then(|()| ComponentEncoder::default().validate(true).module(&wasm)?.encode())
        .map_err(|e| fail("encoding", format!("{e:#}")))?;
    Ok(Some(Caller { bytes, interface, functions: shapes }))
}

/// The parts of a call's block in memory. The result follows them, and then what is borrowed
/// and what must be dropped.
pub mod block {
    /// The set of what the call waits for.
    pub const SET: u32 = 0;
    /// The call itself.
    pub const TASK: u32 = 4;
    /// The call of `stop`.
    pub const STOP: u32 = 8;
    /// Whether it was cancelled before it started.
    pub const IS_UNSTARTED: u32 = 12;
    pub const RESULT: u32 = 16;
}

/// What it takes to make one function.
struct Build<'a> {
    resolve: &'a Resolve,
    sizes: &'a SizeAlign,
    shared: &'a Shared,
    /// Where the function that is called comes from.
    module: &'a str,
    /// The interface of the function that calls it.
    interface: &'a str,
    function: &'a Function,
    shape: Shape,
    abi: &'a WasmSignature,
}

impl Build<'_> {
    fn function(&self, core: &mut Module, is_async: bool) {
        let (abi, name) = (self.abi, &self.function.name);
        let mut params: Vec<_> = abi.params.iter().map(core_type).collect();
        let results: Vec<_> = abi.results.iter().map(core_type).collect();
        let lowered = if is_async { format!("[async-lower]{name}") } else { name.clone() };
        let callee_results = if is_async { &[I32][..] } else { &results };
        let callee = core.import(self.module, &lowered, &params, callee_results);
        if abi.retptr {
            // The caller's block has the result.
            params.pop();
        }

        let types: Vec<_> = self.function.params.iter().map(|param| param.ty).collect();
        let result = self.function.result.as_ref();
        let size = result.map_or(0, |ty| self.sizes.size(ty).size_wasm32()) as u32;
        let mut end = block::RESULT + size.next_multiple_of(4);
        let all_borrowed = self.borrowed(core, &types, &mut end);
        let args = end.next_multiple_of(8);
        if !is_async {
            let size = args - block::RESULT;
            self.forward(core, callee, &params, &results, &all_borrowed, size);
            return;
        }

        // What isn't borrowed is the callee's once it has started.
        let mut dropper = Dropper {
            resolve: self.resolve,
            sizes: self.sizes,
            function: (self.module, name),
            module: core,
            channels: 0,
            args: CALLBACK_ARGS,
            in_memory: abi.indirect_params,
            code: Code::default(),
        };
        dropper.fields(&types, if abi.indirect_params { 0 } else { args as usize });
        let drops = dropper.code;
        let kept = if drops.is_empty() { &[][..] } else { &params };
        let size = args + 8 * kept.len() as u32 - block::RESULT;

        let own_name = self.shape.name();
        let task_return = format!("[task-return]{own_name}");
        let export = format!("[export]{}", self.interface);
        let task_return = core.import(&export, &task_return, &[I32, I32], &[]);
        let shared = self.shared;
        // The first one is the number of the call, and a list has a length.
        let mut own_params = vec![I32];
        own_params.extend(&params);
        own_params.extend(self.shape.in_memory.then_some(I32));
        let start = core.function_of(&own_params, &[I32], |code, locals| {
            let (ticket, passed) = (locals[0], &locals[1..=params.len()]);
            let (call, status) = (code.local(), code.local());
            code.number(size as i32).call(shared.begin).set(call);
            self.keep(code, call, passed, &all_borrowed);
            for (i, ty) in kept.iter().enumerate() {
                code.store_as(*ty, call, args + 8 * i as u32, |code| code.get(passed[i]));
            }
            self.call(code, call, passed, callee);
            code.set(status);
            code.get(status).number(15).and().number(RETURNED).equals().when(|code| {
                give_back(code, call, &all_borrowed);
                code.get(call).number(block::RESULT as i32).add().number(1).call(task_return);
                code.call(shared.end).ret();
            });
            code.get(call).get(status).shift_right(4).get(ticket).call(shared.wait);
        });
        core.export(format!("[async-lift]{}#{own_name}", self.interface), start);
        let callback = core.function([I32; 3], &[I32], |code, [_, index, state]| {
            let (call, count) = (code.local(), code.local());
            let args_at = code.local();
            debug_assert_eq!(args_at.0, CALLBACK_ARGS.0);
            code.call(shared.context_get).set(call);
            code.get(state).number(RETURNED).differs().when(|code| {
                code.get(call).call(shared.keep_waiting).ret();
            });
            code.get(call).get(index).call(shared.finish).set(count);
            if !drops.is_empty() {
                code.load(call, block::IS_UNSTARTED).when(|code| {
                    match abi.indirect_params {
                        true => code.load(call, args),
                        false => code.get(call),
                    };
                    code.set(args_at).append(&drops);
                });
            }
            give_back(code, call, &all_borrowed);
            code.get(call).number(block::RESULT as i32).add().get(count).call(task_return);
            code.call(shared.end);
        });
        core.export(format!("[callback][async-lift]{}#{own_name}", self.interface), callback);
    }

    /// Makes a function that isn't async.
    fn forward(
        &self,
        core: &mut Module,
        callee: Func,
        params: &[ValType],
        results: &[ValType],
        all_borrowed: &[Borrowed],
        size: u32,
    ) {
        let (shared, in_memory) = (self.shared, self.abi.retptr);
        let own_results = if in_memory { &[I32][..] } else { results };
        let function = core.function_of(params, own_results, |code, passed| {
            let call = code.local();
            code.number(size as i32).call(shared.begin).set(call);
            self.keep(code, call, passed, all_borrowed);
            // A result that isn't in memory stays on the stack.
            self.call(code, call, passed, callee);
            give_back(code, call, all_borrowed);
            match in_memory {
                true => code.get(call).number(block::RESULT as i32).add(),
                false => code.call(shared.end).drop(),
            };
        });
        let name = format!("{}#{}", self.interface, self.shape.name());
        if in_memory {
            // It is there until the caller has read it.
            let post = core.function([I32], &[], |code, _| _ = code.call(shared.end).drop());
            core.export(format!("cabi_post_{name}"), post);
        }
        core.export(name, function);
    }

    /// The borrowed handles among the parameters. `end` is where there is room for them.
    fn borrowed(&self, core: &mut Module, types: &[Type], end: &mut u32) -> Vec<Borrowed> {
        let (mut all, mut flat) = (Vec::new(), 0);
        for (ty, (offset, _)) in types.iter().zip(self.sizes.field_offsets(types)) {
            let mut storage = [WasmType::I32; 64];
            let mut parts = FlatTypes::new(&mut storage);
            let is_flat = self.resolve.push_flat(ty, &mut parts);
            let at = flat;
            flat += if is_flat { parts.to_vec().len() } else { 0 };
            let Some(drop) = borrowed(self.resolve, core, ty) else { continue };
            let from = if self.abi.indirect_params { offset.size_wasm32() } else { at };
            all.push(Borrowed { drop, place: *end, from });
            *end += 4;
        }
        all
    }

    fn keep(&self, code: &mut Code, call: Local, passed: &[Local], all: &[Borrowed]) {
        for one in all {
            code.store(call, one.place, |code| match self.abi.indirect_params {
                true => code.load(passed[0], one.from as u32),
                false => code.get(passed[one.from]),
            });
        }
    }

    fn call(&self, code: &mut Code, call: Local, passed: &[Local], callee: Func) {
        passed.iter().for_each(|param| _ = code.get(*param));
        if self.abi.retptr {
            code.get(call).number(block::RESULT as i32).add();
        }
        code.call(callee);
    }
}

fn give_back(code: &mut Code, call: Local, all: &[Borrowed]) {
    all.iter().for_each(|one| _ = code.load(call, one.place).call(one.drop));
}

/// The local of a callback with the address of the arguments that must be dropped.
const CALLBACK_ARGS: Local = Local(5);

/// The state of a call that has returned.
pub const RETURNED: i32 = 2;
/// The state of a call that was cancelled before it started.
const CANCELLED_UNSTARTED: i32 = 3;
/// What a function returns to wait for a set, whose number is in the higher bits.
const WAIT: i32 = 2;

/// What the functions of such components have in common. Memory is free again when no call is
/// active, which suits a prompt.
pub struct Shared {
    pub set_drop: Func,
    /// Puts something in a set, or takes it out of any.
    pub join: Func,
    pub cancel: Func,
    pub drop: Func,
    pub context_get: Func,
    /// Allocates memory like `realloc`.
    pub allocate: Func,
    /// Makes the block of a call, with room for some bytes after its first parts.
    pub begin: Func,
    /// Ends a call. Returns zero, which also is what a function returns when it is done.
    pub end: Func,
    pub keep_waiting: Func,
    /// Starts to wait for a call or `stop`.
    pub wait: Func,
    /// Ends both, given which one has returned. Returns whether there is a result.
    pub finish: Func,
    /// Where free memory starts.
    pub top: Global,
    /// Where it starts when no call is active.
    pub base: Global,
}

impl Shared {
    pub fn new(core: &mut Module) -> Self {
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
        let (top, active, base) = (core.global(1024), core.global(0), core.global(1024));
        let allocate = Self::allocate(core, top);
        core.export("cabi_realloc", allocate);

        let begin = core.function([I32], &[I32], |code, [size]| {
            code.get_global(active).number(1).add().set_global(active);
            code.number(0).number(0).number(8);
            code.get(size).number(block::RESULT as i32).add().call(allocate);
        });
        let end = core.function([], &[I32], |code, []| {
            code.get_global(active).number(1).sub().set_global(active);
            code.get_global(active)
                .is_zero()
                .when(|code| _ = code.get_global(base).set_global(top));
            code.number(0);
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
        Self {
            set_drop,
            join,
            cancel,
            drop,
            context_get,
            allocate,
            begin,
            end,
            keep_waiting,
            wait,
            finish,
            top,
            base,
        }
    }

    fn allocate(core: &mut Module, top: Global) -> Func {
        use Instruction::*;
        // The bytes of memory that there are.
        let available = |code: &mut Code| {
            code.op(MemorySize(0)).op(I64ExtendI32U).op(I64Const(16)).op(I64Shl);
        };
        core.function([I32; 4], &[I32], |code, [old, old_size, align, size]| {
            let (at, end) = (code.local(), code.local_as(ValType::I64));
            code.get_global(top).get(align).number(1).sub().add();
            code.number(0).get(align).sub().and().set(at);
            code.get(at).op(I64ExtendI32U).get(size).op(I64ExtendI32U).op(I64Add).set(end);
            code.get(end);
            available(code);
            code.op(I64GtU).when(|code| {
                code.get(end).op(I64Const(0xffff)).op(I64Add);
                available(code);
                code.op(I64Sub).op(I64Const(16)).op(I64ShrU).op(I32WrapI64).op(MemoryGrow(0));
                code.number(-1).equals().when(|code| _ = code.op(Unreachable));
            });
            code.get(end).op(I32WrapI64).set_global(top);
            code.get(at).get(old).get(old_size).op(MemoryCopy { src_mem: 0, dst_mem: 0 });
            code.get(at);
        })
    }
}
