//! A session: one store, memory and table that separately compiled core modules
//! share, with WIT imports supplied by the bridge.
//!
//! Modules import exactly the names and signatures `wit-component` expects, so the
//! same module can also be wrapped as a component.
//!
//! Wasmtime allows neither plain sync calls once async host functions are linked,
//! nor a nested event loop. The session therefore alternates two phases:
//!
//! - **Guest:** session code runs on a fiber, outside the event loop. Its host
//!   functions are async, so a sync WIT import just awaits the component call.
//! - **Events:** the event loop runs until a session task can continue. Calls and
//!   stream operations in the background only deposit their results. Session memory
//!   is written later, in the guest phase, when the event is delivered.

use crate::abi::{Abi, Heap};
use crate::forward::{self, is_async};
use std::collections::{HashMap, VecDeque};
use std::future::poll_fn;
use std::sync::Arc;
use std::task::{Poll, Waker};
use wasmtime::component::{self, Accessor, Component, Linker};
use wasmtime::error::Context as _;
use wasmtime::{
    AsContext, AsContextMut, Caller, Config, Engine, Extern, ExternType, Func, Instance, Memory,
    Module, Result, Store, StoreContextMut, Table, TypedFunc, Val, ValType, bail, format_err,
};
use wit_parser::abi::AbiVariant;
use wit_parser::{Function, InterfaceId, Type, TypeDefKind, WorldId, WorldItem};

type WitVal = component::Val;

const EVENT_SUBTASK: u32 = 1;
const EVENT_STREAM_READ: u32 = 2;
const EVENT_STREAM_WRITE: u32 = 3;
const STARTED: u32 = 1;
const RETURNED: u32 = 2;
const BLOCKED: u32 = u32::MAX;

/// What the session's modules share.
const SHARED: &str = r#"(module
  (memory (export "memory") 1)
  (table (export "table") 16 funcref)
  (global $top (mut i32) (i32.const 1024))
  (func (export "cabi_realloc")
    (param $old i32) (param $old_size i32) (param $align i32) (param $size i32) (result i32)
    (local $at i32)
    (local.set $at (i32.and
      (i32.add (global.get $top) (i32.sub (local.get $align) (i32.const 1)))
      (i32.sub (i32.const 0) (local.get $align))))
    (global.set $top (i32.add (local.get $at) (local.get $size)))
    (if (i32.gt_u (global.get $top) (i32.mul (memory.size) (i32.const 65536)))
      (then (if (i32.eq (i32.const -1) (memory.grow (i32.add (i32.const 1) (i32.div_u
          (i32.sub (global.get $top) (i32.mul (memory.size) (i32.const 65536)))
          (i32.const 65536)))))
        (then (unreachable)))))
    (memory.copy (local.get $at) (local.get $old) (local.get $old_size))
    (local.get $at)))"#;

/// Bridge data that doesn't change while guest code runs.
struct Bridge {
    abi: Abi,
    world: WorldId,
    interfaces: HashMap<InterfaceId, component::Instance>,
}

#[derive(Clone, Copy)]
struct StreamOps {
    open: component::Func,
    take: component::Func,
    create: component::Func,
    read: component::Func,
    write: component::Func,
    close: component::Func,
    close_writer: component::Func,
}

#[derive(Clone, Copy)]
enum Kind {
    Set,
    Subtask,
    /// A stream end, held by the stream component as handle `h`.
    Reader {
        ops: StreamOps,
        h: u32,
    },
    Writer {
        ops: StreamOps,
        h: u32,
    },
}

/// A finished background operation whose result hasn't reached session memory.
enum Completion {
    Call {
        func: Arc<Function>,
        result: WitVal,
        at: u32,
    },
    Read {
        elem: Type,
        items: Vec<WitVal>,
        status: u32,
        at: u32,
    },
    Write {
        code: u32,
    },
}

struct Handle {
    kind: Kind,
    /// The waitable set this handle has joined.
    set: Option<u32>,
    completion: Option<Completion>,
}

pub type TaskId = usize;

struct Task {
    context: i32,
    callback: Func,
    /// The last code the task returned; zero once it has exited.
    code: u32,
    returned: Option<WitVal>,
}

#[derive(Default)]
pub struct State {
    shared: Option<(Memory, TypedFunc<(i32, i32, i32, i32), i32>)>,
    bridge: Option<Arc<Bridge>>,
    streams: HashMap<String, StreamOps>,
    handles: Vec<Option<Handle>>,
    tasks: Vec<Task>,
    current: TaskId,
    waker: Option<Waker>,
    /// For host functions defined by tests.
    pub log: Vec<String>,
}

impl State {
    fn bridge(&self) -> Arc<Bridge> {
        self.bridge.clone().expect("session has no WIT world")
    }

    fn memory(&self) -> Memory {
        self.shared.as_ref().unwrap().0
    }

    fn insert(&mut self, kind: Kind) -> u32 {
        if self.handles.is_empty() {
            // Index 0 is never a valid handle.
            self.handles.push(None);
        }
        let handle = Some(Handle {
            kind,
            set: None,
            completion: None,
        });
        match self.handles.iter().skip(1).position(Option::is_none) {
            Some(i) => {
                self.handles[i + 1] = handle;
                i as u32 + 1
            }
            None => {
                self.handles.push(handle);
                self.handles.len() as u32 - 1
            }
        }
    }

    fn handle(&mut self, index: u32) -> Result<&mut Handle> {
        self.handles
            .get_mut(index as usize)
            .and_then(Option::as_mut)
            .ok_or_else(|| format_err!("unknown handle {index}"))
    }

    fn remove(&mut self, index: u32) -> Result<Kind> {
        let kind = self.handle(index)?.kind;
        self.handles[index as usize] = None;
        Ok(kind)
    }

    fn complete(&mut self, index: u32, completion: Completion) -> Result<()> {
        self.handle(index)?.completion = Some(completion);
        if let Some(waker) = self.waker.take() {
            waker.wake();
        }
        Ok(())
    }

    /// The handle in `set` with something to deliver, if any.
    fn ready_in(&self, set: u32) -> Option<u32> {
        self.handles
            .iter()
            .position(|h| {
                h.as_ref()
                    .is_some_and(|h| h.set == Some(set) && h.completion.is_some())
            })
            .map(|i| i as u32)
    }

    /// A task that can continue now.
    fn runnable(&self) -> Option<TaskId> {
        self.tasks.iter().position(|t| match t.code & 15 {
            1 => true,
            2 => self.ready_in(t.code >> 4).is_some(),
            _ => false,
        })
    }

    /// Handles still open, for leak checks.
    pub fn open_handles(&self) -> usize {
        self.handles.iter().flatten().count()
    }
}

/// Calls a component function with at most one result, from the guest phase.
async fn call(
    store: &mut StoreContextMut<'_, State>,
    func: component::Func,
    args: &[WitVal],
) -> Result<WitVal> {
    let mut results = vec![WitVal::Bool(false); func.ty(&*store).results().len()];
    func.call_async(&mut *store, args, &mut results).await?;
    Ok(results.pop().unwrap_or(WitVal::Bool(false)))
}

/// Calls a component function with at most one result, from the event phase.
async fn call_in_background(
    accessor: &Accessor<State>,
    func: component::Func,
    args: &[WitVal],
) -> Result<WitVal> {
    let count = accessor.with(|store| func.ty(store).results().len());
    let mut results = vec![WitVal::Bool(false); count];
    func.call_concurrent(accessor, args, &mut results).await?;
    Ok(results.pop().unwrap_or(WitVal::Bool(false)))
}

fn as_u32(val: &WitVal) -> u32 {
    match val {
        WitVal::U32(v) => *v,
        other => unreachable!("expected u32, got {other:?}"),
    }
}

/// Lists the streams in a value, or replaces them in the same order.
fn streams_in(abi: &Abi, ty: &Type, val: &mut WitVal) -> Result<Vec<(Option<Type>, WitVal)>> {
    let mut found = Vec::new();
    abi.each_stream(ty, val, &mut |elem, slot| {
        found.push((elem, slot.clone()));
        Ok(())
    })?;
    Ok(found)
}

fn replace_streams(abi: &Abi, ty: &Type, val: &mut WitVal, with: Vec<WitVal>) -> Result<()> {
    let mut with = with.into_iter();
    abi.each_stream(ty, val, &mut |_, slot| {
        *slot = with.next().unwrap();
        Ok(())
    })
}

/// Replaces session stream handles with real streams, giving them up.
async fn export_streams(
    store: &mut StoreContextMut<'_, State>,
    abi: &Abi,
    ty: &Type,
    val: &mut WitVal,
) -> Result<()> {
    let mut real = Vec::new();
    for (_, handle) in streams_in(abi, ty, val)? {
        let index = as_u32(&handle);
        let Kind::Reader { ops, h } = store.data_mut().remove(index)? else {
            bail!("handle {index} is not a readable stream")
        };
        real.push(call(store, ops.take, &[WitVal::U32(h)]).await?);
    }
    replace_streams(abi, ty, val, real)
}

/// Replaces real streams with session stream handles.
async fn import_streams(
    store: &mut StoreContextMut<'_, State>,
    abi: &Abi,
    ty: &Type,
    val: &mut WitVal,
) -> Result<()> {
    let mut handles = Vec::new();
    for (elem, stream) in streams_in(abi, ty, val)? {
        let ops = store.data().streams[&stream_key(abi, &elem)];
        let h = as_u32(&call(store, ops.open, &[stream]).await?);
        handles.push(WitVal::U32(
            store.data_mut().insert(Kind::Reader { ops, h }),
        ));
    }
    replace_streams(abi, ty, val, handles)
}

fn stream_key(abi: &Abi, elem: &Option<Type>) -> String {
    let elem = elem.expect("payload-free streams are not covered by the prototype");
    let mut uses = Default::default();
    let text = forward::type_text(&abi.resolve, &elem, &mut uses);
    format!("{text} {uses:?}")
}

/// Records what a value needs allocated.
#[derive(Default)]
struct Measure(Vec<(usize, usize)>);

impl Heap for Measure {
    fn alloc(&mut self, size: usize, align: usize) -> Result<u32> {
        self.0.push((size, align));
        Ok(0)
    }
    fn write(&mut self, _: u32, _: &[u8]) -> Result<()> {
        Ok(())
    }
}

/// Writes a value using blocks allocated in advance.
struct Filled<'a> {
    memory: &'a mut [u8],
    blocks: VecDeque<u32>,
}

impl Heap for Filled<'_> {
    fn alloc(&mut self, _: usize, _: usize) -> Result<u32> {
        Ok(self.blocks.pop_front().unwrap())
    }
    fn write(&mut self, at: u32, bytes: &[u8]) -> Result<()> {
        let at = at as usize;
        self.memory
            .get_mut(at..at + bytes.len())
            .ok_or_else(|| format_err!("pointer {at:#x} is out of bounds"))?
            .copy_from_slice(bytes);
        Ok(())
    }
}

/// Stores consecutive values of one type in session memory. Allocation runs guest
/// code, which must be awaited, so it is done before writing anything.
async fn store_all(
    store: &mut StoreContextMut<'_, State>,
    abi: &Abi,
    ty: &Type,
    items: &[WitVal],
    at: u32,
) -> Result<()> {
    let mut measure = Measure::default();
    abi.store_many(&mut measure, ty, items, 0)?;
    let (memory, realloc) = store.data().shared.clone().unwrap();
    let mut blocks = VecDeque::new();
    for (size, align) in measure.0 {
        let args = (0, 0, align as i32, size as i32);
        blocks.push_back(realloc.call_async(&mut *store, args).await? as u32);
    }
    let mut heap = Filled {
        memory: memory.data_mut(&mut *store),
        blocks,
    };
    abi.store_many(&mut heap, ty, items, at)
}

fn bits(val: &Val) -> u64 {
    match *val {
        Val::I32(v) => v as u32 as u64,
        Val::I64(v) => v as u64,
        Val::F32(v) => v as u64,
        Val::F64(v) => v,
        _ => unreachable!("not a number"),
    }
}

fn from_bits(bits: u64, ty: &ValType) -> Val {
    match ty {
        ValType::I32 => Val::I32(bits as i32),
        ValType::I64 => Val::I64(bits as i64),
        ValType::F32 => Val::F32(bits as u32),
        _ => Val::F64(bits),
    }
}

/// Reads a function's parameters from flat values or, if `indirect`, from memory.
async fn lift_params(
    store: &mut StoreContextMut<'_, State>,
    abi: &Abi,
    func: &Function,
    indirect: bool,
    flat: &[u64],
) -> Result<Vec<WitVal>> {
    let types: Vec<_> = func.params.iter().map(|p| p.ty).collect();
    let mut vals = Vec::new();
    {
        let mem = store.data().memory().data(&*store);
        if indirect {
            for (offset, ty) in abi.sizes.field_offsets(&types) {
                vals.push(abi.load(mem, ty, flat[0] as usize + offset.size_wasm32())?);
            }
        } else {
            let mut flat = flat;
            for ty in &types {
                vals.push(abi.lift(mem, ty, &mut flat)?);
            }
        }
    }
    for (ty, val) in types.iter().zip(&mut vals) {
        export_streams(store, abi, ty, val).await?;
    }
    Ok(vals)
}

impl Bridge {
    /// Finds a WIT function, and its position in its interface.
    fn function(&self, module: &str, name: &str) -> Result<(Function, usize)> {
        let resolve = &self.abi.resolve;
        let module = module.strip_prefix("[export]").unwrap_or(module);
        if module == "$root" {
            return resolve.worlds[self.world]
                .exports
                .values()
                .find_map(|item| match item {
                    WorldItem::Function(f) if f.name == name => Some((f.clone(), 0)),
                    _ => None,
                })
                .with_context(|| format!("no exported function `{name}`"));
        }
        let (i, _, f) = resolve.interfaces[self.interface(module)?]
            .functions
            .get_full(name)
            .with_context(|| format!("no function `{name}` in {module}"))?;
        Ok((f.clone(), i))
    }

    fn interface(&self, module: &str) -> Result<InterfaceId> {
        self.interfaces
            .keys()
            .copied()
            .find(|id| self.abi.resolve.id_of(*id).as_deref() == Some(module))
            .with_context(|| format!("unknown interface `{module}`"))
    }
}

/// A host function that session modules import.
enum Import {
    SetNew,
    /// Drops a waitable set or a finished subtask.
    Drop,
    Join,
    ContextGet,
    ContextSet,
    TaskReturn(Function),
    Sync {
        func: Function,
        target: component::Func,
    },
    Async {
        func: Arc<Function>,
        target: component::Func,
    },
    StreamNew(StreamOps),
    StreamRead(Type),
    StreamWrite(Type),
    StreamDrop,
}

impl Import {
    async fn call(
        &self,
        mut caller: Caller<'_, State>,
        args: &[Val],
        results: &mut [Val],
        result_types: &[ValType],
    ) -> Result<()> {
        let arg = |i: usize| args[i].unwrap_i32() as u32;
        let mut store = caller.as_context_mut();
        let store = &mut store;
        match self {
            Import::SetNew => {
                results[0] = Val::I32(store.data_mut().insert(Kind::Set) as i32);
            }
            Import::Drop => match store.data_mut().remove(arg(0))? {
                Kind::Set | Kind::Subtask => {}
                _ => bail!("expected a waitable set or subtask"),
            },
            Import::Join => {
                store.data_mut().handle(arg(0))?.set = (arg(1) != 0).then_some(arg(1));
            }
            Import::ContextGet => {
                let state = store.data();
                results[0] = Val::I32(state.tasks[state.current].context);
            }
            Import::ContextSet => {
                let state = store.data_mut();
                state.tasks[state.current].context = args[0].unwrap_i32();
            }
            Import::TaskReturn(func) => {
                let bridge = store.data().bridge();
                let mut val = WitVal::Bool(false);
                if let Some(ty) = &func.result {
                    let flat: Vec<_> = args.iter().map(bits).collect();
                    let memory = store.data().memory();
                    val = bridge.abi.lift(memory.data(&*store), ty, &mut &flat[..])?;
                    export_streams(store, &bridge.abi, ty, &mut val).await?;
                }
                let state = store.data_mut();
                let returned = &mut state.tasks[state.current].returned;
                wasmtime::ensure!(returned.is_none(), "task returned twice");
                *returned = Some(val);
            }
            Import::Sync { func, target } => {
                let bridge = store.data().bridge();
                let abi = &bridge.abi;
                let sig = abi.resolve.wasm_signature(AbiVariant::GuestImport, func);
                let flat: Vec<_> = args.iter().map(bits).collect();
                let params = lift_params(store, abi, func, sig.indirect_params, &flat).await?;
                let mut val = call(store, *target, &params).await?;
                if let Some(ty) = &func.result {
                    import_streams(store, abi, ty, &mut val).await?;
                    if sig.retptr {
                        let at = *flat.last().unwrap() as u32;
                        store_all(store, abi, ty, &[val], at).await?;
                    } else {
                        results[0] = from_bits(abi.lower_one(&val)?, &result_types[0]);
                    }
                }
            }
            Import::Async { func, target } => {
                let bridge = store.data().bridge();
                let abi = &bridge.abi;
                let sig = abi
                    .resolve
                    .wasm_signature(AbiVariant::GuestImportAsync, func);
                let flat: Vec<_> = args.iter().map(bits).collect();
                let mut params = lift_params(store, abi, func, sig.indirect_params, &flat).await?;
                if sig.indirect_params {
                    params = vec![WitVal::List(vec![WitVal::Tuple(params)])];
                }
                let index = store.data_mut().insert(Kind::Subtask);
                let (func, target) = (func.clone(), *target);
                store
                    .as_context_mut()
                    .spawn(async move |accessor: &Accessor<State>| {
                        let result = call_in_background(accessor, target, &params).await?;
                        let at = flat.last().copied().unwrap_or(0) as u32;
                        let done = Completion::Call { func, result, at };
                        accessor.with(|mut store| store.data_mut().complete(index, done))
                    })?;
                results[0] = Val::I32((STARTED | index << 4) as i32);
            }
            Import::StreamNew(ops) => {
                let WitVal::U64(pair) = call(store, ops.create, &[]).await? else {
                    unreachable!()
                };
                let state = store.data_mut();
                let r = state.insert(Kind::Reader {
                    ops: *ops,
                    h: pair as u32,
                });
                let w = state.insert(Kind::Writer {
                    ops: *ops,
                    h: (pair >> 32) as u32,
                });
                results[0] = Val::I64((u64::from(w) << 32 | u64::from(r)) as i64);
            }
            Import::StreamRead(elem) => {
                let (index, at, max, elem) = (arg(0), arg(1), arg(2), *elem);
                let Kind::Reader { ops, h } = store.data_mut().handle(index)?.kind else {
                    bail!("not a readable stream")
                };
                store
                    .as_context_mut()
                    .spawn(async move |accessor: &Accessor<State>| {
                        let args = [WitVal::U32(h), WitVal::U32(max)];
                        let read = call_in_background(accessor, ops.read, &args).await?;
                        let WitVal::Tuple(mut read) = read else {
                            unreachable!()
                        };
                        let status = as_u32(&read.pop().unwrap());
                        let Some(WitVal::List(items)) = read.pop() else {
                            unreachable!()
                        };
                        let done = Completion::Read {
                            elem,
                            items,
                            status,
                            at,
                        };
                        accessor.with(|mut store| store.data_mut().complete(index, done))
                    })?;
                results[0] = Val::I32(BLOCKED as i32);
            }
            Import::StreamWrite(elem) => {
                let (index, at, len) = (arg(0), arg(1), arg(2));
                let Kind::Writer { ops, h } = store.data_mut().handle(index)?.kind else {
                    bail!("not a writable stream")
                };
                let bridge = store.data().bridge();
                let mem = store.data().memory().data(store.as_context());
                let items = bridge.abi.load_many(mem, elem, at, len)?;
                store
                    .as_context_mut()
                    .spawn(async move |accessor: &Accessor<State>| {
                        let args = [WitVal::U32(h), items];
                        let code = as_u32(&call_in_background(accessor, ops.write, &args).await?);
                        let done = Completion::Write { code };
                        accessor.with(|mut store| store.data_mut().complete(index, done))
                    })?;
                results[0] = Val::I32(BLOCKED as i32);
            }
            Import::StreamDrop => {
                let (close, h) = match store.data_mut().remove(arg(0))? {
                    Kind::Reader { ops, h } => (ops.close, h),
                    Kind::Writer { ops, h } => (ops.close_writer, h),
                    _ => bail!("not a stream"),
                };
                call(store, close, &[WitVal::U32(h)]).await?;
            }
        }
        Ok(())
    }
}

pub struct Session {
    pub store: Store<State>,
    pub table: Table,
    linker: Linker<State>,
}

impl Session {
    pub fn engine() -> Engine {
        let mut config = Config::new();
        config.epoch_interruption(true);
        Engine::new(&config).unwrap()
    }

    /// A session with no WIT imports.
    pub async fn new(engine: &Engine) -> Result<Self> {
        let mut store = Store::new(engine, State::default());
        store.set_epoch_deadline(1);
        let module = Module::new(engine, SHARED)?;
        let shared = Instance::new_async(&mut store, &module, &[]).await?;
        let memory = shared.get_memory(&mut store, "memory").unwrap();
        let realloc = shared.get_typed_func(&mut store, "cabi_realloc")?;
        let table = shared.get_table(&mut store, "table").unwrap();
        store.data_mut().shared = Some((memory, realloc));
        Ok(Self {
            store,
            table,
            linker: Linker::new(engine),
        })
    }

    /// A session whose modules can import what `world` imports. `linker` supplies
    /// the implementations.
    pub async fn with_world(
        engine: &Engine,
        abi: Abi,
        world: WorldId,
        linker: Linker<State>,
    ) -> Result<Self> {
        let mut session = Self::new(engine).await?;
        session.linker = linker;
        let mut interfaces = HashMap::new();
        for item in abi.resolve.worlds[world].imports.values() {
            if let WorldItem::Interface { id, .. } = item {
                let wasm = forward::interface_component(&abi, *id)?;
                interfaces.insert(*id, session.instantiate(&wasm).await?);
            }
        }
        session.store.data_mut().bridge = Some(Arc::new(Bridge {
            abi,
            world,
            interfaces,
        }));
        Ok(session)
    }

    async fn instantiate(&mut self, wasm: &[u8]) -> Result<component::Instance> {
        let component = Component::new(self.store.engine(), wasm)?;
        self.linker
            .instantiate_async(&mut self.store, &component)
            .await
    }

    /// Compiles and instantiates one module, resolving its imports.
    pub async fn load(&mut self, wasm: impl AsRef<[u8]>) -> Result<Instance> {
        let module = Module::new(self.store.engine(), wasm)?;
        let mut imports: Vec<Extern> = Vec::new();
        for import in module.imports() {
            imports.push(match (import.module(), import.name()) {
                ("session", "memory") => self.store.data().memory().into(),
                ("session", "table") => self.table.into(),
                ("session", "cabi_realloc") => {
                    let realloc = &self.store.data().shared.as_ref().unwrap().1;
                    (*realloc.func()).into()
                }
                (module, name) => {
                    let ExternType::Func(ty) = import.ty() else {
                        bail!("unexpected import {module} {name}")
                    };
                    let host = self
                        .resolve(module, name)
                        .await
                        .with_context(|| format!("resolving import {module} {name}"))?;
                    let host = Arc::new(host);
                    let result_types: Arc<[ValType]> = ty.results().collect();
                    Func::new_async(&mut self.store, ty, move |caller, args, results| {
                        let (host, types) = (host.clone(), result_types.clone());
                        Box::new(async move { host.call(caller, args, results, &types).await })
                    })
                    .into()
                }
            });
        }
        Instance::new_async(&mut self.store, &module, &imports).await
    }

    /// Prepares the operations for streams of `elem`.
    async fn stream_ops(&mut self, elem: Option<Type>) -> Result<StreamOps> {
        let bridge = self.store.data().bridge();
        let key = stream_key(&bridge.abi, &elem);
        if let Some(ops) = self.store.data().streams.get(&key) {
            return Ok(*ops);
        }
        let wasm = forward::stream_component(&bridge.abi, &elem.unwrap())?;
        let instance = self.instantiate(&wasm).await?;
        let mut get = |name: &str| {
            instance
                .get_func(&mut self.store, name)
                .with_context(|| format!("missing {name}"))
        };
        let ops = StreamOps {
            open: get("open")?,
            take: get("take")?,
            create: get("create")?,
            read: get("read")?,
            write: get("write")?,
            close: get("close")?,
            close_writer: get("close-writer")?,
        };
        self.store.data_mut().streams.insert(key, ops);
        Ok(ops)
    }

    async fn resolve(&mut self, module: &str, name: &str) -> Result<Import> {
        if module == "$root" {
            return Ok(match name {
                "[waitable-set-new]" => Import::SetNew,
                "[waitable-set-drop]" | "[subtask-drop]" => Import::Drop,
                "[waitable-join]" => Import::Join,
                "[context-get-0]" => Import::ContextGet,
                "[context-set-0]" => Import::ContextSet,
                _ => bail!("not covered by the prototype"),
            });
        }
        let (lowered_async, rest) = match name.strip_prefix("[async-lower]") {
            Some(rest) => (true, rest),
            None => (false, name),
        };
        let bridge = self.store.data().bridge();

        // `[intrinsic-N]function` or `[task-return]function`.
        if let Some((intrinsic, target)) = rest.strip_prefix('[').and_then(|r| r.split_once(']')) {
            let (func, _) = bridge.function(module, target)?;
            if intrinsic == "task-return" {
                return Ok(Import::TaskReturn(func));
            }
            let (op, n) = intrinsic.rsplit_once('-').context("unknown intrinsic")?;
            let id = func.find_futures_and_streams(&bridge.abi.resolve)[n.parse::<usize>()?];
            let TypeDefKind::Stream(Some(elem)) = bridge.abi.resolve.types[id].kind else {
                bail!("not covered by the prototype")
            };
            let ops = self.stream_ops(Some(elem)).await?;
            return Ok(match (op, lowered_async) {
                ("stream-new", false) => Import::StreamNew(ops),
                ("stream-read", true) => Import::StreamRead(elem),
                ("stream-write", true) => Import::StreamWrite(elem),
                ("stream-drop-readable" | "stream-drop-writable", false) => Import::StreamDrop,
                _ => bail!("not covered by the prototype"),
            });
        }

        let (func, i) = bridge.function(module, rest)?;
        for id in func.find_futures_and_streams(&bridge.abi.resolve) {
            if let TypeDefKind::Stream(elem) = bridge.abi.resolve.types[id].kind {
                self.stream_ops(elem).await?;
            }
        }
        let target = bridge.interfaces[&bridge.interface(module)?]
            .get_func(&mut self.store, &format!("f{i}"))
            .context("forwarder is missing a function")?;
        match (is_async(&func), lowered_async) {
            (true, true) => Ok(Import::Async {
                func: Arc::new(func),
                target,
            }),
            (false, false) => Ok(Import::Sync { func, target }),
            _ => bail!("only the natural lowering is covered by the prototype"),
        }
    }

    /// Starts an async export of a session module.
    pub async fn start(&mut self, instance: Instance, name: &str, args: &[Val]) -> Result<TaskId> {
        let mut get = |name: String| {
            instance
                .get_func(&mut self.store, &name)
                .with_context(|| format!("no export {name}"))
        };
        let start = get(format!("[async-lift]{name}"))?;
        let callback = get(format!("[callback][async-lift]{name}"))?;
        let tasks = &mut self.store.data_mut().tasks;
        tasks.push(Task {
            context: 0,
            callback,
            code: 0,
            returned: None,
        });
        let task = tasks.len() - 1;
        self.enter(task, start, args).await?;
        Ok(task)
    }

    async fn enter(&mut self, task: TaskId, func: Func, args: &[Val]) -> Result<()> {
        self.store.data_mut().current = task;
        let mut code = [Val::I32(0)];
        func.call_async(&mut self.store, args, &mut code).await?;
        self.store.data_mut().tasks[task].code = code[0].unwrap_i32() as u32;
        Ok(())
    }

    /// Waits for a task to return its value. The task may keep running.
    pub async fn returned(&mut self, task: TaskId) -> Result<WitVal> {
        loop {
            if let Some(val) = self.store.data_mut().tasks[task].returned.take() {
                return Ok(val);
            }
            wasmtime::ensure!(
                self.store.data().tasks[task].code != 0,
                "task ended without returning"
            );
            self.turn().await?;
        }
    }

    /// Runs every task to its end.
    pub async fn finish(&mut self) -> Result<()> {
        while self.store.data().tasks.iter().any(|t| t.code != 0) {
            self.turn().await?;
        }
        Ok(())
    }

    /// Waits until some task can continue, then runs it once.
    async fn turn(&mut self) -> Result<()> {
        let task = self
            .store
            .run_concurrent(async |accessor| {
                poll_fn(|cx| {
                    accessor.with(|mut store| {
                        let state = store.data_mut();
                        match state.runnable() {
                            Some(task) => Poll::Ready(task),
                            None => {
                                state.waker = Some(cx.waker().clone());
                                Poll::Pending
                            }
                        }
                    })
                })
                .await
            })
            .await?;
        let Task { code, callback, .. } = self.store.data().tasks[task];
        let event = match code & 15 {
            1 => [0; 3],
            _ => self.deliver(code >> 4).await?,
        };
        self.enter(task, callback, &event.map(|v| Val::I32(v as i32)))
            .await
    }

    /// Takes an event from a waitable set, writing its result to session memory.
    async fn deliver(&mut self, set: u32) -> Result<[u32; 3]> {
        let mut store = self.store.as_context_mut();
        let store = &mut store;
        let bridge = store.data().bridge();
        let abi = &bridge.abi;
        let index = store.data().ready_in(set).unwrap();
        let completion = store.data_mut().handle(index)?.completion.take().unwrap();
        Ok(match completion {
            Completion::Call { func, result, at } => {
                if let (Some(ty), WitVal::List(mut items)) = (&func.result, result) {
                    import_streams(store, abi, ty, &mut items[0]).await?;
                    store_all(store, abi, ty, &items, at).await?;
                }
                [EVENT_SUBTASK, index, RETURNED]
            }
            Completion::Read {
                elem,
                mut items,
                status,
                at,
            } => {
                for item in &mut items {
                    import_streams(store, abi, &elem, item).await?;
                }
                store_all(store, abi, &elem, &items, at).await?;
                [EVENT_STREAM_READ, index, (items.len() as u32) << 4 | status]
            }
            Completion::Write { code } => [EVENT_STREAM_WRITE, index, code],
        })
    }
}
