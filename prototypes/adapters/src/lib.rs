//! Calls the functions of a component in two ways: as a session does now, and through an adapter
//! that gets bytes.

#![allow(dead_code)]

pub mod adapter;
#[path = "../../../crates/abel-session/src/asm.rs"]
mod asm;
#[path = "../../../crates/abel-session/src/bridge.rs"]
pub mod bridge;
#[path = "../../../crates/abel-session/src/caller.rs"]
mod caller;
pub mod copy;
#[path = "../../../crates/abel-session/src/join.rs"]
mod join;

/// The bridge only passes these on.
mod flow {
    pub struct Flow;
}

use abel_compiler::layout::abi;
use abel_compiler::{Compiler, NoLoader};
use abel_wit::Packages;
use adapter::{Adapter, CANCELLED, INTERFACE, ITEMS, UNSTARTED};
use bridge::{Memory, Signature};
use copy::{Layout, Passed, Target, Types};
use std::collections::HashMap;
use std::sync::{Arc, Mutex};
use tokio::sync::oneshot;
use wasmtime::component::{
    Accessor, Component, ComponentNamedList, Func, Instance, Lift, Linker, Lower, TypedFunc, Val,
    WasmList,
};
use wasmtime::{Config, Engine, Result, Store, format_err};
use wit_parser::SizeAlign;

/// The memory of a session, which never frees anything.
pub struct Plain {
    bytes: Vec<u8>,
    top: usize,
}

impl Default for Plain {
    fn default() -> Self {
        Self { bytes: vec![0; 1 << 16], top: 8 }
    }
}

impl Plain {
    /// Makes everything after an address free again.
    pub fn free_after(&mut self, at: u32) {
        self.top = at as usize;
    }
}

impl Memory for Plain {
    fn data(&mut self) -> &mut [u8] {
        &mut self.bytes
    }

    fn allocate(&mut self, size: u32, align: u32) -> Result<u32> {
        let at = self.top.next_multiple_of(align as usize);
        self.top = at + size as usize;
        if self.top > self.bytes.len() {
            self.bytes.resize(self.top.next_power_of_two(), 0);
        }
        Ok(at as u32)
    }
}

impl Target for Plain {}

/// Makes a component from code in Abel.
pub fn build(packages: &Packages, text: &str) -> Vec<u8> {
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(packages.clone()));
    let built = compiler.load_file("provider.abel", text).and_then(|_| packages.build(&compiler));
    built.unwrap_or_else(|errors| panic!("{errors:?}")).bytes
}

type Stops = Arc<Mutex<HashMap<u32, oneshot::Receiver<()>>>>;

/// How to call a function in both ways.
pub struct Function {
    pub is_async: bool,
    /// The function itself, or the one of its caller, and what the bridge knows about it.
    now: Func,
    signature: Signature,
    adapted: Adapted,
    /// The arguments as the session passes them, and the result in memory.
    params: Layout,
    result: Layout,
    /// How many flat arguments there are, without the address for the result.
    count: usize,
    returns_in_memory: bool,
}

type AsyncArgs = (u32, Vec<u64>, u32, u32, u32);
type WriteArgs = (u32, Vec<u64>, u32, u32, u32, u32, u32);

#[derive(Clone, Copy)]
enum Adapted {
    Sync(TypedFunc<(Vec<u64>, u32, u32, u32), (u64,)>),
    Async(TypedFunc<AsyncArgs, (u64,)>),
}

/// The operations of a stream.
#[derive(Clone, Copy)]
pub struct Stream {
    make: TypedFunc<(), (u64,)>,
    read: TypedFunc<(u32, u32, u32, u32), (u64,)>,
    write: TypedFunc<WriteArgs, (u64,)>,
    drops: [TypedFunc<(u32,), ()>; 2],
}

pub struct Host {
    pub store: Store<()>,
    instance: Instance,
    runtime: tokio::runtime::Runtime,
    packages: Packages,
    module: String,
    adapter: Adapter,
    callers: caller::Caller,
    has_callers: bool,
    stops: Stops,
    last_ticket: u32,
    memory: TypedFunc<(), (WasmList<u8>,)>,
    /// How many results the adapter still keeps that were copied. The next call says so, because one
    /// just for that would take as long as the call itself.
    finished: u32,
    /// All of the adapter's memory when it was asked for last.
    view: WasmList<u8>,
}

/// A call that has started.
pub struct Call {
    ticket: u32,
    stop: Option<oneshot::Sender<()>>,
    answer: oneshot::Receiver<Result<(u64,)>>,
}

impl Host {
    /// Joins a component with the callers of now and an adapter for one of its interfaces.
    pub fn new(
        packages: &Packages,
        module: &str,
        provider: &[u8],
        link: impl FnOnce(&mut Linker<()>),
    ) -> Result<Self> {
        let mut config = Config::new();
        config.epoch_interruption(true);
        let engine = Engine::new(&config)?;
        let adapter = adapter::adapter(packages, module)?;
        let callers = caller::caller(packages, module, 0, true, |_| true)?;
        let mut all = vec![("the provider".to_owned(), provider.to_owned())];
        all.push(("the adapter".into(), adapter.bytes.clone()));
        all.extend(callers.iter().map(|caller| ("the callers".to_owned(), caller.bytes.clone())));
        let component = Component::new(&engine, join::join(&all, None)?)?;
        let mut linker = Linker::new(&engine);
        let stops = Stops::default();
        let known = stops.clone();
        linker.instance(caller::SIGNAL)?.func_wrap_concurrent(
            "stop",
            move |_, (ticket,): (u32,)| {
                let stopped = known.lock().unwrap().remove(&ticket);
                Box::pin(async move {
                    tokio::task::yield_now().await;
                    if let Some(stopped) = stopped
                        && stopped.await.is_ok()
                    {
                        return Ok(());
                    }
                    std::future::pending().await
                })
            },
        )?;
        link(&mut linker);
        let mut store = Store::new(&engine, ());
        store.set_epoch_deadline(1);
        store.set_hostcall_fuel(usize::MAX);
        let runtime = tokio::runtime::Builder::new_current_thread().enable_all().build()?;
        let instance = runtime.block_on(linker.instantiate_async(&mut store, &component))?;
        let memory = typed(&mut store, &instance, "memory")?;
        let (view,) = runtime.block_on(memory.call_async(&mut store, ()))?;
        let has_callers = callers.is_some();
        let callers = callers.unwrap_or(caller::Caller {
            bytes: Vec::new(),
            interface: String::new(),
            functions: Default::default(),
        });
        Ok(Self {
            store,
            instance,
            runtime,
            packages: packages.clone(),
            module: module.into(),
            adapter,
            callers,
            has_callers,
            stops,
            last_ticket: 0,
            memory,
            finished: 0,
            view,
        })
    }

    fn find(&mut self, interface: &str, name: &str) -> Result<Func> {
        find(&mut self.store, &self.instance, interface, name)
    }

    /// The function itself, as Wasmtime calls it.
    pub fn direct(&mut self, name: &str) -> Func {
        let module = self.module.clone();
        self.find(&module, name).unwrap()
    }

    pub fn function(&mut self, name: &str) -> Result<Function> {
        let resolve = self.packages.resolve().clone();
        let mut sizes = SizeAlign::default();
        sizes.fill(&resolve);
        let all = caller::functions_of(&resolve, &self.module);
        let function = *all.iter().find(|f| f.name == name).expect("it is there");
        let is_async = function.kind.is_async();
        let (now, signature) = if is_async {
            assert!(self.has_callers);
            let (interface, shape) = (self.callers.interface.clone(), self.callers.functions[name]);
            let now = self.find(&interface, &shape.name())?;
            (now, Signature::of_caller(&now.ty(&self.store), shape)?)
        } else {
            let now = self.direct(name);
            (now, Signature::new(&now.ty(&self.store))?)
        };
        let own = format!("call{}", self.adapter.functions[name]);
        let adapted = match is_async {
            true => Adapted::Async(typed(&mut self.store, &self.instance, &own)?),
            false => Adapted::Sync(typed(&mut self.store, &self.instance, &own)?),
        };
        let (params, result) = adapter::types(function);
        let types = Types { resolve: &resolve, sizes: &sizes };
        let max = if is_async { abi::MAX_ASYNC_PARAMS } else { abi::MAX_PARAMS };
        let (flat, count) = types.params(&params, max)?;
        let result = result.as_slice();
        Ok(Function {
            is_async,
            now,
            signature,
            adapted,
            params: flat,
            result: types.tuple(result, false)?,
            count,
            returns_in_memory: !is_async && result.iter().any(|ty| types.flat_count(ty) > 1),
        })
    }

    fn next_ticket(&mut self) -> (u32, oneshot::Sender<()>) {
        self.last_ticket += 1;
        let (stop, stopped) = oneshot::channel();
        self.stops.lock().unwrap().insert(self.last_ticket, stopped);
        (self.last_ticket, stop)
    }

    /// Calls a function as a session does now. Its result is at `to`, or is returned if it is flat.
    pub fn call_now(
        &mut self,
        function: &Function,
        memory: &mut Plain,
        args: &[u64],
        to: u32,
    ) -> Result<Option<u64>> {
        let signature = &function.signature;
        let args_with_result: Vec<_> = args.iter().copied().chain([to.into()]).collect();
        let values = signature.lift(&memory.bytes, args)?;
        let Host { store, runtime, .. } = self;
        if !function.is_async {
            let mut results = [Val::Bool(false)];
            let results = &mut results[..signature.has_result() as usize];
            runtime.block_on(function.now.call_async(store, &values, results))?;
            return signature.lower(memory, &args_with_result, results.first());
        }
        let (ticket, _stop) = self.next_ticket();
        let args = signature.caller_args(ticket, values);
        let (done, result) = oneshot::channel();
        let now = function.now;
        self.store.spawn(async move |accessor: &Accessor<()>| {
            let mut results = [Val::Bool(false)];
            let ended = now.call_concurrent(accessor, &args, &mut results).await;
            let _ = done.send(ended.map(|()| results));
            Ok(())
        })?;
        let [Val::List(mut items)] = self.wait(result)?? else { unreachable!("callers do this") };
        self.stops.lock().unwrap().remove(&ticket);
        if signature.has_result() {
            signature.store(memory, to, &items.pop().expect("it wasn't cancelled"))?;
        }
        Ok(None)
    }

    /// The same through the adapter.
    pub fn call(
        &mut self,
        function: &Function,
        memory: &mut Plain,
        args: &[u64],
        to: u32,
    ) -> Result<Option<u64>> {
        let passed = function.pass(&memory.bytes, args)?;
        let Adapted::Sync(adapted) = function.adapted else {
            let call = self.begin_passed(function, passed)?;
            let answer = self.end(call)?;
            self.take(function, memory, answer, to)?;
            return Ok(None);
        };
        let (words, from, count) = passed;
        let args = (words, from, count, std::mem::take(&mut self.finished));
        let answer = self.runtime.block_on(adapted.call_async(&mut self.store, args))?.0;
        if function.returns_in_memory {
            self.take(function, memory, answer, to)?;
            return Ok(None);
        }
        Ok(Some(answer))
    }

    /// Starts an async call through the adapter.
    pub fn begin(&mut self, function: &Function, memory: &Plain, args: &[u64]) -> Result<Call> {
        self.begin_passed(function, function.pass(&memory.bytes, args)?)
    }

    fn begin_passed(
        &mut self,
        function: &Function,
        (words, from, count): (Vec<u64>, u32, u32),
    ) -> Result<Call> {
        let Adapted::Async(adapted) = function.adapted else { panic!("it isn't async") };
        self.start(adapted, |ticket, finished| (ticket, words, from, count, finished))
    }

    fn start<P: ComponentNamedList + Lower + Send + Sync + 'static>(
        &mut self,
        func: TypedFunc<P, (u64,)>,
        args: impl FnOnce(u32, u32) -> P,
    ) -> Result<Call> {
        let (ticket, stop) = self.next_ticket();
        let args = args(ticket, std::mem::take(&mut self.finished));
        let (done, answer) = oneshot::channel();
        self.store.spawn(async move |accessor: &Accessor<()>| {
            let _ = done.send(func.call_concurrent(accessor, args).await);
            Ok(())
        })?;
        Ok(Call { ticket, stop: Some(stop), answer })
    }

    fn wait<T: Send>(&mut self, result: oneshot::Receiver<T>) -> Result<T> {
        let Host { store, runtime, .. } = self;
        let result = runtime.block_on(store.run_concurrent(async |_| result.await))?;
        result.map_err(|_| format_err!("it was lost"))
    }

    /// Waits for the answer of a call.
    pub fn end(&mut self, call: Call) -> Result<u64> {
        let answer = self.wait(call.answer)??.0;
        // One that returned at once never asked.
        self.stops.lock().unwrap().remove(&call.ticket);
        Ok(answer)
    }

    /// Cancels a call and waits for its answer.
    pub fn cancel(&mut self, mut call: Call) -> Result<u64> {
        let _ = call.stop.take().unwrap().send(());
        self.end(call)
    }

    /// The adapter's memory, which has at least this many pages.
    fn look(&mut self, pages: u32) -> Result<()> {
        if self.view.len() < (pages as usize) << 16 {
            self.view = self.view()?;
        }
        Ok(())
    }

    /// Copies what a call left in the adapter to a place in the session, and gives it up. Returns
    /// whether there was something.
    pub fn take(
        &mut self,
        function: &Function,
        memory: &mut Plain,
        answer: u64,
        to: u32,
    ) -> Result<bool> {
        let address = answer as u32;
        let has_result = ![CANCELLED, UNSTARTED].contains(&address);
        if has_result {
            self.look((answer >> 32) as u32)?;
            let from = self.view.as_le_slice(&self.store);
            function.result.copy(from, address, 1, memory, to)?;
        }
        self.finished += 1;
        Ok(has_result)
    }

    /// A new view of all of the adapter's memory.
    pub fn view(&mut self) -> Result<WasmList<u8>> {
        Ok(self.runtime.block_on(self.memory.call_async(&mut self.store, ()))?.0)
    }

    /// How large the adapter's memory is, and how many things Wasmtime knows of.
    pub fn sizes(&mut self) -> (usize, usize) {
        (self.view().unwrap().len(), self.store.concurrent_state_table_size())
    }

    /// Calls a function of the component with values, without anything in between.
    pub fn call_direct(
        &mut self,
        func: Func,
        args: &[Val],
        has_result: bool,
    ) -> Result<Option<Val>> {
        let mut results = vec![Val::Bool(false); has_result as usize];
        self.runtime.block_on(func.call_async(&mut self.store, args, &mut results))?;
        Ok(results.pop())
    }

    /// Calls something that takes a handle, such as the end of a stream or resource.
    pub fn drop_handle(&mut self, name: &str, handle: u32) -> Result<()> {
        let drop = typed::<(u32,), ()>(&mut self.store, &self.instance, name)?;
        self.runtime.block_on(drop.call_async(&mut self.store, (handle,)))
    }

    /// The operations of a stream in the type of a function.
    pub fn stream(&mut self, function: &str, index: usize) -> Result<Stream> {
        let number = format!("{}x{index}", self.adapter.functions[function]);
        let (store, instance) = (&mut self.store, &self.instance);
        Ok(Stream {
            make: typed(store, instance, &format!("make{number}"))?,
            read: typed(store, instance, &format!("read{number}"))?,
            write: typed(store, instance, &format!("write{number}"))?,
            drops: [
                typed(store, instance, &format!("drop-reader{number}"))?,
                typed(store, instance, &format!("drop-writer{number}"))?,
            ],
        })
    }

    /// Makes a stream, and returns the reader and the writer.
    pub fn make(&mut self, stream: Stream) -> Result<[u32; 2]> {
        let (ends,) = self.runtime.block_on(stream.make.call_async(&mut self.store, ()))?;
        Ok([ends as u32, (ends >> 32) as u32])
    }

    pub fn close(&mut self, stream: Stream, is_writer: bool, handle: u32) -> Result<()> {
        let drop = stream.drops[is_writer as usize];
        self.runtime.block_on(drop.call_async(&mut self.store, (handle,)))
    }

    /// Starts to write bytes from the session.
    pub fn write(&mut self, stream: Stream, handle: u32, from: &[u8]) -> Result<Call> {
        let mut passed = Passed::default();
        let at = passed.allocate(from.len() as u32, 1)?;
        passed.data()[at as usize..].copy_from_slice(from);
        let (words, pointers, count) = passed.finish();
        let items = from.len() as u32;
        self.start(stream.write, |ticket, finished| {
            (ticket, words, pointers, count, finished, handle, items)
        })
    }

    pub fn read(&mut self, stream: Stream, handle: u32, count: u32) -> Result<Call> {
        self.start(stream.read, |ticket, finished| (ticket, handle, count, finished))
    }

    /// Gives up a write, and returns the code of its result.
    pub fn written(&mut self, answer: u64) -> Result<u32> {
        self.read_bytes(answer, &mut [])
    }

    /// Copies the bytes that a read got, and returns the code of its result.
    pub fn read_bytes(&mut self, answer: u64, to: &mut [u8]) -> Result<u32> {
        self.look((answer >> 32) as u32)?;
        let result = &self.view.as_le_slice(&self.store)[answer as u32 as usize..];
        let code = u32::from_le_bytes(result[..4].try_into().unwrap());
        if !to.is_empty() {
            let count = (code >> 4) as usize;
            to[..count].copy_from_slice(&result[ITEMS as usize..][..count]);
        }
        self.finished += 1;
        Ok(code)
    }
}

impl Function {
    fn pass(&self, memory: &[u8], args: &[u64]) -> Result<(Vec<u64>, u32, u32)> {
        // The values come first, as the session passed them.
        let flat: Vec<u8> = args[..self.count].iter().flat_map(|arg| arg.to_le_bytes()).collect();
        let mut passed = Passed::default();
        let at = passed.allocate(flat.len() as u32, 8)?;
        passed.data()[at as usize..].copy_from_slice(&flat);
        self.params.follow(&flat, memory, &mut passed, at)?;
        Ok(passed.finish())
    }

    pub fn returns_in_memory(&self) -> bool {
        self.returns_in_memory
    }

    /// Makes room for the result.
    pub fn room(&self, memory: &mut Plain) -> Result<u32> {
        memory.allocate(self.result.size, 8)
    }
}

fn find(store: &mut Store<()>, instance: &Instance, interface: &str, name: &str) -> Result<Func> {
    let missing = || format_err!("there is no `{name}` in `{interface}`");
    let interface = instance.get_export_index(&mut *store, None, interface).ok_or_else(missing)?;
    let index = instance.get_export_index(&mut *store, Some(&interface), name);
    instance.get_func(store, index.ok_or_else(missing)?).ok_or_else(missing)
}

fn typed<P, R>(store: &mut Store<()>, instance: &Instance, name: &str) -> Result<TypedFunc<P, R>>
where
    P: ComponentNamedList + Lower,
    R: ComponentNamedList + Lift,
{
    find(store, instance, INTERFACE, name)?.typed(store)
}
