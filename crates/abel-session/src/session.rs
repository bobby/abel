use crate::bridge::{self, core_value};
use crate::calls::Expected;
use crate::calls::Signal;
use crate::flow::{self, Done, Lost};
use crate::heap::{self, Heap};
use crate::host::{Host, ImportFailed, Running};
use crate::macros::MacroHost;
use crate::prelude;
use crate::serve::Exchanges;
use crate::standard::{self, Input, Stopped, Streams};
use crate::trap::explain;
use crate::value::{Value, bits};
use crate::wasi::Grants;
use abel_compiler::emit::{
    self, EVAL, FINISH, INIT, INIT_ONE, KEEP_ONE, MEMORY, Options, REALLOC, RELEASE, RESET,
    SESSION, Site, TABLE, global_name,
};
use abel_compiler::layout::Layouts;
use abel_compiler::runtime::layout::{fiber, leaf, root, state};
use abel_compiler::wit::Import;
use abel_compiler::{Compiler, DefId, DefKind, Loader, Type, Unit, runtime};
use abel_syntax::{Diagnostic, Form, Sources};
use abel_wit::Packages;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use wasmtime::{
    AsContextMut, Caller, Engine, Extern, Func, FuncType, Global, GlobalType, Instance, Memory,
    MemoryType, Module, Mutability, Ref, RefType, Store, StoreContextMut, Table, TableType, Val,
    ValType,
};
use wasmtime_wasi::I32Exit;

/// An evaluation that failed. The session is as it was before.
#[derive(Debug)]
pub enum Error {
    /// The code isn't valid.
    Compile(Vec<Diagnostic>),
    /// The code stopped while running.
    Trap(Diagnostic),
    /// The program ended itself with this status.
    Exit(i32),
}

impl Error {
    pub fn render(&self, sources: &Sources, color: bool) -> String {
        match self {
            Error::Compile(all) => {
                all.iter().map(|d| d.render(sources, color)).collect::<Vec<_>>().join("\n")
            }
            Error::Trap(diagnostic) => diagnostic.render(sources, color),
            Error::Exit(status) => {
                Diagnostic::new(format!("the program ended with status {status}"))
                    .render(sources, color)
            }
        }
    }
}

/// What a form did.
#[derive(Debug)]
pub enum Outcome {
    Value(Value),
    /// A definition's name and type.
    Defined(String, String),
    /// The type that `(type form)` asks for.
    Type(String),
    Namespace(String),
}

#[derive(Debug)]
pub struct Evaluated {
    pub outcome: Outcome,
    pub broken: Broken,
}

/// Functions that stopped type-checking, with the reasons.
pub type Broken = Vec<(String, Vec<Diagnostic>)>;

impl Evaluated {
    /// What was evaluated with its type, which `Display` leaves out for a value.
    pub fn typed(&self) -> String {
        match &self.outcome {
            Outcome::Value(value) => format!("{value} : {}", value.shown_type()),
            Outcome::Defined(name, ty) => format!("{name} : {ty}"),
            Outcome::Type(ty) => ty.clone(),
            Outcome::Namespace(name) => format!("in {name}"),
        }
    }
}

/// Writes what the prompt shows, which can be read again: what isn't a value is a comment.
impl fmt::Display for Evaluated {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.outcome {
            Outcome::Value(value) => write!(f, "{value}"),
            Outcome::Type(ty) => match ty.split_once(", where ") {
                Some((ty, limits)) => write!(f, "{ty} ; where {limits}"),
                None => f.write_str(ty),
            },
            Outcome::Defined(..) | Outcome::Namespace(_) => write!(f, "; {}", self.typed()),
        }
    }
}

/// A running program that grows one form at a time.
///
/// Its store must never hold components: Wasmtime disables a store that has them after
/// any trap (see `prototypes/m0/FINDINGS.md`). Those that are imported are in another.
pub struct Session {
    pub compiler: Compiler,
    store: Store<Outside>,
    table: Table,
    memory: Memory,
    /// The parts of top-level values, by import name.
    globals: HashMap<String, Global>,
    /// Globals of modules that must be zero again after a trap.
    resets: Vec<Global>,
    tags: BTreeMap<u32, String>,
    /// What blocks hold, by the function in the table that drops them.
    holders: HashMap<u32, emit::Holder>,
    /// The functions in the table that put back what `with-redefs` replaced.
    restores: HashSet<u32>,
    /// What the form that is running, or the value, will return if it can wait.
    result: Option<Type>,
    /// Traps in tasks that no form waited for.
    failures: Vec<Diagnostic>,
    warnings: Vec<Diagnostic>,
    /// The functions that stand for imports.
    imports: HashMap<Import, Func>,
    options: Options,
    /// Where each module can trap, by module number.
    sites: Vec<Vec<Site>>,
    /// Those of the library's modules, which have the first numbers, that are there.
    loaded: BTreeSet<u32>,
    interrupter: Interrupter,
    /// Whether the functions for the host are being loaded.
    is_starting: bool,
    /// The values that the last change has initialized.
    done: Vec<DefId>,
    /// Why `?` ended a part of the form that runs.
    stopped: Option<Diagnostic>,
    /// The function that answers HTTP requests.
    pub(crate) served: Option<String>,
}

/// What a form waits for can't come.
#[derive(Debug)]
struct Deadlock;

impl fmt::Display for Deadlock {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "this waits forever, because all tasks wait for each other")
    }
}

impl std::error::Error for Deadlock {}

/// Stops an evaluation from another thread.
#[derive(Clone)]
pub struct Interrupter {
    /// These run code.
    engines: Vec<Engine>,
    /// This reaches a session that waits.
    signal: Arc<Signal>,
}

impl Interrupter {
    pub fn interrupt(&self) {
        self.engines.iter().for_each(Engine::increment_epoch);
        self.signal.send();
    }

    /// Only ends waiting for tasks in `Session::run_tasks`.
    pub fn wake(&self) {
        self.signal.send();
    }
}

/// What imported functions need.
struct Outside {
    packages: Packages,
    streams: Streams,
    host: Host,
    /// The components, once an import has been called.
    running: Option<Running>,
    memory: Option<Memory>,
    /// Functions for the host, once there are imports.
    support: Option<Support>,
    signal: Arc<Signal>,
    /// How often that had been sent when the evaluation started.
    signals: u64,
    /// The address of the root of the session's tasks, or zero if there are none.
    context: i32,
    /// The last set of calls that was made.
    last_set: i32,
    /// For each kind of stream and future, an import that has it, and which of its streams and
    /// futures it is.
    channels: HashMap<String, (Import, u32)>,
}

/// Functions of a module of the session that is always there. All but the first are for tasks,
/// and `runtime.wat` describes them.
#[derive(Clone, Copy)]
struct Support {
    allocate: Func,
    deliver: Func,
    proceed: Func,
    interrupt: Func,
    lost: Func,
    bury: Func,
}

/// Session memory while the host writes the results of imports.
struct Guest<'a> {
    store: StoreContextMut<'a, Outside>,
    memory: Memory,
    allocate: Func,
}

impl<'a> Guest<'a> {
    fn new(store: StoreContextMut<'a, Outside>) -> Self {
        let outside = store.data();
        let (memory, allocate) = (outside.memory.unwrap(), outside.support.unwrap().allocate);
        Self { store, memory, allocate }
    }
}

impl bridge::Memory for Guest<'_> {
    fn data(&mut self) -> &mut [u8] {
        self.memory.data_mut(&mut self.store)
    }

    fn allocate(&mut self, size: u32, align: u32) -> wasmtime::Result<u32> {
        let args = [0, 0, align, size].map(|word| Val::I32(word as i32));
        let mut result = [Val::I32(0)];
        self.allocate.call(&mut self.store, &args, &mut result)?;
        Ok(result[0].unwrap_i32() as u32)
    }
}

impl Outside {
    /// Runs `action` with the components, which are started if necessary.
    fn with<T>(
        &mut self,
        action: impl FnOnce(&mut Host, &mut Running, &Packages) -> wasmtime::Result<T>,
    ) -> wasmtime::Result<T> {
        let mut running = match self.running.take() {
            Some(running) => running,
            None => self.host.start(&self.packages)?,
        };
        let result = action(&mut self.host, &mut running, &self.packages);
        // After a failure they can't be used again, so they aren't kept.
        match &result {
            Ok(_) => self.running = Some(running),
            Err(e) if e.is::<Lost>() => self.running = Some(running),
            Err(_) => self.host.retire(&running),
        }
        result
    }
}

/// Calls an import for the session's code.
fn call_import(
    mut caller: Caller<'_, Outside>,
    import: &Import,
    ty: &FuncType,
    params: &[Val],
    results: &mut [Val],
) -> wasmtime::Result<()> {
    let memory = caller.data().memory.unwrap();
    let params: Vec<_> = params.iter().map(bits).collect();
    let find = |host: &mut Host, running: &mut Running, packages: &Packages| {
        host.find(running, import, packages)
    };
    let (func, signature) = caller.data_mut().with(find)?;
    let mut args = signature.lift(memory.data(&caller), &params)?;
    let mut values = vec![wasmtime::component::Val::Bool(false); signature.has_result() as usize];
    caller.data_mut().with(|host, running, _| {
        host.give(running, &signature, &mut args)?;
        running.store.set_epoch_deadline(1);
        host.call(&mut running.store, func, &args, &mut values).map_err(|e| failed(import, e))?;
        values.iter_mut().try_for_each(|value| host.take(running, &signature, value))
    })?;
    let mut guest = Guest::new(caller.as_context_mut());
    let direct = signature.lower(&mut guest, &params, values.first())?;
    if let (Some(bits), [result]) = (direct, results) {
        *result = core_value(&ty.result(0).unwrap(), bits);
    }
    Ok(())
}

// What the session tells its code about calls, as the canonical ABI does.
const EVENT_SUBTASK: i32 = 1;
const EVENT_READ: i32 = 2;
const EVENT_CANCELLED: i32 = 6;
const STARTED: i32 = 1;
const RETURNED: i32 = 2;
const CANCELLED: i32 = 4;
/// What starting to read or write returns if it isn't done at once.
const BLOCKED: i32 = -1;
/// What a session's code returns when it has nothing to wait for any more.
const DONE: i32 = 1;

/// Starts a call of an async import. It never returns at once, so its result is written
/// when the session's code is told about it.
fn begin_import(
    mut caller: Caller<'_, Outside>,
    import: &Import,
    params: &[Val],
) -> wasmtime::Result<i32> {
    let memory = caller.data().memory.unwrap();
    let params: Vec<_> = params.iter().map(bits).collect();
    let find = |host: &mut Host, running: &mut Running, packages: &Packages| {
        host.find(running, import, packages)
    };
    let found = caller.data_mut().with(find)?;
    let args = found.1.lift(memory.data(&caller), &params)?;
    let to = if found.1.has_result() { *params.last().unwrap() as u32 } else { 0 };
    let call =
        caller.data_mut().with(|host, running, _| host.begin(running, import, found, args, to))?;
    Ok((call as i32) << 4 | STARTED)
}

/// Writes the result of a call that has ended. Returns the event for that and what it tells.
fn write_result(
    mut store: StoreContextMut<'_, Outside>,
    id: u32,
    mut value: wasmtime::component::Val,
) -> wasmtime::Result<[i32; 2]> {
    let calls = &mut store.data_mut().running.as_mut().unwrap().calls;
    let (expected, to) = (calls[&id].expected.clone(), calls[&id].to);
    match expected {
        Expected::Result(signature) => {
            signature.store(&mut Guest::new(store), to, &value)?;
            Ok([EVENT_SUBTASK, RETURNED])
        }
        Expected::Items(flow) => {
            // The session's code drops only calls of imports.
            calls.remove(&id);
            let done = Done::new(flow.is_future, &mut value);
            flow.store(&mut Guest::new(store), to, &done)?;
            Ok([done.event, done.code as i32])
        }
        Expected::Input => {
            calls.remove(&id);
            let wasmtime::component::Val::List(bytes) = value else { unreachable!("it read") };
            let bytes = bytes.iter().map(|byte| match byte {
                wasmtime::component::Val::U8(byte) => *byte,
                _ => unreachable!("they are bytes"),
            });
            let memory = store.data().memory.unwrap();
            let read = Ok(bytes.collect());
            Ok([EVENT_READ, standard::store_input(memory.data_mut(store), to, &read)? as i32])
        }
    }
}

/// Ends a call before it is done. It may have been done already.
fn cancel(
    caller: &mut Caller<'_, Outside>,
    call: u32,
) -> wasmtime::Result<Option<wasmtime::component::Val>> {
    let signal = caller.data().signal.clone();
    let count = caller.data().signals;
    caller.data_mut().with(|host, running, _| {
        let import = running.calls[&call].import.clone();
        let ended = host.cancel(running, call, (&signal, count));
        ended.map_err(|e| failed(&import, e))
    })
}

/// What the standard streams need.
fn standard(
    mut caller: Caller<'_, Outside>,
    name: &str,
    params: &[Val],
    results: &mut [Val],
) -> wasmtime::Result<()> {
    let outside = caller.data_mut();
    let memory = outside.memory.unwrap();
    let mut streams = std::mem::take(&mut outside.streams);
    let result = streams.call(name, params, (memory, caller.as_context_mut()));
    let ready = match &streams.input {
        Input::Process(ready) => Some(ready.clone()),
        Input::Other(_) => None,
    };
    let outside = caller.data_mut();
    outside.streams = streams;
    let result = result?;
    if name == "input_cancel"
        && let Some(running) = &mut outside.running
    {
        running.calls.remove(&standard::INPUT);
    }
    if let (Some(ready), "input_read", Some(Val::I32(-1))) = (ready, name, &result) {
        let to = params[0].unwrap_i32() as u32;
        outside.with(|host, running, _| host.read_input(running, to, ready))?;
    }
    results.iter_mut().zip(result).for_each(|(to, result)| *to = result);
    Ok(())
}

/// The operations of streams and futures whose other end is in a component.
fn channel(
    mut caller: Caller<'_, Outside>,
    name: &str,
    params: &[Val],
    results: &mut [Val],
) -> wasmtime::Result<()> {
    let word = |i: usize| params[i].unwrap_i32() as u32;
    if let Some(name) = name.strip_prefix("new ") {
        let (import, number) = caller.data().channels[name].clone();
        let ends = caller.data_mut().with(|host, running, packages| {
            let flows = host.flows(running, &import, packages)?;
            host.new_ends(running, &flows[number as usize])
        })?;
        results[0] = Val::I64((u64::from(ends[1]) << 32 | u64::from(ends[0])) as i64);
        return Ok(());
    }
    let id = word(0);
    results[..].iter_mut().for_each(|result| *result = Val::I32(BLOCKED));
    match name {
        "read" | "write"
            if caller.data().running.as_ref().is_none_or(|r| r.flow_of(id).is_none()) =>
        {
            Err(Lost::End.into())
        }
        "read" => caller
            .data_mut()
            .with(|host, running, _| host.transfer(running, id, word(1), word(2), None)),
        "write" => {
            let memory = caller.data().memory.unwrap();
            let flow = caller.data().running.as_ref().and_then(|running| running.flow_of(id));
            // A future has one item, even if the array says that it holds nothing.
            let count = if flow.as_ref().is_some_and(|flow| flow.is_future) { 1 } else { word(2) };
            let items = match flow {
                Some(flow) => flow.load(memory.data(&caller), word(1), count)?,
                None => Vec::new(),
            };
            caller
                .data_mut()
                .with(|host, running, _| host.transfer(running, id, 0, count, Some(items)))
        }
        emit::DROP_RESOURCE if caller.data().running.is_none() => Ok(()),
        emit::DROP_RESOURCE => {
            caller.data_mut().with(|host, running, _| host.drop_resource(running, id))
        }
        "drop-readable" | "drop-writable" if caller.data().running.is_none() => Ok(()),
        "drop-readable" | "drop-writable" => caller
            .data_mut()
            .with(|host, running, _| host.drop_end(running, id, name == "drop-writable")),
        "cancel-read" | "cancel-write" => {
            let running = caller.data().running.as_ref();
            let code = if running.is_none_or(|running| !running.calls.contains_key(&id)) {
                // It was lost with the components.
                flow::CANCELLED as i32
            } else {
                let value = cancel(&mut caller, id)?.expect("it tells how it ended");
                write_result(caller.as_context_mut(), id, value)?[1]
            };
            results[0] = Val::I32(code);
            Ok(())
        }
        _ => unreachable!("Abel uses no other operations"),
    }
}

/// The canonical ABI's own functions, for the one root that a session has. A call that isn't
/// known was lost with the components.
fn builtin(
    mut caller: Caller<'_, Outside>,
    name: &str,
    params: &[Val],
    results: &mut [Val],
) -> wasmtime::Result<()> {
    let word = |i: usize| params[i].unwrap_i32();
    let result = match name {
        "[context-get-0]" => caller.data().context,
        "[context-set-0]" => {
            caller.data_mut().context = word(0);
            return Ok(());
        }
        "[waitable-set-new]" => {
            let last = &mut caller.data_mut().last_set;
            *last += 1;
            *last
        }
        "[waitable-join]" => {
            let running = caller.data_mut().running.as_mut();
            if let Some(call) = running.and_then(|r| r.calls.get_mut(&(word(0) as u32))) {
                call.set = word(1) as u32;
            }
            return Ok(());
        }
        "[subtask-cancel]" => {
            let call = word(0) as u32;
            if caller.data().running.as_ref().is_none_or(|r| !r.calls.contains_key(&call)) {
                results[0] = Val::I32(CANCELLED);
                return Ok(());
            }
            match cancel(&mut caller, call)? {
                Some(value) => {
                    write_result(caller.as_context_mut(), call, value)?;
                    RETURNED
                }
                None => CANCELLED,
            }
        }
        "[subtask-drop]" => {
            if let Some(running) = &mut caller.data_mut().running {
                running.calls.remove(&(word(0) as u32));
            }
            return Ok(());
        }
        // Sets need no other upkeep.
        "[waitable-set-drop]" | "[task-cancel]" => return Ok(()),
        _ => unreachable!("Abel uses no other functions"),
    };
    results[0] = Val::I32(result);
    Ok(())
}

fn is_interrupt(error: &wasmtime::Error) -> bool {
    matches!(error.downcast_ref(), Some(wasmtime::Trap::Interrupt))
}

/// Explains a failure in another component, unless it is an interrupt.
fn failed(import: &Import, error: wasmtime::Error) -> wasmtime::Error {
    if is_interrupt(&error) {
        return wasmtime::Trap::Interrupt.into();
    }
    if let Some(I32Exit(status)) = error.downcast_ref() {
        let message = format!("the program asked to end with status {status}");
        let notes = vec!["a session goes on".to_owned()];
        return ImportFailed { message, notes }.into();
    }
    let message = format!("the import `{}` failed: {}", import.name, error.root_cause());
    let notes = vec![format!("it belongs to `{}`, which will be started again", import.module)];
    ImportFailed { message, notes }.into()
}

impl Session {
    pub fn new(loader: Box<dyn Loader>, packages: Packages) -> wasmtime::Result<Self> {
        Self::with_options(loader, packages, Options::default())
    }

    pub fn with_options(
        loader: Box<dyn Loader>,
        packages: Packages,
        options: Options,
    ) -> wasmtime::Result<Self> {
        let engine = Engine::new(&prelude::config())?;
        let host = Host::new(&engine);
        let wit = Box::new(packages.clone());
        let signal = Arc::new(Signal::default());
        let outside = Outside {
            packages,
            streams: Streams::default(),
            host,
            running: None,
            memory: None,
            support: None,
            signal: signal.clone(),
            signals: 0,
            context: 0,
            last_set: 0,
            channels: HashMap::new(),
        };
        let mut store = Store::new(&engine, outside);
        let ty = TableType::new(RefType::FUNCREF, 0, None)?;
        let table = Table::new(&mut store, ty, Ref::Func(None))?;
        let memory = Memory::new(&mut store, MemoryType::new(1, None)?)?;
        store.data_mut().memory = Some(memory);
        let (address, word) = runtime::INITIAL;
        memory.write(&mut store, address as usize, &word.to_le_bytes())?;
        let mut compiler = Compiler::new(loader, wit);
        let macros = MacroHost::new()?;
        let engines = vec![engine.clone(), macros.engine().clone()];
        let interrupter = Interrupter { engines, signal };
        compiler.macros = Box::new(macros);
        let Options { checked, fault, naive, .. } = options;
        if checked || naive || fault.is_some() {
            // The library's modules were compiled without these.
            compiler.forget_modules();
        }
        Ok(Self {
            compiler,
            store,
            table,
            memory,
            globals: HashMap::new(),
            resets: Vec::new(),
            tags: BTreeMap::new(),
            holders: HashMap::new(),
            restores: HashSet::new(),
            result: None,
            failures: Vec::new(),
            warnings: Vec::new(),
            imports: HashMap::new(),
            options,
            sites: vec![Vec::new(); prelude::module_count()],
            loaded: BTreeSet::new(),
            interrupter,
            is_starting: false,
            done: Vec::new(),
            stopped: None,
            served: None,
        })
    }

    pub fn interrupter(&self) -> Interrupter {
        self.interrupter.clone()
    }

    /// What `println` and `read-line` use.
    pub fn streams(&mut self) -> &mut Streams {
        &mut self.store.data_mut().streams
    }

    /// The components and host functions that the session can import. Those that are
    /// running are stopped.
    pub fn host(&mut self) -> &mut Host {
        let outside = self.store.data_mut();
        if let Some(running) = outside.running.take() {
            outside.host.retire(&running);
            self.clean_up();
        }
        &mut self.store.data_mut().host
    }

    pub(crate) fn exchanges(&self) -> &Exchanges {
        &self.store.data().host.exchanges
    }

    /// What the components may use, and what they were denied. This doesn't stop them.
    pub fn grants(&self) -> &Grants {
        &self.store.data().host.grants
    }

    /// Loads a file, and makes its namespace the current one.
    pub fn load_file(&mut self, name: &str, text: &str) -> Result<(), Error> {
        self.run(|compiler| compiler.load_file(name, text)).map(|_| ())
    }

    /// Loads a file that may be loaded already, defining again what changed in it. Returns the
    /// functions that stopped type-checking, with the reasons.
    pub fn reload_file(&mut self, name: &str, text: &str) -> Result<Broken, Error> {
        let (unit, _) = self.run(|compiler| compiler.reload_file(name, text))?;
        Ok(self.broken(&unit))
    }

    fn broken(&self, unit: &Unit) -> Broken {
        let state = self.compiler.state();
        let describe = |id: &DefId| {
            let def = state.def(*id);
            (def.name.clone(), def.broken.as_ref().unwrap().diagnostics.to_vec())
        };
        unit.broken.iter().map(describe).collect()
    }

    pub fn require(&mut self, namespace: &str) -> Result<(), Error> {
        self.run(|compiler| compiler.require(namespace)).map(|_| ())
    }

    pub fn eval(&mut self, form: &Form) -> Result<Evaluated, Error> {
        if let Some(asked) = self.asks_for_type(form) {
            let state = self.compiler.state();
            // As a value, a function that works with many types would have only one of them.
            let function = asked
                .symbol()
                .and_then(|name| state.describe(self.compiler.namespace(), name))
                .filter(|found| matches!(found.kind, "function" | "method"));
            let ty = match function {
                Some(found) => found.ty,
                None => self.compiler.type_of(asked).map_err(Error::Compile)?,
            };
            let ty = ty.ok_or_else(|| {
                Error::Compile(vec![Diagnostic::at(asked.span, "this has no type", "")])
            })?;
            return Ok(Evaluated { outcome: Outcome::Type(ty), broken: Vec::new() });
        }
        let (unit, value) = self.run(|compiler| compiler.eval(form))?;
        let broken = self.broken(&unit);
        let state = self.compiler.state();
        let outcome = match (value, unit.defined) {
            (Some(value), _) => Outcome::Value(value),
            (None, Some(id)) => {
                let def = state.def(id);
                Outcome::Defined(def.name.clone(), state.show_definition(id))
            }
            (None, None) if let Some(name) = unit.extended => {
                Outcome::Defined(name, "implementation".to_owned())
            }
            (None, None) => Outcome::Namespace(self.compiler.namespace().to_owned()),
        };
        Ok(Evaluated { outcome, broken })
    }

    /// The form in `(type form)`, unless the namespace has something else with that name.
    fn asks_for_type<'f>(&self, form: &'f Form) -> Option<&'f Form> {
        let [head, asked] = form.list()? else { return None };
        let symbol = head.symbol().filter(|_| head.name() == Some("type"))?;
        let own = self.compiler.state().describe(self.compiler.namespace(), symbol);
        own.is_none().then_some(asked)
    }

    /// The values of all definitions, in their flat form.
    fn roots(&mut self) -> Vec<(Type, Vec<u64>)> {
        let state = self.compiler.state();
        let mut roots = Vec::new();
        for (_, def) in state.defs().filter(|(_, def)| !def.is_released) {
            let DefKind::Value { ty, global, .. } = def.kind() else { continue };
            let count = Layouts::new(state).flat(ty).len();
            let parts: Option<Vec<_>> =
                (0..count).map(|i| self.globals.get(&global_name(*global, i)).copied()).collect();
            // A value that holds nothing has no globals.
            let Some(parts) = parts else { continue };
            roots.push((ty.clone(), parts));
        }
        let mut read = |parts: Vec<Global>| -> Vec<u64> {
            parts.iter().map(|global| bits(&global.get(&mut self.store))).collect()
        };
        roots.into_iter().map(|(ty, parts)| (ty, read(parts))).collect()
    }

    /// Checks that memory holds exactly what the session's definitions refer to.
    pub fn check_memory(&mut self) -> Result<(), String> {
        let roots = self.roots();
        let heap = Heap { state: self.compiler.state(), holders: &self.holders, tags: &self.tags };
        let links = heap.check(self.memory.data(&self.store), &roots, self.root())?;
        let running = self.store.data().running.as_ref();
        let Some(running) = running else { return Ok(()) };
        match (running.unused_ends(&links).count(), running.unused_resources(&links).count()) {
            (0, 0) => Ok(()),
            (0, count) => Err(format!("{count} resources are still there")),
            (count, _) => Err(format!("{count} ends of streams or futures are still open")),
        }
    }

    /// Lists what is in memory, by type.
    pub fn memory(&mut self) -> Result<heap::Memory, String> {
        let roots = self.roots();
        let heap = Heap { state: self.compiler.state(), holders: &self.holders, tags: &self.tags };
        heap.report(self.memory.data(&self.store), &roots, self.root())
    }

    /// Bytes of memory that are set aside for values, whether in use or not.
    pub fn memory_used(&self) -> u32 {
        crate::value::number(self.memory.data(&self.store), state::END, 4) as u32
    }

    /// Whether some bytes are anywhere in memory, freed or not.
    pub fn memory_contains(&self, bytes: &[u8]) -> bool {
        self.memory.data(&self.store).windows(bytes.len()).any(|window| window == bytes)
    }

    /// The root of the session's tasks, if there are any.
    fn root(&self) -> Option<u32> {
        Some(self.store.data().context as u32).filter(|root| *root != 0)
    }

    fn word(&self, at: u32) -> u32 {
        crate::value::number(self.memory.data(&self.store), at, 4) as u32
    }

    fn set_word(&mut self, at: u32, word: u32) {
        let memory = self.memory.data_mut(&mut self.store);
        memory[at as usize..][..4].copy_from_slice(&word.to_le_bytes());
    }

    fn fibers(&self) -> Vec<heap::Fiber> {
        let memory = self.memory.data(&self.store);
        self.root().map_or_else(Vec::new, |root| heap::fibers(memory, root))
    }

    /// Whether the form that runs is a task that isn't done.
    fn has_form(&self) -> bool {
        self.root().is_some_and(|root| self.word(root + root::MAIN) != 0)
    }

    /// Whether tasks go on although no form runs.
    pub fn has_tasks(&self) -> bool {
        self.root().is_some()
    }

    /// Makes the session usable after a trap, or after the components were lost. Ends the
    /// tasks that this interrupted, and frees what they were working on.
    pub(crate) fn clean_up(&mut self) {
        for global in &self.resets {
            global.set(&mut self.store, Val::I32(0)).unwrap();
        }
        self.set_word(state::FIBER, 0);
        self.set_word(state::ROOT, 0);
        self.set_word(state::BOUND, 0);
        self.set_word(state::STOPPED, 0);
        self.set_word(state::RECOVERIES, self.word(state::RECOVERIES).wrapping_add(1));
        if self.fibers().iter().any(|fiber| fiber.leaf == 0) {
            // Their code needs valid memory.
            self.repair_memory();
        }
        // They still do what they must at their end. That could also trap, but then there is
        // less to do the next time.
        while let Some(fiber) = self.fibers().iter().find(|fiber| fiber.leaf == 0) {
            let args = [Val::I32(fiber.address as i32)];
            let support = self.store.data().support.unwrap();
            self.store.set_epoch_deadline(1);
            if support.bury.call(&mut self.store, &args, &mut []).is_err() {
                self.repair_memory();
            }
        }
        let mut waiting = Vec::new();
        if let Some(root) = self.root() {
            for fiber in self.fibers() {
                let call = self.word(fiber.leaf + leaf::SUBTASK);
                if call != 0 {
                    waiting.push((fiber.address, call));
                }
            }
            // Those that wait for streams and futures.
            let memory = self.memory.data(&self.store);
            waiting.extend(heap::watched(memory));
            match &mut self.store.data_mut().running {
                Some(running) => {
                    running.calls.retain(|id, call| {
                        matches!(call.expected, Expected::Items(_))
                            || waiting.iter().any(|(_, call)| call == id)
                    });
                }
                None if !waiting.is_empty() => {
                    let args = [waiting[0].0, root].map(|word| Val::I32(word as i32));
                    let support = self.store.data().support.unwrap();
                    self.store.set_epoch_deadline(1);
                    let _ = support.lost.call(&mut self.store, &args, &mut []);
                    // Stopping one can stop others.
                    return self.clean_up();
                }
                None => {}
            }
        } else if let Some(running) = &mut self.store.data_mut().running {
            running.calls.retain(|_, call| matches!(call.expected, Expected::Items(_)));
        }
        let links = self.repair_memory();
        // Nothing can use the others any more, and nothing waits for what these do.
        let outside = self.store.data_mut();
        if outside.running.is_some() {
            let waiting: HashSet<_> = waiting.iter().map(|(_, call)| *call).collect();
            let signal = outside.signal.clone();
            let signal = (&*signal, signal.count());
            let keep = |host: &mut Host, running: &mut Running, _: &Packages| {
                host.keep_ends(running, &links, &waiting, signal)
            };
            if outside.with(keep).is_err() {
                // The components are gone.
                self.clean_up();
            }
        }
    }

    /// Frees what code that trapped was working on, and stops replacing imports, unless a
    /// task that waits will do that.
    /// Returns the numbers of the ends of streams and futures that are left.
    fn repair_memory(&mut self) -> HashSet<u32> {
        let guards = heap::guards(self.memory.data(&self.store), &self.fibers());
        let state = self.compiler.state();
        if !guards.iter().any(|function| self.restores.contains(function)) {
            for kind in state.replacements() {
                let DefKind::Value { ty, global, .. } = kind else { unreachable!() };
                for part in 0..Layouts::new(state).flat(ty).len() {
                    if let Some(global) = self.globals.get(&global_name(*global, part)) {
                        global.set(&mut self.store, Val::I32(0)).unwrap();
                    }
                }
            }
        }
        let roots = self.roots();
        let finished = self.word(state::FINISHED);
        let result = self.result.as_ref().filter(|_| finished != 0).map(|ty| (finished, ty));
        let tasks = self.root();
        let heap = Heap { state: self.compiler.state(), holders: &self.holders, tags: &self.tags };
        heap.repair(self.memory.data_mut(&mut self.store), &roots, tasks, result)
    }

    fn explain(&self, error: &wasmtime::Error) -> Diagnostic {
        let find = |name: Option<&str>| Some(&self.sites.get(name?.parse::<usize>().ok()?)?[..]);
        explain(error, self.compiler.state(), &self.compiler.sources, find)
    }

    /// Cleans up after an error. Returns it if it ended the form, and otherwise remembers it.
    fn recover(&mut self, error: wasmtime::Error) -> Option<wasmtime::Error> {
        let had_form = self.has_form();
        let diagnostic = self.explain(&error);
        self.clean_up();
        if had_form && !self.has_form() {
            return Some(error);
        }
        if error.is::<Stopped>() {
            // Only a part of the form can do that, such as one of a `par`, which then fails too.
            self.stopped = Some(diagnostic);
            return None;
        }
        self.failures.push(diagnostic.note("this ended a task that `spawn` started"));
        None
    }

    /// What may be mistakes in the definitions since the last call.
    pub fn take_warnings(&mut self) -> Vec<Diagnostic> {
        std::mem::take(&mut self.warnings)
    }

    /// Whether a task that no form waited for has failed since the last time.
    pub fn has_task_failures(&self) -> bool {
        !self.failures.is_empty() || self.has_handler_failures()
    }

    /// The traps in tasks that no form waited for, since the last time.
    pub fn take_task_failures(&mut self) -> Vec<Diagnostic> {
        std::mem::take(&mut self.failures)
    }

    /// Cancels all tasks, except for those that send what a component still relies on.
    pub fn cancel_tasks(&mut self) {
        self.listen();
        self.exchanges().stop_asking(None);
        if self.has_tasks() {
            let deliver = self.store.data().support.unwrap().deliver;
            // What goes wrong is remembered.
            let _ = self.step(deliver, &[EVENT_CANCELLED, 0, 0]);
        }
        // One may have started others at its end.
        let goes_on =
            |task: &heap::Fiber| self.word(task.address + fiber::STATE) & fiber::GOES_ON != 0;
        debug_assert!(self.fibers().iter().all(goes_on));
    }

    /// Lets tasks go on until none of them can, or until `is_enough`. Whoever sets that must
    /// call `Interrupter::wake` afterwards.
    pub fn run_tasks(&mut self, is_enough: &AtomicBool) {
        self.run_tasks_until(is_enough, false);
    }

    /// Like `run_tasks`, but stops when a task fails too.
    pub fn run_tasks_until_failure(&mut self, is_enough: &AtomicBool) {
        self.run_tasks_until(is_enough, true);
    }

    fn run_tasks_until(&mut self, is_enough: &AtomicBool, until_failure: bool) {
        // Meanwhile, input is for the prompt.
        let prompt = match &self.store.data().streams.input {
            Input::Process(ready) => ready.at_prompt.clone(),
            Input::Other(_) => Arc::default(),
        };
        prompt.store(true, Ordering::SeqCst);
        self.run_until(is_enough, until_failure);
        prompt.store(false, Ordering::SeqCst);
    }

    fn run_until(&mut self, is_enough: &AtomicBool, until_failure: bool) {
        while !self.has_task_failures() || !until_failure {
            self.listen();
            let Some(root) = self.root().filter(|_| !is_enough.load(Ordering::SeqCst)) else {
                return;
            };
            let support = self.store.data().support.unwrap();
            self.step(support.proceed, &[root as i32]).expect("no form runs");
            let set = self.root().map_or(0, |root| self.word(root + root::SET));
            if !self.can_go_on(set) {
                return;
            }
            let outside = self.store.data();
            let (signal, count) = (outside.signal.clone(), outside.signals);
            self.next(set, &signal, count).expect("no form runs");
        }
    }

    /// Whether something can still come for the tasks that wait.
    fn can_go_on(&self, set: u32) -> bool {
        let mut calls = self.store.data().running.iter().flat_map(|r| r.calls.values());
        calls.any(|call| call.set == set)
    }

    /// Compiles a change and runs its code. If either fails, the change is undone.
    pub(crate) fn run(
        &mut self,
        change: impl FnOnce(&mut Compiler) -> Result<Unit, Vec<Diagnostic>>,
    ) -> Result<(Unit, Option<Value>), Error> {
        self.listen();
        self.stopped = None;
        self.done.clear();
        let saved = self.compiler.save();
        let unit = change(&mut self.compiler).map_err(Error::Compile)?;
        let outside = self.store.data();
        // It may have been interrupted while it was compiled.
        let result = match outside.signal.count() > outside.signals {
            true => Err(wasmtime::Trap::Interrupt.into()),
            false => self.execute(&unit),
        };
        match result {
            Ok(value) => {
                self.warnings.extend(unit.warnings.iter().cloned());
                Ok((unit, value))
            }
            Err(error) => {
                let explained = self.stopped.take();
                let diagnostic = explained.unwrap_or_else(|| self.explain(&error));
                let undo = self.compiler.restore(saved, &unit);
                let done = std::mem::take(&mut self.done);
                self.compiler.keep_values(&done);
                self.execute(&undo).expect("replacing functions runs no code");
                self.set_word(state::FINISHED, 0);
                self.clean_up();
                Err(Error::Trap(diagnostic))
            }
        }
    }

    /// Forgets interrupts so far. Later ones stop what the session does.
    fn listen(&mut self) {
        let outside = self.store.data_mut();
        outside.signals = outside.signal.count();
    }

    fn execute(&mut self, unit: &Unit) -> wasmtime::Result<Option<Value>> {
        if unit.functions.is_empty()
            && unit.values.is_empty()
            && unit.replaced.is_empty()
            && unit.entry.is_none()
            && unit.last.is_none()
            && unit.modules.is_empty()
        {
            return Ok(None);
        }
        let sources = self.compiler.state().channel_sources();
        self.store.data_mut().channels = sources.map(|(name, at)| (name, at.clone())).collect();
        for index in &unit.modules {
            self.load_module(*index)?;
        }
        let name = self.sites.len().to_string();
        let state = self.compiler.state();
        let output = emit::session(state, unit, &name, self.compiler.slots(), self.options);
        self.compiler.reserve_slots(output.slots);
        self.sites.push(output.sites);
        self.tags.extend(output.tags);
        self.holders.extend(output.holders);
        self.restores.extend(output.restores);
        self.grow()?;
        let module = Module::new(self.store.engine(), &output.wasm)?;
        let (instance, saved) = self.instantiate(&module)?;
        self.done.clear();
        if let Err(error) = self.initialize(&instance, &output.old, &output.steps) {
            // The library's values stay, because tasks that go on can use them.
            let state = self.compiler.state();
            let mut kept = Vec::new();
            for id in self.done.iter().filter(|id| state.is_library(**id)) {
                let DefKind::Value { ty, global, .. } = state.def(*id).kind() else { continue };
                let parts = 0..Layouts::new(state).flat(ty).len();
                kept.extend(parts.map(|part| self.globals[&global_name(*global, part)]));
            }
            let kept: Vec<_> =
                kept.into_iter().map(|global| (global, global.get(&mut self.store))).collect();
            for (global, value) in saved.into_iter().chain(kept) {
                global.set(&mut self.store, value)?;
            }
            return Err(error);
        }
        self.done.clone_from(&unit.values);
        if let Some(id) = unit.last {
            return Ok(Some(self.kept(id)));
        }
        let Some((ty, _)) = &unit.entry else { return Ok(None) };
        let eval = instance.get_func(&mut self.store, EVAL).unwrap();
        let finish = instance.get_func(&mut self.store, FINISH);
        let last = finish.unwrap_or(eval);
        let mut results = vec![Val::I32(0); last.ty(&self.store).results().len()];
        if finish.is_some() {
            self.start(eval, ty)?;
        }
        last.call(&mut self.store, &[], &mut results)?;
        let memory = self.memory.data(&self.store);
        let state = self.compiler.state();
        let value = Value::read(state, self.compiler.namespace(), ty, &results, memory)
            .with_type(state.show_modes(ty, &unit.entry_modes));
        if let Some(release) = instance.get_func(&mut self.store, RELEASE) {
            release.call(&mut self.store, &results, &mut [])?;
        }
        Ok(Some(value))
    }

    /// Makes room in the table for the functions of all modules.
    fn grow(&mut self) -> wasmtime::Result<()> {
        let missing = u64::from(self.compiler.slots()).saturating_sub(self.table.size(&self.store));
        if missing > 0 {
            // Grow geometrically, since most evaluations add a slot.
            let extra = missing.max(self.table.size(&self.store)).max(64);
            self.table.grow(&mut self.store, extra, Ref::Func(None))?;
        }
        Ok(())
    }

    /// Loads one of the library's modules, whose functions then can be called.
    fn load_module(&mut self, index: u32) -> wasmtime::Result<()> {
        if self.loaded.contains(&index) {
            return Ok(());
        }
        let (module, details) = prelude::library(self.store.engine(), index)?;
        self.sites[index as usize] = details.sites;
        self.tags.extend(details.tags);
        self.holders.extend(details.holders);
        self.restores.extend(details.restores);
        self.grow()?;
        self.instantiate(&module)?;
        self.loaded.insert(index);
        Ok(())
    }

    /// Puts a module's functions into the table. Returns the instance, and what the globals that
    /// it uses hold.
    fn instantiate(&mut self, module: &Module) -> wasmtime::Result<(Instance, Vec<(Global, Val)>)> {
        let mut imports: Vec<Extern> = Vec::new();
        let mut saved = Vec::new();
        for import in module.imports() {
            if import.module() != SESSION {
                let lowered = import.name().strip_prefix("[async-lower]");
                let (suspends, name) = (lowered.is_some(), lowered.unwrap_or(import.name()));
                let (module, name) = (import.module().to_owned(), name.to_owned());
                let name = Import { module, name, suspends };
                let ty = import.ty().unwrap_func().clone();
                imports.push(self.import(name, ty)?.into());
                continue;
            }
            imports.push(match import.name() {
                TABLE => self.table.into(),
                MEMORY => self.memory.into(),
                name => {
                    let ty = import.ty().unwrap_global().content().clone();
                    let global = self.global(name, ty)?;
                    saved.push((global, global.get(&mut self.store)));
                    global.into()
                }
            });
        }
        self.store.set_epoch_deadline(1);
        let instance = Instance::new(&mut self.store, module, &imports)?;
        for export in module.exports().filter(|e| e.name().starts_with(RESET)) {
            self.resets.extend(instance.get_global(&mut self.store, export.name()));
        }
        Ok((instance, saved))
    }

    /// Computes the values that a module defines. `old` names the globals with those that
    /// it replaces, if it does this in steps, and `steps` has the types.
    fn initialize(
        &mut self,
        instance: &Instance,
        old: &[String],
        steps: &[(DefId, Type)],
    ) -> wasmtime::Result<()> {
        let old: Vec<_> = old.iter().map(|name| self.globals[name]).collect();
        let old: Vec<_> = old.iter().map(|global| global.get(&mut self.store)).collect();
        let mut step = 0;
        while let Some(first) = instance.get_func(&mut self.store, &format!("{INIT_ONE}{step}")) {
            match instance.get_func(&mut self.store, &format!("{KEEP_ONE}{step}")) {
                Some(keep) => {
                    self.start(first, &steps[step].1)?;
                    keep.call(&mut self.store, &[], &mut [])?;
                }
                None => first.call(&mut self.store, &[], &mut [])?,
            }
            self.done.push(steps[step].0);
            step += 1;
        }
        match instance.get_func(&mut self.store, INIT) {
            Some(init) => init.call(&mut self.store, &old, &mut []),
            None => Ok(()),
        }
    }

    /// Runs code that can wait until its result, which has the given type, is ready. Other
    /// tasks go on meanwhile.
    fn start(&mut self, start: Func, ty: &Type) -> wasmtime::Result<()> {
        self.result = Some(ty.clone());
        let mut code = self.step(start, &[]);
        while let Ok(waits) = code
            && waits != DONE
        {
            let outside = self.store.data();
            let (signal, count) = (outside.signal.clone(), outside.signals);
            code = match self.next(waits as u32 >> 4, &signal, count) {
                Ok(Some(code)) => Ok(code),
                Err(error) => Err(error),
                Ok(None) => {
                    // Let the form clean up. Another signal stops that too.
                    self.listen();
                    let interrupt = self.store.data().support.unwrap().interrupt;
                    let ended = self.step(interrupt, &[]);
                    ended.and(Err(wasmtime::Trap::Interrupt.into()))
                }
            };
        }
        self.result = None;
        code.map(|_| ())
    }

    /// Runs some of the session's code, and what can go on after that. A trap ends only the
    /// tasks that it interrupts. If that is the form, this fails. An interrupt always ends the
    /// form as well: it would go on without what the task was doing.
    fn step(&mut self, func: Func, args: &[i32]) -> wasmtime::Result<i32> {
        let (mut func, mut args) = (func, args.to_vec());
        let mut failure = None;
        loop {
            let mut code = [Val::I32(DONE)];
            let words: Vec<_> = args.iter().map(|word| Val::I32(*word)).collect();
            self.store.set_epoch_deadline(1);
            if let Err(error) = func.call(&mut self.store, &words, &mut code) {
                let is_interrupt = is_interrupt(&error);
                failure = self.recover(error).or(failure);
                if is_interrupt && self.has_form() {
                    failure = Some(wasmtime::Trap::Interrupt.into());
                    (func, args) = (self.store.data().support.unwrap().interrupt, Vec::new());
                    continue;
                }
                // Others can be waiting for those that it ended.
                if let Some(root) = self.root() {
                    (func, args) = (self.store.data().support.unwrap().proceed, vec![root as i32]);
                    continue;
                }
            }
            return failure.map_or(Ok(code[0].unwrap_i32()), Err);
        }
    }

    /// Waits for a call in a set, and continues the task that made it.
    /// Returns `None` if `signal` is sent before that.
    fn next(&mut self, set: u32, signal: &Signal, count: u64) -> wasmtime::Result<Option<i32>> {
        if !self.can_go_on(set) {
            let interrupt = self.store.data().support.unwrap().interrupt;
            self.step(interrupt, &[])?;
            return Err(Deadlock.into());
        }
        let next = self.store.data_mut().with(|host, running, _| {
            // If the components fail, it isn't known because of which call.
            let first = running.calls.values().find(|call| call.set == set);
            let first = first.expect("there is one").import.clone();
            let next = host.next_ended(running, |_, call| call.set == set, (signal, count));
            let Some((call, result)) = next.map_err(|e| failed(&first, e))? else {
                return Ok(None);
            };
            let import = &running.calls[&call].import;
            Ok(Some((call, result.map_err(|e| failed(import, e))?)))
        });
        let (call, value) = match next {
            Ok(Some(next)) => next,
            Ok(None) => return Ok(None),
            Err(error) => {
                let is_interrupt = is_interrupt(&error);
                if let Some(error) = self.recover(error) {
                    return Err(error);
                }
                if is_interrupt && self.has_form() {
                    // The form would go on without what the components were doing.
                    return Ok(None);
                }
                return match self.root() {
                    Some(root) => {
                        let proceed = self.store.data().support.unwrap().proceed;
                        self.step(proceed, &[root as i32]).map(Some)
                    }
                    None => Ok(Some(DONE)),
                };
            }
        };
        let value = value.expect("only the session cancels calls");
        // An interrupt that came with it must not stop this. It is noticed after it.
        self.store.set_epoch_deadline(1);
        let [event, code] = write_result(self.store.as_context_mut(), call, value)?;
        let deliver = self.store.data().support.unwrap().deliver;
        self.step(deliver, &[event, call as i32, code]).map(Some)
    }

    /// Reads a value from the globals that hold it.
    pub(crate) fn kept(&mut self, id: DefId) -> Value {
        let state = self.compiler.state();
        let DefKind::Value { ty, global, .. } = state.def(id).kind() else { unreachable!() };
        let count = Layouts::new(state).flat(ty).len();
        let parts: Vec<_> = (0..count).map(|i| self.globals[&global_name(*global, i)]).collect();
        let flat: Vec<_> = parts.iter().map(|part| part.get(&mut self.store)).collect();
        let memory = self.memory.data(&self.store);
        let value = Value::read(state, self.compiler.namespace(), ty, &flat, memory);
        value.with_type(state.show_value(id))
    }

    /// The function that stands for an import in the session's modules.
    fn import(&mut self, import: Import, ty: FuncType) -> wasmtime::Result<Func> {
        if let Some(func) = self.imports.get(&import) {
            return Ok(*func);
        }
        let is_channel = import.module == emit::CHANNEL;
        let is_standard = import.module == emit::STANDARD;
        let is_builtin = import.module.ends_with("$root") && import.is_builtin();
        if self.store.data().support.is_none() && !is_standard && !(is_builtin && self.is_starting)
        {
            self.is_starting = true;
            let module = prelude::module(self.store.engine(), &emit::support(self.options))?;
            let mut imports: Vec<Extern> = Vec::new();
            for import in module.imports() {
                imports.push(match (import.module(), import.name()) {
                    (SESSION, TABLE) => self.table.into(),
                    (SESSION, _) => self.memory.into(),
                    (module, name) => {
                        let name = name.strip_prefix("[async-lower]").unwrap_or(name);
                        let (module, name) = (module.to_owned(), name.to_owned());
                        let ty = import.ty().unwrap_func().clone();
                        self.import(Import { module, name, suspends: false }, ty)?.into()
                    }
                });
            }
            let instance = Instance::new(&mut self.store, &module, &imports)?;
            let mut find = |name| instance.get_func(&mut self.store, name).unwrap();
            let [deliver, proceed, interrupt, lost, bury] = emit::TASKS.map(&mut find);
            let allocate = find(REALLOC);
            let support = Support { allocate, deliver, proceed, interrupt, lost, bury };
            self.store.data_mut().support = Some(support);
        }
        let name = import.clone();
        let func = Func::new(&mut self.store, ty.clone(), move |caller, params, results| {
            if is_builtin {
                builtin(caller, &import.name, params, results)
            } else if is_standard {
                standard(caller, &import.name, params, results)
            } else if is_channel {
                channel(caller, &import.name, params, results)
            } else if import.suspends {
                results[0] = Val::I32(begin_import(caller, &import, params)?);
                Ok(())
            } else {
                call_import(caller, &import, &ty, params, results)
            }
        });
        self.imports.insert(name, func);
        Ok(func)
    }

    fn global(&mut self, name: &str, ty: ValType) -> wasmtime::Result<Global> {
        if let Some(global) = self.globals.get(name) {
            return Ok(*global);
        }
        let zero = Val::default_for_ty(&ty).unwrap();
        let global = Global::new(&mut self.store, GlobalType::new(ty, Mutability::Var), zero)?;
        self.globals.insert(name.to_owned(), global);
        Ok(global)
    }
}
