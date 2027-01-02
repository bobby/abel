//! Runs the code of a session.
//!
//! This knows nothing about the compiler. All that it needs comes in patches.

use crate::calls::{Answer, Expected, Signal};
use crate::copy;
use crate::flow::{self, Lost};
use crate::heap::{self, Heap};
use crate::host::{Host, Kind, Losses, Running};
use crate::image::{Open, Pages, Runtime as Image, Step};
use crate::journal::{self, Effect, Moment, Notes, Problem, Stop, Written};
use crate::prelude;
use crate::read::{Tree, bits, number};
use crate::serve::Exchanges;
use crate::standard::{self, Input, Stopped, Streams};
use crate::trap::Trouble;
use crate::wasi::Grants;
use abel_compiler::emit::{
    self, Details, EVAL, FINISH, INIT, INIT_ONE, KEEP_ONE, LITERAL, MEMORY, Options, REALLOC,
    RELEASE, RESET, SESSION, TABLE, global_name,
};
use abel_compiler::patch::{Held, Patch, Revision, Run, TypeTable, flat_count};
use abel_compiler::runtime;
use abel_compiler::runtime::layout::{fiber, leaf, root, state};
use abel_compiler::wit::Import;
use abel_compiler::{DefId, Type};
use abel_wit::Packages;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use tokio::sync::oneshot;
use wasmtime::{
    AsContextMut, Caller, Engine, Extern, Func, FuncType, Global, GlobalType, Instance, Memory,
    MemoryType, Module, Mutability, Ref, RefType, Store, StoreContextMut, StoreHookState, Table,
    TableType, UpdateDeadline, Val, ValType,
};

/// A running session, which patches change. What these don't say isn't known here.
///
/// Its store must never hold components: Wasmtime disables a store that has them after
/// any trap (see `prototypes/m0/FINDINGS.md`). Those that are imported are in another.
pub(crate) struct Runtime {
    store: Store<Outside>,
    table: Table,
    memory: Memory,
    /// The last patch that was applied.
    revision: Revision,
    types: TypeTable,
    /// The values of definitions, by the number in the names of their globals.
    values: BTreeMap<u32, Root>,
    /// Values that are being replaced, which their globals may not hold any more.
    replaced: Vec<(u32, Type, Vec<u64>)>,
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
    failures: Vec<Trouble>,
    /// What was lost with components that failed.
    restarts: Vec<Restart>,
    /// The functions that stand for imports.
    imports: HashMap<Import, Func>,
    options: Options,
    /// Where each module can trap, by its name.
    sites: HashMap<String, Arc<Details>>,
    /// The library's modules that are there.
    loaded: BTreeSet<u32>,
    /// Whether the functions for the host are being loaded.
    is_starting: bool,
    /// Why `?` ended a part of the form that runs.
    stopped: Option<Trouble>,
    /// How the code came to be what it is.
    steps: Vec<Arc<Step>>,
    /// All globals, in the order in which they were made.
    cells: Vec<Global>,
    pages: Pages,
}

/// The value of a definition, which keeps blocks in memory.
#[derive(Clone)]
pub(crate) struct Root {
    ty: Type,
    /// Whether it is what is called instead of an import.
    is_replacement: bool,
}

/// A patch that failed. Apart from what it says, the session is as it was before.
pub(crate) struct Failure {
    pub trouble: Trouble,
    /// The values of the library that stay.
    pub kept: Vec<DefId>,
}

/// What must be put back if a patch fails.
#[derive(Default)]
struct Undo {
    /// The functions that were in the table.
    functions: Vec<(u32, Func)>,
    /// The globals that hold the values of new definitions.
    added: Vec<u32>,
    channels: Option<HashMap<String, (Import, u32)>>,
    /// What the globals of the patch's values held.
    globals: Vec<(DefId, Global, Val)>,
    /// The values that the patch has computed.
    done: Vec<DefId>,
}

/// The globals that hold the parts of a value, if it was computed.
fn parts(
    globals: &HashMap<String, Global>,
    types: &TypeTable,
    global: u32,
    ty: &Type,
) -> Option<Vec<Global>> {
    (0..flat_count(types, ty))
        .map(|part| globals.get(&global_name(global, part)).copied())
        .collect()
}

/// What a session's values still refer to, but lost when its components were started again.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Restart {
    /// Where the import is from that failed, if that is known.
    pub module: Option<String>,
    pub streams: usize,
    pub futures: usize,
    pub resources: usize,
    /// How many tasks ended because of it. This is only known if the session went back to a branch.
    pub tasks: usize,
}

impl std::fmt::Display for Restart {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "components were started again")?;
        if let Some(module) = &self.module {
            write!(f, " for `{module}`")?;
        }
        let &Self { streams, futures, resources, tasks, .. } = self;
        let kinds =
            [(streams, "stream"), (futures, "future"), (resources, "resource"), (tasks, "task")];
        let kinds = kinds.iter().filter(|(count, _)| *count > 0);
        let lost: Vec<_> = kinds
            .map(|(count, name)| format!("{count} {name}{}", if *count == 1 { "" } else { "s" }))
            .collect();
        let verb = if streams + futures + resources + tasks == 1 { "is" } else { "are" };
        let list = match &lost[..] {
            [] => return Ok(()),
            [one] => one.clone(),
            [all @ .., last] => format!("{} and {last}", all.join(", ")),
        };
        write!(f, "; {list} {verb} lost")
    }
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

/// Why a session has no host.
const PAUSED: &str = "a paused session runs nothing";

/// What imported functions need.
struct Outside {
    packages: Arc<Packages>,
    streams: Streams,
    /// Nothing while the session is paused, since another one has it.
    host: Option<Box<Host>>,
    /// How to stop calls, while the session is paused.
    stops: HashMap<u32, oneshot::Receiver<()>>,
    /// What is recorded or replayed, if anything is.
    tape: Option<journal::Shared>,
    /// What a function of the host has done to memory, while that is recorded.
    /// What the current call of the session's code has printed, if that is recorded.
    printed: Vec<(bool, journal::Bytes)>,
    notes: Option<Notes>,
    /// The task that asks for requests, while the session is paused.
    asking: u64,
    /// Whether nothing may reach what is outside of the session.
    is_cut_off: bool,
    /// Whether the host allocates memory for the result of an import.
    is_writing: bool,
    /// The components, once an import has been called.
    running: Option<Running>,
    /// What this had in components that another session got.
    losses: Option<Losses>,
    /// Whether a task asked for requests then.
    has_asked: bool,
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

/// Session memory while the host reads and writes what imports take and return.
struct Guest<'a> {
    store: StoreContextMut<'a, Outside>,
    memory: Memory,
}

impl<'a> Guest<'a> {
    fn new(store: StoreContextMut<'a, Outside>) -> Self {
        let memory = store.data().memory.unwrap();
        Self { store, memory }
    }
}

impl copy::Memory for Guest<'_> {
    fn data(&mut self) -> &mut [u8] {
        self.memory.data_mut(&mut self.store)
    }

    fn wrote(&mut self, at: u32, size: u32) {
        if let Some(notes) = &mut self.store.data_mut().notes {
            notes.write(at, size);
        }
    }

    fn allocate(&mut self, size: u32, align: u32) -> wasmtime::Result<u32> {
        if let Some(notes) = &mut self.store.data_mut().notes {
            notes.allocated.push((size, align));
        }
        let args = [0, 0, align, size].map(|word| Val::I32(word as i32));
        let mut result = [Val::I32(0)];
        let allocate = self.store.data().support.unwrap().allocate;
        allocate.call(&mut self.store, &args, &mut result)?;
        Ok(result[0].unwrap_i32() as u32)
    }
}

/// Decides what happens to the session's code after an interrupt. It must not stop the host when a
/// result of an import is there, or the handles in it would be lost. It is noticed after that.
fn interrupted(store: StoreHookState<'_, Outside>) -> wasmtime::Result<UpdateDeadline> {
    Ok(match store.data().is_writing {
        true => UpdateDeadline::Continue(0),
        false => UpdateDeadline::Interrupt,
    })
}

/// Runs `action` with the components and the session's memory.
fn with<T>(
    mut store: StoreContextMut<'_, Outside>,
    action: impl FnOnce(&mut Host, &mut Running, &Packages, &mut Guest) -> wasmtime::Result<T>,
) -> wasmtime::Result<T> {
    let outside = store.data_mut();
    if outside.is_cut_off {
        return Err(Lost::End.into());
    }
    if outside.tape.as_ref().is_some_and(|tape| tape.lock().is_closed()) {
        return Err(journal::over());
    }
    let mut host = outside.host.take().expect(PAUSED);
    let mut running = outside.running.take().unwrap_or_else(|| host.start());
    let packages = outside.packages.clone();
    outside.is_writing = true;
    let result =
        action(&mut host, &mut running, &packages, &mut Guest::new(store.as_context_mut()));
    let outside = store.data_mut();
    outside.is_writing = false;
    (outside.host, outside.running) = (Some(host), Some(running));
    result
}

impl Outside {
    /// The journal, unless nothing reaches the outside anyway.
    fn tape(&self) -> Option<&journal::Shared> {
        self.tape.as_ref().filter(|_| !self.is_cut_off)
    }
}

/// Runs something that writes results to the session's memory. Also returns what it did, if that is
/// recorded.
fn note<T>(
    store: &mut StoreContextMut<'_, Outside>,
    action: impl FnOnce(&mut StoreContextMut<'_, Outside>) -> wasmtime::Result<T>,
    results: impl FnOnce(&T) -> Vec<u64>,
) -> (wasmtime::Result<T>, std::result::Result<Written, Problem>) {
    store.data_mut().notes = Some(Notes::default());
    let result = action(store);
    let notes = store.data_mut().notes.take().unwrap_or_default();
    let memory = store.data().memory.unwrap();
    let written = match &result {
        Ok(value) => Ok(notes.finish(results(value), memory.data(&*store))),
        Err(error) => Err(Problem::new(error)),
    };
    (result, written)
}

/// Does again what a function of the host did.
fn write_again(store: StoreContextMut<'_, Outside>, written: &Written) -> wasmtime::Result<()> {
    use copy::Memory;
    let mut guest = Guest::new(store);
    for (size, align) in &written.allocated {
        guest.allocate(*size, *align)?;
    }
    for (at, bytes) in &written.memory {
        let room =
            guest.data().get_mut(*at as usize..).and_then(|all| all.get_mut(..bytes.0.len()));
        room.ok_or(wasmtime::Trap::MemoryOutOfBounds)?.copy_from_slice(&bytes.0);
    }
    Ok(())
}

/// Asks what is outside for something, or the journal. `name` says what, and `action` does it. The
/// results have the types `returns`.
fn ask(
    caller: &mut Caller<'_, Outside>,
    name: impl Fn() -> String,
    params: &[Val],
    (results, returns): (&mut [Val], &[ValType]),
    action: impl FnOnce(&mut StoreContextMut<'_, Outside>, &mut [Val]) -> wasmtime::Result<()>,
) -> wasmtime::Result<()> {
    let Some(tape) = caller.data().tape().cloned() else {
        return action(&mut caller.as_context_mut(), results);
    };
    let params: Vec<_> = params.iter().map(bits).collect();
    if tape.lock().is_recording() {
        let mut store = caller.as_context_mut();
        let (result, written) = note(
            &mut store,
            |store| action(store, results).map(|()| results.iter().map(bits).collect()),
            Vec::clone,
        );
        tape.lock().record(Effect::Called { name: name(), params, result: written });
        return result.map(|_| ());
    }
    if tape.lock().is_over()
        && let Some(result) = after_replay(&name())
    {
        results.iter_mut().for_each(|to| *to = Val::I32(result as i32));
        return Ok(());
    }
    let written = tape.lock().expect(
        || format!("a call of `{}`", name()),
        |next| match next {
            Effect::Called { name: found, params: with, result }
                if *found == name() && *with == params =>
            {
                Some(result.clone())
            }
            _ => None,
        },
    )??;
    write_again(caller.as_context_mut(), &written)?;
    for ((to, ty), bits) in results.iter_mut().zip(returns).zip(&written.results) {
        *to = core_value(ty, *bits);
    }
    Ok(())
}

/// What the code is told after a replay about what it needs nobody for. All else fails.
fn after_replay(name: &str) -> Option<u32> {
    Some(match name {
        "stream cancel-read" | "stream cancel-write" => flow::CANCELLED,
        "[subtask-cancel]" => CANCELLED as u32,
        "input_read" => standard::ENDED,
        _ if name.starts_with("stream drop") => 0,
        _ => return None,
    })
}

/// Calls an import for the session's code.
fn call_import(
    mut caller: StoreContextMut<'_, Outside>,
    import: &Import,
    ty: &FuncType,
    params: &[Val],
    results: &mut [Val],
) -> wasmtime::Result<()> {
    let params: Vec<_> = params.iter().map(bits).collect();
    let direct = with(caller.as_context_mut(), |host, running, packages, memory| {
        let found = host.find(running, import, packages)?;
        host.call_sync(running, import, &found, &params, memory)
    })?;
    if let (Some(bits), [result]) = (direct, results) {
        *result = core_value(&ty.result(0).unwrap(), bits);
    }
    Ok(())
}

/// A core value from its bits.
fn core_value(ty: &ValType, bits: u64) -> Val {
    match ty {
        ValType::I32 => Val::I32(bits as i32),
        ValType::I64 => Val::I64(bits as i64),
        ValType::F32 => Val::F32(bits as u32),
        ValType::F64 => Val::F64(bits),
        _ => unreachable!("Abel uses no other core types"),
    }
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
    mut caller: StoreContextMut<'_, Outside>,
    import: &Import,
    params: &[Val],
) -> wasmtime::Result<i32> {
    let params: Vec<_> = params.iter().map(bits).collect();
    let call = with(caller.as_context_mut(), |host, running, packages, memory| {
        let found = host.find(running, import, packages)?;
        host.begin(running, import, found, &params, memory)
    })?;
    Ok((call as i32) << 4 | STARTED)
}

/// Writes the result of a call that has ended. Returns the event for that and what it tells.
fn write_result(
    store: StoreContextMut<'_, Outside>,
    id: u32,
    answer: Answer,
) -> wasmtime::Result<[i32; 2]> {
    with(store, |host, running, _, memory| {
        let call = &running.calls[&id];
        let answer = match answer {
            Answer::Value(answer) => answer,
            Answer::Event(event) => {
                running.calls.remove(&id);
                return Ok(event);
            }
            Answer::Bytes(bytes) => {
                let to = call.to;
                running.calls.remove(&id);
                let code = standard::store_input(copy::Memory::data(memory), to, &Ok(bytes))?;
                copy::Memory::wrote(memory, to, code >> 4);
                return Ok([EVENT_READ, code as i32]);
            }
        };
        if let Expected::Result(found) = &call.expected {
            let (found, to) = (found.clone(), call.to);
            let called = found.called();
            if let Some(result) = called.result.as_ref().filter(|_| called.is_in_memory) {
                host.take_result(running, (found.group, result), answer, (memory, to))?;
            }
            return Ok([EVENT_SUBTASK, RETURNED]);
        }
        // The session's code drops only calls of imports.
        let call = running.calls.remove(&id).expect("it was found above");
        Ok(host.finish(running, &call, answer, memory)?.0)
    })
}

/// Ends a call before it is done. It may have been done already.
fn cancel(
    caller: &mut StoreContextMut<'_, Outside>,
    call: u32,
) -> wasmtime::Result<Option<Answer>> {
    let signal = caller.data().signal.clone();
    let count = caller.data().signals;
    with(caller.as_context_mut(), |host, running, _, _| {
        host.cancel(running, call, (&signal, count))
    })
}

/// What the standard streams need.
fn standard(
    mut caller: StoreContextMut<'_, Outside>,
    name: &str,
    params: &[Val],
    results: &mut [Val],
) -> wasmtime::Result<()> {
    let memory = caller.data().memory.unwrap();
    if name == "output_write" && caller.data().tape().is_some_and(|tape| tape.lock().is_recording())
    {
        let [at, count, to] = [0, 1, 2].map(|i| params[i].unwrap_i32() as u32 as usize);
        let bytes = memory.data(&caller).get(at..).and_then(|all| all.get(..count));
        let printed = (to == 2, journal::Bytes(bytes.unwrap_or_default().to_vec()));
        caller.data_mut().printed.push(printed);
    }
    let mut streams = std::mem::take(&mut caller.data_mut().streams);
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
    if let ("input_read", Some(Val::I32(code)), Some(notes)) =
        (name, &result, &mut caller.data_mut().notes)
        && *code != -1
    {
        notes.write(params[0].unwrap_i32() as u32, *code as u32 >> 4);
    }
    if let (Some(ready), "input_read", Some(Val::I32(-1))) = (ready, name, &result) {
        let to = params[0].unwrap_i32() as u32;
        with(caller.as_context_mut(), |host, running, _, _| host.read_input(running, to, ready))?;
    }
    results.iter_mut().zip(result).for_each(|(to, result)| *to = result);
    Ok(())
}

/// The operations of streams and futures whose other end is in a component.
fn channel(
    mut caller: StoreContextMut<'_, Outside>,
    name: &str,
    params: &[Val],
    results: &mut [Val],
) -> wasmtime::Result<()> {
    let word = |i: usize| params[i].unwrap_i32() as u32;
    if let Some(name) = name.strip_prefix("new ") {
        let (import, number) = caller.data().channels[name].clone();
        let ends = with(caller.as_context_mut(), |host, running, packages, _| {
            host.new_ends(running, (&import, number), packages)
        })?;
        results[0] = Val::I64((u64::from(ends[1]) << 32 | u64::from(ends[0])) as i64);
        return Ok(());
    }
    let id = word(0);
    results[..].iter_mut().for_each(|result| *result = Val::I32(BLOCKED));
    let is_running = caller.data().running.is_some();
    let store = caller.as_context_mut();
    match name {
        "read" => with(store, |host, running, _, _| host.read(running, id, word(1), word(2))),
        "write" => with(store, |host, running, _, memory| {
            host.write(running, id, (copy::Memory::data(memory), word(1)), word(2))
        }),
        emit::DROP_RESOURCE | "drop-readable" | "drop-writable" if !is_running => Ok(()),
        emit::DROP_RESOURCE => with(store, |host, running, _, _| host.drop_resource(running, id)),
        "drop-readable" | "drop-writable" => {
            with(store, |host, running, _, _| host.drop_end(running, id))
        }
        "cancel-read" | "cancel-write" => {
            let running = caller.data().running.as_ref();
            let code = if running.is_none_or(|running| !running.calls.contains_key(&id)) {
                // It was lost with the components.
                flow::CANCELLED as i32
            } else {
                let answer = cancel(&mut caller, id)?.expect("it tells how it ended");
                write_result(caller.as_context_mut(), id, answer)?[1]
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
            return ask(
                &mut caller,
                || name.to_owned(),
                params,
                (results, &[ValType::I32]),
                |store, results| {
                    results[0] = Val::I32(cancel_call(store, call)?);
                    Ok(())
                },
            );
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

/// Cancels a call of an import. Returns whether it was done before that.
fn cancel_call(store: &mut StoreContextMut<'_, Outside>, call: u32) -> wasmtime::Result<i32> {
    if store.data().running.as_ref().is_none_or(|r| !r.calls.contains_key(&call)) {
        return Ok(CANCELLED);
    }
    Ok(match cancel(store, call)? {
        Some(value) => {
            write_result(store.as_context_mut(), call, value)?;
            RETURNED
        }
        None => CANCELLED,
    })
}

fn is_interrupt(error: &wasmtime::Error) -> bool {
    matches!(error.downcast_ref(), Some(wasmtime::Trap::Interrupt))
}

impl Runtime {
    pub fn new(packages: Packages, options: Options) -> wasmtime::Result<Self> {
        let engine = Engine::new(&prelude::config())?;
        let host = Box::new(Host::new(&engine));
        let mut runtime = Self::empty(&engine, packages, options, Arc::default())?;
        let outside = runtime.store.data_mut();
        (outside.host, outside.streams) = (Some(host), Streams::default());
        let (address, word) = runtime::INITIAL;
        runtime.memory.write(&mut runtime.store, address as usize, &word.to_le_bytes())?;
        Ok(runtime)
    }

    /// One without a host and with nothing in its memory.
    fn empty(
        engine: &Engine,
        packages: Packages,
        options: Options,
        signal: Arc<Signal>,
    ) -> wasmtime::Result<Self> {
        let outside = Outside {
            packages: Arc::new(packages),
            streams: Streams::none(),
            host: None,
            stops: HashMap::new(),
            asking: 0,
            is_cut_off: false,
            is_writing: false,
            running: None,
            losses: None,
            has_asked: false,
            tape: None,
            notes: None,
            printed: Vec::new(),
            memory: None,
            support: None,
            signal,
            signals: 0,
            context: 0,
            last_set: 0,
            channels: HashMap::new(),
        };
        let mut store = Store::new(engine, outside);
        store.epoch_deadline_callback(interrupted);
        let ty = TableType::new(RefType::FUNCREF, 0, None)?;
        let table = Table::new(&mut store, ty, Ref::Func(None))?;
        let memory = Memory::new(&mut store, MemoryType::new(1, None)?)?;
        store.data_mut().memory = Some(memory);
        Ok(Self {
            store,
            table,
            memory,
            revision: 0,
            types: TypeTable::default(),
            values: BTreeMap::new(),
            replaced: Vec::new(),
            globals: HashMap::new(),
            resets: Vec::new(),
            tags: BTreeMap::new(),
            holders: HashMap::new(),
            restores: HashSet::new(),
            result: None,
            failures: Vec::new(),
            restarts: Vec::new(),
            imports: HashMap::new(),
            options,
            sites: HashMap::new(),
            loaded: BTreeSet::new(),
            is_starting: false,
            stopped: None,
            steps: Vec::new(),
            cells: Vec::new(),
            pages: Pages::default(),
        })
    }

    /// Copies what the code of the session has. No form may run.
    pub fn image(&mut self) -> Image {
        let end = self.memory_used() as usize;
        let pages = self.pages.copy(&self.memory.data(&self.store)[..end]);
        let cells = self.cells.iter().map(|global| global.get(&mut self.store)).collect();
        let outside = self.store.data();
        Image {
            revision: self.revision,
            steps: self.steps.clone(),
            pages,
            cells,
            table: self.table.size(&self.store),
            values: self.values.clone(),
            channels: outside.channels.clone(),
            context: outside.context,
            last_set: outside.last_set,
            handles: outside.running.as_ref().map(Running::handles).unwrap_or_default(),
        }
    }

    /// What an image that is made now can't have.
    pub fn open(&self) -> Open {
        let running = self.store.data().running.as_ref();
        let handles = running.map_or(0, |running| running.ends.len() + running.resources.len());
        Open { tasks: self.fibers().len(), handles }
    }

    /// How many bytes of memory all images have together.
    pub fn images_size(&self) -> usize {
        self.pages.total()
    }

    /// Makes another runtime that goes on from an image, and pauses this one. The new one has none
    /// of the tasks. They end, but nothing that they do then reaches the outside.
    pub fn restore(&mut self, image: &Image) -> wasmtime::Result<Self> {
        let outside = self.store.data();
        let (packages, signal) = ((*outside.packages).clone(), outside.signal.clone());
        let tape = outside.tape.clone();
        let mut new = Self::empty(self.store.engine(), packages, self.options, signal)?;
        new.store.data_mut().tape = tape;
        new.table.grow(&mut new.store, image.table, Ref::Func(None))?;
        for step in &image.steps {
            new.repeat(step)?;
        }
        assert_eq!(new.cells.len(), image.cells.len(), "the same steps make the same globals");
        for (global, value) in new.cells.iter().zip(&image.cells) {
            global.set(&mut new.store, *value)?;
        }
        let size: usize = image.memory().map(<[u8]>::len).sum();
        let missing = size.saturating_sub(new.memory.data_size(&new.store));
        new.memory.grow(&mut new.store, missing.div_ceil(1 << 16) as u64)?;
        let mut rest = new.memory.data_mut(&mut new.store);
        for bytes in image.memory() {
            let (page, others) = rest.split_at_mut(bytes.len());
            page.copy_from_slice(bytes);
            rest = others;
        }
        new.revision = image.revision;
        new.values = image.values.clone();
        new.pages = self.pages.of(&image.pages);
        let outside = new.store.data_mut();
        outside.channels = image.channels.clone();
        (outside.context, outside.last_set) = (image.context, image.last_set);
        new.listen();
        new.end_tasks()?;
        new.resume(self);
        Ok(new)
    }

    /// Like `restore`, but the components go along, with the streams and resources that the image has.
    /// This one loses them. Returns how many of those that values refer to aren't there any more.
    pub fn go_back(&mut self, image: &Image) -> wasmtime::Result<(Self, usize)> {
        let mut new = self.restore(image)?;
        // Those that only tasks had don't matter, since these have ended.
        let links = new.repair_memory();
        let mut handles = image.handles.clone();
        handles.retain(|id, _| links.contains(id));
        let (old, outside) = (self.store.data_mut(), new.store.data_mut());
        let (host, signal) = (outside.host.as_mut().expect(PAUSED), outside.signal.clone());
        let Some(running) = &mut old.running else {
            if new.takes(&Effect::WentBack) {
                new.clean_up();
            }
            return Ok((new, 0));
        };
        let mut running = running.split(host, &handles);
        old.losses = Some(running.losses());
        if running.stores.contains_key(&0) {
            // The task that asks for requests waits in this one.
            old.has_asked = std::mem::take(&mut old.asking) != 0;
        }
        let calls = running.calls.values().chain(&running.forgotten);
        let stops = calls.filter_map(|call| old.stops.remove_entry(&call.ticket));
        host.stops.lock().unwrap().extend(stops);
        // If this fails, its store is lost, and `clean_up` does the rest.
        let _ = host.go_back(&mut running, &handles, (&signal, signal.count()));
        outside.running = Some(running);
        new.record(|| Effect::WentBack);
        new.clean_up();
        new.restarts.clear();
        let running = new.store.data().running.as_ref().expect("nothing takes it");
        let now = running.handles();
        let gone = handles.keys().filter(|id| !now.contains_key(id)).count();
        Ok((new, gone))
    }

    /// Ends what waited for components that another runtime got.
    fn lose_components(&mut self) {
        let outside = self.store.data_mut();
        let Some(losses) = outside.losses.take() else {
            if self.takes(&Effect::Left) {
                self.clean_up();
            }
            return;
        };
        let host = outside.host.as_ref().expect(PAUSED);
        outside.running.get_or_insert_with(|| host.start()).lost = losses;
        let has_asked = std::mem::take(&mut outside.has_asked);
        self.record(|| Effect::Left);
        let before = self.fibers().len();
        self.clean_up();
        let ended = before.saturating_sub(self.fibers().len() + usize::from(has_asked));
        if ended > 0 {
            match self.restarts.last_mut() {
                Some(restart) => restart.tasks = ended,
                None => self.restarts.push(Restart { tasks: ended, ..Restart::default() }),
            }
        }
    }

    /// Takes the host from a runtime that is paused from now on, and goes on.
    pub fn resume(&mut self, other: &mut Self) {
        let outside = other.store.data_mut();
        let mut host = outside.host.take().expect("only one runtime isn't paused");
        if let Some(running) = &outside.running {
            // No number may mean something else in another runtime.
            host.retire(running);
        }
        outside.asking = host.exchanges.replace_asking(self.store.data().asking);
        let stops = std::mem::take(&mut self.store.data_mut().stops);
        other.store.data_mut().stops = std::mem::replace(&mut host.stops.lock().unwrap(), stops);
        std::mem::swap(&mut self.store.data_mut().streams, &mut other.store.data_mut().streams);
        self.store.data_mut().host = Some(host);
        self.listen();
        self.lose_components();
    }

    /// Does again what a runtime did for its code.
    fn repeat(&mut self, step: &Arc<Step>) -> wasmtime::Result<()> {
        let Step::Patch { revision, module, details, types, reverted } = &**step else {
            let Step::Library(index) = **step else { unreachable!("there are two kinds") };
            return self.load_module(index);
        };
        self.types.add(types);
        self.learn(Patch::module_name(*revision), details.clone());
        let slots = reverted.iter().map(|slot| u64::from(*slot));
        let before: Vec<_> = slots
            .map(|slot| (slot, self.table.get(&mut self.store, slot).expect("the slot is there")))
            .collect();
        self.instantiate(module)?;
        for (slot, function) in before {
            self.table.set(&mut self.store, slot, function)?;
        }
        self.steps.push(step.clone());
        Ok(())
    }

    /// Ends all tasks. They still put right what is in memory, since values can have their numbers, but
    /// nothing else.
    fn end_tasks(&mut self) -> wasmtime::Result<()> {
        self.store.data_mut().is_cut_off = true;
        // At its end, one can start others.
        let mut left = 100_000;
        while let (Some(root), Some(fiber)) = (self.root(), self.fibers().first()) {
            let args = [fiber.address, root].map(|word| Val::I32(word as i32));
            let support = self.store.data().support.unwrap();
            self.store.set_epoch_deadline(1);
            if self.call(support.lost, &args, &mut []).is_err() {
                self.clean_up();
            }
            left -= 1;
            if left == 0 {
                return Err(wasmtime::format_err!("its tasks start others when they end"));
            }
        }
        if let Some(root) = self.root() {
            let proceed = self.store.data().support.unwrap().proceed;
            self.step(proceed, &[root as i32])?;
        }
        self.failures.clear();
        self.store.data_mut().is_cut_off = false;
        Ok(())
    }

    /// What runs the code.
    pub fn engine(&self) -> &Engine {
        self.store.engine()
    }

    /// What reaches the session while it waits.
    pub fn signal(&self) -> Arc<Signal> {
        self.store.data().signal.clone()
    }

    /// What `println` and `read-line` use.
    pub fn streams(&mut self) -> &mut Streams {
        &mut self.store.data_mut().streams
    }

    /// The components and host functions that the session can import. Those that are
    /// running are stopped.
    pub fn host(&mut self) -> &mut Host {
        let outside = self.store.data_mut();
        let host = outside.host.as_mut().expect(PAUSED);
        // Others can be added.
        host.forget_adapters();
        if let Some(running) = &mut outside.running {
            running.lose_all(host);
            self.record(|| Effect::Changed);
            self.clean_up();
        } else if self.takes(&Effect::Changed) {
            self.clean_up();
        }
        self.store.data_mut().host.as_mut().expect(PAUSED)
    }

    pub fn exchanges(&self) -> &Exchanges {
        &self.store.data().host.as_ref().expect(PAUSED).exchanges
    }

    /// What the components may use, and what they were denied. This doesn't stop them.
    pub fn grants(&self) -> &Grants {
        &self.store.data().host.as_ref().expect(PAUSED).grants
    }

    /// The values of all definitions, in their flat form.
    fn roots(&mut self) -> Vec<(Type, Vec<u64>)> {
        let mut roots: Vec<_> = Vec::new();
        for (global, root) in &self.values {
            // One that was never computed has no globals.
            if let Some(parts) = parts(&self.globals, &self.types, *global, &root.ty) {
                let bits = parts.iter().map(|part| bits(&part.get(&mut self.store)));
                roots.push((root.ty.clone(), bits.collect()));
            }
        }
        for (global, ty, old) in &self.replaced {
            // Until its global has the new value, it was found above.
            let parts = parts(&self.globals, &self.types, *global, ty).expect("it had a value");
            let now: Vec<_> = parts.iter().map(|part| bits(&part.get(&mut self.store))).collect();
            if now != *old {
                roots.push((ty.clone(), old.clone()));
            }
        }
        roots
    }

    /// Checks that memory holds exactly what the session's definitions refer to.
    pub fn check_memory(&mut self) -> Result<(), String> {
        let roots = self.roots();
        let heap = Heap { types: &self.types, holders: &self.holders, tags: &self.tags };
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
        let heap = Heap { types: &self.types, holders: &self.holders, tags: &self.tags };
        heap.report(self.memory.data(&self.store), &roots, self.root())
    }

    /// Bytes of memory that are set aside for values, whether in use or not.
    pub fn memory_used(&self) -> u32 {
        number(self.memory.data(&self.store), state::END, 4) as u32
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
        number(self.memory.data(&self.store), at, 4) as u32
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
    pub fn clean_up(&mut self) {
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
            if self.call(support.bury, &args, &mut []).is_err() {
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
            let running = self.store.data().running.as_ref();
            let is_lost = |call| running.is_none_or(|running| running.lost.calls.contains(call));
            let lost = match self.replay() {
                Some(tape) => tape.lock().take_lost(),
                None => waiting.iter().find(|(_, call)| is_lost(call)).map(|(fiber, _)| *fiber),
            };
            if let Some(fiber) = lost {
                self.record(|| Effect::TaskLost(fiber));
                let args = [fiber, root].map(|word| Val::I32(word as i32));
                let support = self.store.data().support.unwrap();
                self.store.set_epoch_deadline(1);
                let _ = self.call(support.lost, &args, &mut []);
                // Stopping one can stop others.
                return self.clean_up();
            }
        }
        if let Some(running) = &mut self.store.data_mut().running {
            running.forget(|id, call| {
                matches!(call.expected, Expected::Items { .. })
                    || waiting.iter().any(|(_, call)| *call == id)
            });
        }
        let links = self.repair_memory();
        self.note_losses(&links);
        // Nothing can use the others any more, and nothing waits for what these do.
        let outside = self.store.data_mut();
        if outside.running.is_some() {
            let waiting: HashSet<_> = waiting.iter().map(|(_, call)| *call).collect();
            let signal = outside.signal.clone();
            let signal = (&*signal, signal.count());
            let kept = with(self.store.as_context_mut(), |host, running, _, _| {
                host.keep_ends(running, &links, &waiting, signal)
            });
            if kept.is_err() {
                // The components are gone.
                self.record(|| Effect::LostMore);
                self.clean_up();
            }
        } else if self.takes(&Effect::LostMore) {
            self.clean_up();
        }
    }

    /// Remembers what values still refer to although it was lost with its components.
    fn note_losses(&mut self, links: &HashSet<u32>) {
        let Some(running) = &mut self.store.data_mut().running else { return };
        let lost = std::mem::take(&mut running.lost);
        let count = |kind| {
            let all = lost.handles.iter();
            all.filter(|(id, found)| **found == kind && links.contains(id)).count()
        };
        let (streams, futures) = (count(Kind::Stream), count(Kind::Future));
        let resources = count(Kind::Resource);
        let restart = Restart { module: lost.module, streams, futures, resources, tasks: 0 };
        if streams + futures + resources > 0 {
            self.restarts.push(restart);
        }
    }

    /// What was lost since the last time because components were started again.
    pub fn take_restarts(&mut self) -> Vec<Restart> {
        std::mem::take(&mut self.restarts)
    }

    /// Frees what code that trapped was working on, and stops replacing imports, unless a
    /// task that waits will do that.
    /// Returns the numbers of the ends of streams and futures that are left.
    fn repair_memory(&mut self) -> HashSet<u32> {
        let guards = heap::guards(self.memory.data(&self.store), &self.fibers());
        if !guards.iter().any(|function| self.restores.contains(function)) {
            for (global, root) in self.values.iter().filter(|(_, root)| root.is_replacement) {
                let parts = parts(&self.globals, &self.types, *global, &root.ty);
                for global in parts.into_iter().flatten() {
                    global.set(&mut self.store, Val::I32(0)).unwrap();
                }
            }
        }
        let roots = self.roots();
        let finished = self.word(state::FINISHED);
        let result = self.result.as_ref().filter(|_| finished != 0).map(|ty| (finished, ty));
        let tasks = self.root();
        let heap = Heap { types: &self.types, holders: &self.holders, tags: &self.tags };
        heap.repair(self.memory.data_mut(&mut self.store), &roots, tasks, result)
    }

    fn locate(&self, error: &wasmtime::Error) -> Trouble {
        Trouble::new(error, |module| Some(&self.sites.get(module?)?.sites[..]))
    }

    /// Cleans up after an error. Returns it if it ended the form, and otherwise remembers it.
    fn recover(&mut self, error: wasmtime::Error) -> Option<wasmtime::Error> {
        let had_form = self.has_form();
        let trouble = self.locate(&error);
        self.clean_up();
        if had_form && !self.has_form() {
            return Some(error);
        }
        if error.is::<Stopped>() {
            // Only a part of the form can do that, such as one of a `par`, which then fails too.
            self.stopped = Some(trouble);
            return None;
        }
        self.failures.push(trouble);
        None
    }

    /// Whether a task that no form waited for has failed since the last time.
    pub fn has_failures(&self) -> bool {
        !self.failures.is_empty() || self.exchanges().has_failures()
    }

    /// Why tasks stopped that no form waited for, since the last time.
    pub fn take_failures(&mut self) -> Vec<Trouble> {
        std::mem::take(&mut self.failures)
    }

    /// Cancels all tasks, except for those that send what a component still relies on.
    pub fn cancel_tasks(&mut self) {
        self.record(|| Effect::Cancels);
        self.takes(&Effect::Cancels);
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
        if self.replay().is_some_and(|tape| !tape.lock().is_over()) {
            return self.run_again();
        }
        while !self.has_failures() || !until_failure {
            self.listen();
            let Some(root) = self.root().filter(|_| !is_enough.load(Ordering::SeqCst)) else {
                return;
            };
            self.record(|| Effect::Proceeds);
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

    /// Lets tasks go on as they did when this was recorded.
    fn run_again(&mut self) {
        while self.takes(&Effect::Proceeds) {
            self.listen();
            let Some(root) = self.root() else {
                self.fail("the journal has tasks that go on, but there are none".to_owned());
                return;
            };
            let support = self.store.data().support.unwrap();
            self.step(support.proceed, &[root as i32]).expect("no form runs");
            let set = self.root().map_or(0, |root| self.word(root + root::SET));
            let signal = self.signal();
            if !self.can_go_on(set) || self.next(set, &signal, 0).is_err() {
                return;
            }
        }
    }

    /// Whether something can still come for the tasks that wait.
    fn can_go_on(&self, set: u32) -> bool {
        if let Some(tape) = self.replay() {
            return matches!(tape.lock().peek(), Some(Effect::Ended(_)));
        }
        let mut calls = self.store.data().running.iter().flat_map(|r| r.calls.values());
        calls.any(|call| call.set == set)
    }

    /// Forgets interrupts so far. Later ones stop what the session does.
    pub fn listen(&mut self) {
        let outside = self.store.data_mut();
        outside.signals = outside.signal.count();
    }

    /// Applies a patch, and returns the value that it asks for with its type. If its code fails,
    /// this undoes what it did.
    pub fn apply(&mut self, patch: &Patch) -> Result<Option<(Type, Tree)>, Failure> {
        assert_eq!(patch.base, self.revision, "a patch is for what the ones before it made");
        self.stopped = None;
        let mut undo = Undo::default();
        let result = self.check_interrupt(false).and_then(|()| self.try_apply(patch, &mut undo));
        self.replaced.clear();
        match result {
            Ok(value) => {
                self.revision = patch.revision;
                Ok(value)
            }
            Err(error) => {
                let trouble = self.stopped.take().unwrap_or_else(|| self.locate(&error));
                let kept = self.undo(patch, undo);
                self.set_word(state::FINISHED, 0);
                self.clean_up();
                Err(Failure { trouble, kept })
            }
        }
    }

    /// Fails if an interrupt came while no code of the session ran, which that can't notice.
    fn check_interrupt(&self, has_code: bool) -> wasmtime::Result<()> {
        let outside = self.store.data();
        let effect = Effect::Unstarted { has_code };
        let is_interrupted = outside.signal.count() > outside.signals;
        if is_interrupted {
            self.record(|| effect.clone());
        }
        match self.takes(&effect) || is_interrupted {
            true => Err(wasmtime::Trap::Interrupt.into()),
            false => Ok(()),
        }
    }

    /// Puts back the functions and values that a patch replaced. Returns the values that stay.
    fn undo(&mut self, patch: &Patch, undo: Undo) -> Vec<DefId> {
        let slots: Vec<_> = undo.functions.iter().map(|(slot, _)| *slot).collect();
        if let Some(step) = self.steps.last_mut().and_then(Arc::get_mut)
            && let Step::Patch { revision, reverted, .. } = step
            && *revision == patch.revision
        {
            *reverted = slots;
        }
        for (slot, function) in undo.functions {
            let function = Ref::Func(Some(function));
            self.table.set(&mut self.store, slot.into(), function).expect("the slot is there");
        }
        if let Some(channels) = undo.channels {
            self.store.data_mut().channels = channels;
        }
        let stays = |value: &&Held| value.stays && undo.done.contains(&value.id);
        let kept: Vec<_> = patch.values.iter().filter(stays).collect();
        for (id, global, value) in undo.globals {
            // Tasks that go on can use the library's values.
            if !kept.iter().any(|value| value.id == id) {
                global.set(&mut self.store, value).expect("it has the same type");
            }
        }
        for global in undo.added {
            if !kept.iter().any(|value| value.global == global) {
                self.values.remove(&global);
            }
        }
        kept.iter().map(|value| value.id).collect()
    }

    fn try_apply(
        &mut self,
        patch: &Patch,
        undo: &mut Undo,
    ) -> wasmtime::Result<Option<(Type, Tree)>> {
        self.types.add(&patch.types);
        if let Some(channels) = &patch.channels {
            let channels = channels.iter().cloned().collect();
            let outside = self.store.data_mut();
            undo.channels = Some(std::mem::replace(&mut outside.channels, channels));
        }
        self.grow(patch.table)?;
        for index in &patch.library {
            self.load_module(*index)?;
        }
        if patch.wasm.is_empty() {
            return Ok(None);
        }
        let details = Arc::new(patch.details.clone());
        self.learn(Patch::module_name(patch.revision), details.clone());
        for filled in patch.functions.iter().filter(|filled| !filled.stays) {
            // What is new can stay. Tasks that go on may call it, and nothing else does.
            if let Some(Ref::Func(Some(old))) = self.table.get(&mut self.store, filled.slot.into())
            {
                undo.functions.push((filled.slot, old));
            }
        }
        for (global, ty) in &patch.replaced {
            if let Some(parts) = parts(&self.globals, &self.types, *global, ty) {
                let old = parts.iter().map(|part| bits(&part.get(&mut self.store))).collect();
                self.replaced.push((*global, ty.clone(), old));
            }
        }
        for Held { global, ty, is_replacement, .. } in &patch.values {
            let root = Root { ty: ty.clone(), is_replacement: *is_replacement };
            if self.values.insert(*global, root).is_none() {
                undo.added.push(*global);
            }
        }
        let module = Module::new(self.store.engine(), &patch.wasm)?;
        let instance = self.instantiate(&module)?;
        let (revision, types) = (patch.revision, patch.types.clone());
        let step = Step::Patch { revision, module, details, types, reverted: Vec::new() };
        self.steps.push(Arc::new(step));
        for Held { id, global, ty, .. } in &patch.values {
            let parts = parts(&self.globals, &self.types, *global, ty).expect("they are imported");
            let before = parts.into_iter().map(|part| (*id, part, part.get(&mut self.store)));
            undo.globals.extend(before);
        }
        // That took a while, and the deadline for the code is new.
        self.check_interrupt(true)?;
        let old: Vec<_> = patch.old.iter().map(|name| self.globals[name]).collect();
        let old: Vec<_> = old.iter().map(|global| global.get(&mut self.store)).collect();
        self.initialize(&instance, &patch.steps, &mut undo.done)?;
        let init = instance.get_func(&mut self.store, INIT);
        // In steps, it only drops what they replaced.
        let drops = !patch.steps.is_empty() || !old.is_empty();
        if let Some(init) = init.filter(|_| !drops) {
            self.call(init, &[], &mut [])?;
        }
        undo.done = patch.values.iter().map(|value| value.id).collect();
        let value = match &patch.run {
            Run::Nothing => None,
            Run::Value(global, ty) => Some((ty.clone(), self.read(*global, ty))),
            Run::Expression(ty) => Some((ty.clone(), self.evaluate(&instance, ty)?)),
        };
        // Nothing can go wrong any more, so the old values can go.
        self.replaced.clear();
        for (global, _) in &patch.replaced {
            if !patch.values.iter().any(|value| value.global == *global) {
                self.values.remove(global);
            }
        }
        if let Some(init) = init.filter(|_| drops)
            && self.call(init, &old, &mut []).is_err()
        {
            // It was interrupted. This frees the rest.
            self.clean_up();
        }
        Ok(value)
    }

    /// Runs a patch's expression.
    fn evaluate(&mut self, instance: &Instance, ty: &Type) -> wasmtime::Result<Tree> {
        let eval = instance.get_func(&mut self.store, EVAL).unwrap();
        let finish = instance.get_func(&mut self.store, FINISH);
        let last = finish.unwrap_or(eval);
        let mut results = vec![Val::I32(0); last.ty(&self.store).results().len()];
        if finish.is_some() {
            self.start(eval, ty)?;
        }
        self.call(last, &[], &mut results)?;
        let value = Tree::read(&self.types, ty, &results, self.memory.data(&self.store));
        if let Some(release) = instance.get_func(&mut self.store, RELEASE) {
            self.call(release, &results, &mut [])?;
        }
        Ok(value)
    }

    /// Reads a value from the globals that hold it.
    pub fn read(&mut self, global: u32, ty: &Type) -> Tree {
        let parts = parts(&self.globals, &self.types, global, ty).expect("it was computed");
        let flat: Vec<_> = parts.iter().map(|part| part.get(&mut self.store)).collect();
        Tree::read(&self.types, ty, &flat, self.memory.data(&self.store))
    }

    /// Takes what is known about a module.
    fn learn(&mut self, name: String, details: Arc<Details>) {
        self.tags.extend(details.tags.iter().map(|(tag, name)| (*tag, name.clone())));
        self.holders.extend(details.holders.iter().map(|(slot, holder)| (*slot, holder.clone())));
        self.restores.extend(&details.restores);
        self.sites.insert(name, details);
    }

    /// Makes room in the table for the functions of all modules.
    fn grow(&mut self, slots: u32) -> wasmtime::Result<()> {
        let missing = u64::from(slots).saturating_sub(self.table.size(&self.store));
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
        let (module, known) = prelude::library(self.store.engine(), index)?;
        self.types.add(&known.types);
        self.learn(index.to_string(), Arc::new(known.details));
        self.instantiate(&module)?;
        self.steps.push(Arc::new(Step::Library(index)));
        self.loaded.insert(index);
        Ok(())
    }

    /// Puts a module's functions into the table.
    fn instantiate(&mut self, module: &Module) -> wasmtime::Result<Instance> {
        let mut imports: Vec<Extern> = Vec::new();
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
                    self.global(name, ty)?.into()
                }
            });
        }
        self.store.set_epoch_deadline(1);
        let instance = Instance::new(&mut self.store, module, &imports)?;
        for export in module.exports() {
            let name = export.name();
            if name.starts_with(RESET) || name.starts_with(LITERAL) {
                let global = instance.get_global(&mut self.store, name).expect("it is exported");
                self.cells.push(global);
                if name.starts_with(RESET) {
                    self.resets.push(global);
                }
            }
        }
        Ok(instance)
    }

    /// Computes those values of a module that are computed in turn, and adds them to `done`.
    fn initialize(
        &mut self,
        instance: &Instance,
        steps: &[(DefId, Type)],
        done: &mut Vec<DefId>,
    ) -> wasmtime::Result<()> {
        for (step, (id, ty)) in steps.iter().enumerate() {
            let first = instance.get_func(&mut self.store, &format!("{INIT_ONE}{step}")).unwrap();
            match instance.get_func(&mut self.store, &format!("{KEEP_ONE}{step}")) {
                Some(keep) => {
                    self.start(first, ty)?;
                    self.call(keep, &[], &mut [])?;
                }
                None => self.call(first, &[], &mut [])?,
            }
            done.push(*id);
        }
        Ok(())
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
            if let Err(error) = self.call(func, &words, &mut code) {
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
            let is_over = self.replay().is_some_and(|tape| tape.lock().is_over());
            self.record(|| Effect::NothingComes);
            let is_known = self.takes(&Effect::NothingComes);
            if !is_known && !is_over && self.replay().is_some() {
                self.fail("a form waits, but the journal doesn't say for what".to_owned());
            }
            self.step(interrupt, &[])?;
            return Err(if is_over { journal::over() } else { Deadlock.into() });
        }
        let next = match self.replay().cloned() {
            Some(tape) => {
                let ended = tape.lock().expect(
                    || "the end of a call".to_owned(),
                    |next| match next {
                        Effect::Ended(ended) => Some(ended.clone()),
                        _ => None,
                    },
                )?;
                ended.map(|call| call.map(|call| (call, None))).map_err(Into::into)
            }
            None => {
                let next = with(self.store.as_context_mut(), |host, running, _, _| {
                    host.next_ended(running, |_, call| call.set == set, (signal, count))
                });
                self.record(|| {
                    Effect::Ended(match &next {
                        Ok(next) => Ok(next.as_ref().map(|(call, _)| *call)),
                        Err(error) => Err(Problem::new(error)),
                    })
                });
                next.map(|next| next.map(|(call, answer)| (call, Some(answer))))
            }
        };
        let (call, answer) = match next {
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
        // An interrupt that came with it must not stop this. It is noticed after it.
        self.store.set_epoch_deadline(1);
        let [event, code] = match answer {
            Some(answer) => self.deliver(call, answer)?,
            None => self.deliver_again()?,
        };
        let deliver = self.store.data().support.unwrap().deliver;
        self.step(deliver, &[event, call as i32, code]).map(Some)
    }

    /// Writes the result of a call that has ended.
    fn deliver(&mut self, call: u32, answer: Answer) -> wasmtime::Result<[i32; 2]> {
        let mut store = self.store.as_context_mut();
        let Some(tape) = store.data().tape().cloned() else {
            return write_result(store, call, answer);
        };
        let (result, written) = note(
            &mut store,
            |store| write_result(store.as_context_mut(), call, answer),
            |told| told.iter().map(|word| *word as u32 as u64).collect(),
        );
        tape.lock().record(Effect::Delivered(written));
        result
    }

    fn deliver_again(&mut self) -> wasmtime::Result<[i32; 2]> {
        let tape = self.replay().expect("this is a replay").clone();
        let written = tape.lock().expect(
            || "the result of a call".to_owned(),
            |next| match next {
                Effect::Delivered(written) => Some(written.clone()),
                _ => None,
            },
        )??;
        write_again(self.store.as_context_mut(), &written)?;
        let word = |index: usize| written.results.get(index).map_or(0, |bits| *bits as i32);
        Ok([word(0), word(1)])
    }

    /// Runs some of the session's code. All of it runs from here, so that a replay can stop where an
    /// interrupt did.
    fn call(&mut self, func: Func, params: &[Val], results: &mut [Val]) -> wasmtime::Result<()> {
        let Some(tape) = self.store.data().tape.clone() else {
            return func.call(&mut self.store, params, results);
        };
        let (number, stopped) = tape.lock().call();
        self.store.data_mut().printed.clear();
        if let Some((why, at, printed)) = stopped {
            self.go_to_moment(&at)?;
            for (is_error, bytes) in printed {
                self.streams().write(&bytes.0, is_error);
            }
            return Err(match why {
                Stop::Interrupt => wasmtime::Trap::Interrupt,
                Stop::StackOverflow => wasmtime::Trap::StackOverflow,
            }
            .into());
        }
        let result = func.call(&mut self.store, params, results);
        let why = match result.as_ref().err().and_then(|error| error.downcast_ref()) {
            Some(wasmtime::Trap::Interrupt) => Stop::Interrupt,
            Some(wasmtime::Trap::StackOverflow) => Stop::StackOverflow,
            _ => return result,
        };
        if tape.lock().is_recording() {
            let at = self.moment();
            let printed = std::mem::take(&mut self.store.data_mut().printed);
            tape.lock().record(Effect::Stopped { call: number, why, at, printed });
        } else {
            tape.lock().fail("it was interrupted".to_owned());
        }
        result
    }

    fn moment(&mut self) -> Moment {
        const PART: usize = 4096;
        let memory = self.memory.data(&self.store);
        let parts = memory.chunks(PART).enumerate();
        let parts = parts.filter(|(_, part)| part.iter().any(|byte| *byte != 0));
        let parts = parts.map(|(i, part)| ((i * PART) as u64, journal::Bytes(part.to_vec())));
        let (size, memory) = (memory.len() as u64, parts.collect());
        let cells = self.cells.iter().map(|global| bits(&global.get(&mut self.store))).collect();
        let outside = self.store.data();
        Moment { size, memory, cells, context: outside.context, last_set: outside.last_set }
    }

    fn go_to_moment(&mut self, at: &Moment) -> wasmtime::Result<()> {
        let missing = (at.size as usize).saturating_sub(self.memory.data_size(&self.store));
        self.memory.grow(&mut self.store, missing.div_ceil(1 << 16) as u64)?;
        let memory = self.memory.data_mut(&mut self.store);
        memory.fill(0);
        for (address, bytes) in &at.memory {
            let room = memory.get_mut(*address as usize..);
            let room = room.and_then(|room| room.get_mut(..bytes.0.len()));
            room.ok_or(wasmtime::Trap::MemoryOutOfBounds)?.copy_from_slice(&bytes.0);
        }
        for (global, bits) in self.cells.iter().zip(&at.cells) {
            let ty = global.ty(&self.store).content().clone();
            global.set(&mut self.store, core_value(&ty, *bits))?;
        }
        let outside = self.store.data_mut();
        (outside.context, outside.last_set) = (at.context, at.last_set);
        Ok(())
    }

    /// Starts to record or to replay.
    pub(crate) fn set_tape(&mut self, tape: journal::Shared) {
        self.store.data_mut().tape = Some(tape);
    }

    /// What is recorded or replayed by this session and its branches.
    pub(crate) fn tape(&self) -> Option<&journal::Shared> {
        self.store.data().tape.as_ref()
    }

    /// The journal, if it replaces what is outside.
    fn replay(&self) -> Option<&journal::Shared> {
        self.store.data().tape().filter(|tape| tape.lock().is_closed())
    }

    /// In a replay, whether this is next, which is then over.
    pub(crate) fn takes(&self, effect: &Effect) -> bool {
        self.replay().is_some_and(|tape| tape.lock().take_if(effect))
    }

    /// Records something, if anything is.
    pub(crate) fn record(&self, effect: impl FnOnce() -> Effect) {
        if let Some(tape) = self.store.data().tape()
            && tape.lock().is_recording()
        {
            tape.lock().record(effect());
        }
    }

    fn fail(&self, problem: String) {
        if let Some(tape) = self.replay() {
            tape.lock().fail(problem);
        }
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
        let returns: Vec<_> = ty.results().collect();
        let func = Func::new(&mut self.store, ty.clone(), move |mut caller, params, results| {
            if is_builtin {
                return builtin(caller, &import.name, params, results);
            }
            // These write, or do nothing.
            if is_standard && import.name != "input_read" {
                return standard(caller.as_context_mut(), &import.name, params, results);
            }
            let name = || match is_standard {
                true => import.name.clone(),
                false if is_channel => format!("stream {}", import.name),
                false => format!("{}.{}", import.module, import.name),
            };
            ask(&mut caller, name, params, (results, &returns), |store, results| {
                let caller = store.as_context_mut();
                if is_standard {
                    standard(caller, &import.name, params, results)
                } else if is_channel {
                    channel(caller, &import.name, params, results)
                } else if import.suspends {
                    results[0] = Val::I32(begin_import(caller, &import, params)?);
                    Ok(())
                } else {
                    call_import(caller, &import, &ty, params, results)
                }
            })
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
        self.cells.push(global);
        Ok(global)
    }
}
