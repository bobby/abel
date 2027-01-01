//! Tasks in components, with every order of events that a small program can meet.
//!
//! The host here stands in for the component model, as in `suspend.rs`, but makes several
//! calls of exports at once, each of which has several calls of imports.

use abel_compiler::emit::{self, Options};
use abel_compiler::wit::Import;
use abel_compiler::{Compiler, NoLoader, runtime};
use abel_session::Error;
use abel_wit::Packages;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::time::Duration;
use tokio::time::sleep;
use wasmtime::component::{Component, Linker as ComponentLinker};
use wasmtime::{
    AsContextMut, Caller, Engine, Instance, InstancePre, Linker, Memory, Module, Result, Store,
    StoreContextMut, TypedFunc, Val,
};

mod random;

use self::random::{Generator, TYPES};

const WIT: &str = include_str!("suspend/wait.wit");
const TASKS: &str = include_str!("suspend/tasks.abel");
const BINDING: &str = include_str!("suspend/binding.abel");
const STREAMS: &str = include_str!("suspend/streams.abel");

const STARTING: i32 = 0;
const STARTED: i32 = 1;
const RETURNED: i32 = 2;
const BLOCKED: i32 = -1;
const EVENT_SUBTASK: i32 = 1;
const EVENT_READ: i32 = 4;
/// The operations of streams and futures.
const COMPLETED: i32 = 0;
const DROPPED: i32 = 1;
const CANCELLED: i32 = 2;
const EVENT_CANCELLED: i32 = 6;
const EXIT: i32 = 0;
const WAIT: i32 = 2;

type Allocate = TypedFunc<(i32, i32, i32, i32), i32>;
type Context<'a> = Caller<'a, Model>;

/// A call of an import that isn't done.
struct Call {
    result: Reply,
    at: i32,
    set: i32,
    is_done: bool,
    /// The end of a stream that it takes once it starts, if it hasn't.
    takes: Option<i32>,
}

/// What another component does with its end of a stream or future.
enum Partner {
    /// The program has both ends.
    None,
    /// It writes the texts that are left.
    Writes(Vec<String>),
    /// It has read these.
    Reads(Vec<String>),
    /// Its end is gone.
    Gone(Vec<String>),
}

/// Both ends have the same number, apart from the lowest bit, which is set for the one that
/// writes.
struct Channel {
    is_future: bool,
    partner: Partner,
    /// Whether the program still has each end, and what that end waits for: where the texts
    /// are and how many.
    has: [bool; 2],
    pending: [Option<(i32, i32)>; 2],
    sets: [i32; 2],
}

#[derive(Clone)]
enum Reply {
    /// A new stream or future with these texts.
    Flow(bool, Vec<String>),
    /// What came from one.
    Drained(i32),
    Unit,
    Text(String),
    /// A list with one text, as a success.
    One(String),
}

/// Both ends have the same number, apart from the lowest bit.
#[derive(Default)]
struct Future {
    is_read: bool,
    /// Whether the write came, for the end that reads.
    is_ready: bool,
    set: i32,
    dropped: [bool; 2],
}

/// One call of an export.
struct Root {
    context: i32,
    set: i32,
    result: Option<String>,
    is_cancelled: bool,
    is_done: bool,
}

#[derive(Default)]
struct Model {
    /// What to choose each time that there is a choice, and how many options there were.
    script: Vec<usize>,
    choices: Vec<usize>,
    calls: BTreeMap<i32, Call>,
    futures: BTreeMap<i32, Future>,
    channels: BTreeMap<i32, Channel>,
    sets: HashSet<i32>,
    roots: Vec<Root>,
    /// The root whose code runs.
    current: usize,
    notes: Vec<String>,
    /// How often one export had to wake another.
    wakes: usize,
    exports: Option<(Memory, Allocate)>,
}

impl Model {
    fn choose(&mut self, options: usize) -> usize {
        if options < 2 {
            return 0;
        }
        let choice = self.script.get(self.choices.len()).copied().unwrap_or(0);
        self.choices.push(options);
        choice % options
    }

    /// No two handles are the same.
    fn handle(&mut self) -> i32 {
        // Subtasks share a table with everything else, and small numbers are reused.
        let used = |id: &i32| {
            self.calls.contains_key(id)
                || self.sets.contains(id)
                || self.futures.contains_key(id)
                || self.channels.contains_key(id)
        };
        (1..).map(|i| i * 2).find(|id| !used(id)).unwrap()
    }

    fn new_channel(&mut self, is_future: bool, partner: Partner) -> i32 {
        let id = self.handle();
        let has = [true, matches!(partner, Partner::None)];
        let (pending, sets) = ([None; 2], [0; 2]);
        self.channels.insert(id, Channel { is_future, partner, has, pending, sets });
        id
    }

    /// Another component takes the end that reads.
    fn take_reader(&mut self, id: i32) {
        let channel = self.channels.get_mut(&id).unwrap();
        assert!(std::mem::replace(&mut channel.has[0], false), "it was given away already");
        assert!(channel.pending[0].is_none() && channel.sets[0] == 0, "it is in use");
        channel.partner = match std::mem::replace(&mut channel.partner, Partner::None) {
            Partner::None => Partner::Reads(Vec::new()),
            Partner::Writes(texts) => Partner::Gone(texts.into_iter().take(3).collect()),
            _ => panic!("nobody can read from it"),
        };
    }

    /// Whether what reads from a channel has all that it wants.
    fn is_drained(&self, id: i32) -> bool {
        let channel = &self.channels[&id];
        match &channel.partner {
            Partner::Reads(texts) => match channel.is_future {
                true => !texts.is_empty(),
                false => !channel.has[1],
            },
            _ => true,
        }
    }

    /// Removes a channel that nobody has.
    fn tidy(&mut self, id: i32) {
        let channel = &self.channels[&id];
        let is_reading = matches!(channel.partner, Partner::Reads(_));
        let is_awaited = (self.calls.values())
            .any(|call| !call.is_done && matches!(call.result, Reply::Drained(of) if of == id));
        if channel.has == [false, false] && !is_reading && !is_awaited {
            self.channels.remove(&id);
        }
    }

    /// The other component drops the end that it reads from.
    fn stop_reading(&mut self, id: i32) -> Vec<String> {
        let channel = self.channels.get_mut(&id).unwrap();
        match std::mem::replace(&mut channel.partner, Partner::Gone(Vec::new())) {
            Partner::Reads(texts) | Partner::Gone(texts) => texts,
            _ => panic!("nobody reads from it"),
        }
    }
}

fn write(caller: &mut StoreContextMut<Model>, at: i32, reply: Reply) -> Result<()> {
    let memory = caller.data().exports.as_ref().unwrap().0;
    let bytes = |words: &[i32]| words.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
    if let Reply::Flow(is_future, texts) = reply {
        let id = caller.data_mut().new_channel(is_future, Partner::Writes(texts));
        return Ok(memory.write(caller, at as usize, &id.to_le_bytes())?);
    }
    let reply = match reply {
        Reply::Drained(id) => {
            let model = caller.data_mut();
            assert!(model.is_drained(id));
            let text = model.stop_reading(id).concat();
            model.tidy(id);
            Reply::Text(text)
        }
        reply => reply,
    };
    let (memory, allocate) = caller.data().exports.clone().unwrap();
    let mut new = |bytes: &[u8]| -> Result<[i32; 2]> {
        let at = allocate.call(&mut *caller, (0, 0, 4, bytes.len() as i32))?;
        memory.write(&mut *caller, at as usize, bytes)?;
        Ok([at, bytes.len() as i32])
    };
    let words = match reply {
        Reply::Flow(..) | Reply::Drained(_) => unreachable!(),
        Reply::Unit => return Ok(()),
        Reply::Text(text) => new(text.as_bytes())?.to_vec(),
        Reply::One(text) => {
            let text = new(text.as_bytes())?;
            vec![0, new(&bytes(&text))?[0], 1]
        }
    };
    memory.write(caller, at as usize, &bytes(&words))?;
    Ok(())
}

fn call(mut caller: Context, result: Reply, at: i32) -> Result<i32> {
    let caller = &mut caller.as_context_mut();
    if caller.data_mut().choose(2) == 1 {
        write(caller, at, result)?;
        return Ok(RETURNED);
    }
    let model = caller.data_mut();
    let id = model.handle();
    model.calls.insert(id, Call { result, at, set: 0, is_done: false, takes: None });
    Ok(id << 4 | STARTED)
}

/// Calls something that reads from a stream or future.
fn drain(mut caller: Context, reader: i32, at: i32) -> Result<i32> {
    let model = caller.data_mut();
    let result = Reply::Drained(reader);
    let id = model.handle();
    if model.choose(2) == 1 {
        let takes = Some(reader);
        model.calls.insert(id, Call { result, at, set: 0, is_done: false, takes });
        return Ok(id << 4 | STARTING);
    }
    model.take_reader(reader);
    if model.is_drained(reader) && model.choose(2) == 1 {
        write(&mut caller.as_context_mut(), at, result)?;
        return Ok(RETURNED);
    }
    model.calls.insert(id, Call { result, at, set: 0, is_done: false, takes: None });
    Ok(id << 4 | STARTED)
}

fn load(caller: &StoreContextMut<Model>, at: i32) -> i32 {
    let memory = caller.data().exports.as_ref().unwrap().0;
    i32::from_le_bytes(memory.data(caller)[at as usize..][..4].try_into().unwrap())
}

/// Copies texts for an end of a stream or future of the program, some if it isn't sure that
/// all are copied. Returns what the operation does, or `None` if there is nothing to do yet.
fn transfer(
    caller: &mut StoreContextMut<Model>,
    handle: i32,
    (at, room): (i32, i32),
) -> Result<Option<i32>> {
    let (id, is_writer) = (handle & !1, handle & 1 == 1);
    let model = caller.data_mut();
    let channel = model.channels.get_mut(&id).unwrap();
    let is_future = channel.is_future;
    let code = |count: usize, status| if is_future { status } else { (count as i32) << 4 | status };
    match &mut channel.partner {
        Partner::None => Ok(None),
        Partner::Gone(_) => Ok(Some(code(0, DROPPED))),
        Partner::Writes(texts) => {
            assert!(!is_writer);
            if texts.is_empty() {
                assert!(!is_future, "its value was read");
                return Ok(Some(code(0, DROPPED)));
            }
            let mut texts = std::mem::take(texts);
            let most = texts.len().min(room as usize);
            assert!(most > 0, "it has no room");
            let count = most - model.choose(most);
            let rest = texts.split_off(count);
            // The other end can go with the last items.
            let is_last = !is_future && rest.is_empty() && model.choose(2) == 1;
            model.channels.get_mut(&id).unwrap().partner = Partner::Writes(rest);
            for (i, text) in (0..).zip(texts) {
                write(caller, at + 8 * i, Reply::Text(text))?;
            }
            Ok(Some(code(count, if is_last { DROPPED } else { COMPLETED })))
        }
        Partner::Reads(texts) => {
            assert!(is_writer);
            let most = (room as usize).min(3 - texts.len());
            assert!(most > 0, "it has nothing to write");
            let count = most - model.choose(most);
            let memory = caller.data().exports.as_ref().unwrap().0;
            for i in 0..count as i32 {
                let (from, length) = (load(caller, at + 8 * i), load(caller, at + 8 * i + 4));
                let bytes = memory.data(&*caller)[from as usize..][..length as usize].to_vec();
                let channel = caller.data_mut().channels.get_mut(&id).unwrap();
                let Partner::Reads(texts) = &mut channel.partner else { unreachable!() };
                texts.push(String::from_utf8(bytes)?);
            }
            let channel = caller.data_mut().channels.get_mut(&id).unwrap();
            let Partner::Reads(texts) = &mut channel.partner else { unreachable!() };
            let is_full = texts.len() == 3;
            if is_full {
                channel.partner = Partner::Gone(std::mem::take(texts));
            }
            Ok(Some(code(count, if is_full { DROPPED } else { COMPLETED })))
        }
    }
}

fn begin(mut caller: Context, handle: i32, at: i32, room: i32) -> Result<i32> {
    let caller = &mut caller.as_context_mut();
    let model = caller.data_mut();
    let (id, end) = (handle & !1, handle as usize & 1);
    let channel = &model.channels[&id];
    assert!(channel.has[end] && channel.pending[end].is_none() && channel.sets[end] == 0);
    if model.choose(2) == 0
        && let Some(code) = transfer(caller, handle, (at, room))?
    {
        return Ok(code);
    }
    caller.data_mut().channels.get_mut(&id).unwrap().pending[end] = Some((at, room));
    Ok(BLOCKED)
}

fn cancel(mut caller: Context, handle: i32) -> Result<i32> {
    let caller = &mut caller.as_context_mut();
    let model = caller.data_mut();
    let channel = model.channels.get_mut(&(handle & !1)).unwrap();
    let end = handle as usize & 1;
    assert_eq!(channel.sets[end], 0);
    let place = channel.pending[end].take().expect("nothing to cancel");
    // It can be done although that isn't known yet.
    if model.choose(2) == 1
        && let Some(code) = transfer(caller, handle, place)?
    {
        return Ok(code);
    }
    Ok(CANCELLED)
}

fn drop_end(mut caller: Context, handle: i32) {
    let model = caller.data_mut();
    let (id, end) = (handle & !1, handle as usize & 1);
    let channel = model.channels.get_mut(&id).unwrap();
    assert!(std::mem::replace(&mut channel.has[end], false), "it doesn't have this end");
    assert!(channel.pending[end].is_none() && channel.sets[end] == 0, "it is in use");
    match (&mut channel.partner, end) {
        (Partner::None, 0) => channel.partner = Partner::Gone(Vec::new()),
        (Partner::None, _) => assert!(!channel.is_future, "a future needs a value"),
        (Partner::Writes(_), 0) => channel.partner = Partner::Gone(Vec::new()),
        (Partner::Reads(texts), 1) => {
            assert!(!channel.is_future || !texts.is_empty(), "a future needs a value");
        }
        (Partner::Gone(_), _) => {}
        _ => panic!("the other component has this end"),
    }
    model.tidy(id);
}

fn text(caller: &mut Context, at: i32, length: i32) -> String {
    let memory = caller.data().exports.as_ref().unwrap().0;
    String::from_utf8(memory.data(&*caller)[at as usize..][..length as usize].to_vec()).unwrap()
}

fn linker(engine: &Engine) -> Result<Linker<Model>> {
    let mut linker = Linker::new(engine);
    let source = "demo:wait/source";
    linker.func_wrap(source, "[async-lower]fetch", |mut c: Context, a: i32, n: i32, at: i32| {
        let key = text(&mut c, a, n);
        call(c, Reply::Text(key.to_uppercase()), at)
    })?;
    linker.func_wrap(source, "[async-lower]pick", |mut c: Context, args: i32, at: i32| {
        let memory = c.data().exports.as_ref().unwrap().0;
        let word = |i: usize| {
            let bytes = &memory.data(&c)[args as usize + 4 * i..][..4];
            i32::from_le_bytes(bytes.try_into().unwrap())
        };
        let (a, n) = (word(0), word(1));
        let key = text(&mut c, a, n);
        call(c, Reply::One(key), at)
    })?;
    linker.func_wrap(source, "[async-lower]pause", |c: Context, _: i32| call(c, Reply::Unit, 0))?;
    linker.func_wrap("demo:wait/log", "note", |mut c: Context, a: i32, n: i32| {
        let note = text(&mut c, a, n);
        c.data_mut().notes.push(note);
    })?;
    let flows = "demo:wait/flows";
    let feed = |is_future| {
        move |mut c: Context, a: i32, n: i32, at: i32| {
            let text = text(&mut c, a, n);
            let texts = match is_future {
                true => vec![text],
                false => text.chars().map(String::from).collect(),
            };
            call(c, Reply::Flow(is_future, texts), at)
        }
    };
    linker.func_wrap(flows, "[async-lower]feed", feed(false))?;
    linker.func_wrap(flows, "[async-lower]later", feed(true))?;
    linker.func_wrap(flows, "[async-lower]drain", drain)?;
    linker.func_wrap(flows, "[async-lower]reply", drain)?;
    for of in ["feed", "drain"] {
        for name in ["read", "write"] {
            linker.func_wrap(flows, &format!("[async-lower][stream-{name}-0]{of}"), begin)?;
        }
    }
    for of in ["later", "reply"] {
        for name in ["read", "write"] {
            let name = format!("[async-lower][future-{name}-0]{of}");
            linker.func_wrap(flows, &name, |c: Context, id: i32, at: i32| begin(c, id, at, 1))?;
        }
    }
    for (kind, of) in
        [("stream", "feed"), ("stream", "drain"), ("future", "later"), ("future", "reply")]
    {
        let is_future = kind == "future";
        linker.func_wrap(flows, &format!("[{kind}-new-0]{of}"), move |mut c: Context| {
            let id = c.data_mut().new_channel(is_future, Partner::None);
            i64::from(id) | i64::from(id | 1) << 32
        })?;
        for end in ["read", "write"] {
            linker.func_wrap(flows, &format!("[{kind}-cancel-{end}-0]{of}"), cancel)?;
        }
        for end in ["readable", "writable"] {
            linker.func_wrap(flows, &format!("[{kind}-drop-{end}-0]{of}"), drop_end)?;
        }
    }
    let root = "$root";
    linker.func_wrap(root, "[context-get-0]", |c: Context| {
        let model = c.data();
        model.roots[model.current].context
    })?;
    linker.func_wrap(root, "[context-set-0]", |mut c: Context, to: i32| {
        let model = c.data_mut();
        model.roots[model.current].context = to;
    })?;
    linker.func_wrap(root, "[waitable-set-new]", |mut c: Context| {
        let id = c.data_mut().handle();
        c.data_mut().sets.insert(id);
        id
    })?;
    linker.func_wrap(root, "[waitable-set-drop]", |mut c: Context, set: i32| {
        let model = c.data_mut();
        assert!(model.calls.values().all(|call| call.set != set), "the set isn't empty");
        assert!(model.futures.values().all(|future| future.set != set), "the set isn't empty");
        let mut channels = model.channels.values();
        assert!(channels.all(|channel| !channel.sets.contains(&set)), "the set isn't empty");
        assert!(model.sets.remove(&set));
    })?;
    linker.func_wrap(root, "[waitable-join]", |mut c: Context, id: i32, set: i32| {
        let model = c.data_mut();
        assert!(set == 0 || model.sets.contains(&set));
        match model.calls.get_mut(&id) {
            Some(call) => call.set = set,
            None if model.channels.contains_key(&(id & !1)) => {
                model.channels.get_mut(&(id & !1)).unwrap().sets[id as usize & 1] = set;
            }
            None => model.futures.get_mut(&(id & !1)).unwrap().set = set,
        }
    })?;
    linker.func_wrap(root, "[subtask-drop]", |mut c: Context, id: i32| {
        assert!(c.data_mut().calls.remove(&id).unwrap().is_done, "the call isn't done");
    })?;
    linker.func_wrap(root, "[subtask-cancel]", |mut c: Context, id: i32| -> Result<i32> {
        let caller = &mut c.as_context_mut();
        // It can be done although that isn't known yet.
        let model = caller.data_mut();
        let call = &model.calls[&id];
        assert!(!call.is_done);
        let (at, result, is_waiting) = (call.at, call.result.clone(), call.takes.is_some());
        let drained = match result {
            Reply::Drained(of) => Some(of),
            _ => None,
        };
        let can_win = !is_waiting && drained.is_none_or(|of| model.is_drained(of));
        let wins = can_win && model.choose(2) == 1;
        model.calls.get_mut(&id).unwrap().is_done = true;
        if wins {
            write(caller, at, result)?;
            return Ok(RETURNED);
        }
        if is_waiting {
            return Ok(3);
        }
        if let Some(of) = drained {
            model.stop_reading(of);
            model.tidy(of);
        }
        Ok(4)
    })?;
    linker.func_wrap(root, "[future-new-unit]", |mut c: Context| {
        let id = c.data_mut().handle();
        c.data_mut().futures.insert(id, Future::default());
        i64::from(id) | i64::from(id | 1) << 32
    })?;
    linker.func_wrap(
        root,
        "[async-lower][future-read-unit]",
        |mut c: Context, id: i32, _: i32| {
            let future = c.data_mut().futures.get_mut(&id).unwrap();
            assert!(!std::mem::replace(&mut future.is_read, true));
            BLOCKED
        },
    )?;
    linker.func_wrap(
        root,
        "[async-lower][future-write-unit]",
        |mut c: Context, id: i32, _: i32| {
            c.data_mut().wakes += 1;
            let future = c.data_mut().futures.get_mut(&(id & !1)).unwrap();
            assert!(id & 1 == 1 && future.is_read);
            future.is_ready = true;
            0
        },
    )?;
    for (end, name) in
        ["[future-drop-readable-unit]", "[future-drop-writable-unit]"].into_iter().enumerate()
    {
        linker.func_wrap(root, name, move |mut c: Context, id: i32| {
            let model = c.data_mut();
            assert_eq!(id as usize & 1, end);
            let future = model.futures.get_mut(&(id & !1)).unwrap();
            assert!(future.is_ready && !std::mem::replace(&mut future.dropped[end], true));
            if future.dropped == [true, true] {
                model.futures.remove(&(id & !1));
            }
        })?;
    }
    linker.func_wrap("[export]$root", "[task-cancel]", |mut c: Context| {
        let model = c.data_mut();
        let root = &mut model.roots[model.current];
        assert!(root.is_cancelled && root.result.is_none());
        root.result = Some("(cancelled)".into());
    })?;
    linker.func_wrap("[export]$root", "[task-return]run", |mut c: Context, a: i32, n: i32| {
        let result = text(&mut c, a, n);
        let model = c.data_mut();
        let root = &mut model.roots[model.current];
        assert!(root.result.replace(result).is_none(), "it returned already");
    })?;
    Ok(linker)
}

struct Compiled {
    pre: InstancePre<Model>,
    engine: Engine,
    heap_start: u32,
}

fn compile(text: &str) -> Compiled {
    compile_for("tasks", text)
}

fn compile_for(world: &str, text: &str) -> Compiled {
    let packages = Packages::parse(WIT, Some(world)).unwrap();
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(packages));
    if let Err(errors) = compiler.load_file("app.abel", text) {
        panic!("{}", Error::Compile(errors).render(&compiler.sources, false));
    }
    let state = compiler.state();
    let exports = state.defs().filter_map(|(id, def)| Some((def.export_name.clone()?, id)));
    let import =
        |name: &str| Import { module: "demo:wait/flows".into(), name: name.into(), suspends: true };
    let imports = ["feed", "drain", "later", "reply"].map(import);
    let options = Options { checked: true, fault: None, names: false, naive: false };
    let output = emit::component(state, &exports.collect::<Vec<_>>(), &imports, options);
    let engine = Engine::default();
    let module = Module::new(&engine, output.wasm).unwrap();
    let pre = linker(&engine).unwrap().instantiate_pre(&module).unwrap();
    Compiled { pre, engine, heap_start: output.heap_start }
}

struct Outcome {
    results: Vec<String>,
    notes: Vec<String>,
    wakes: usize,
    choices: Vec<usize>,
}

/// Calls the export with each of the numbers, at once, and follows a script.
fn run(app: &Compiled, numbers: &[i64], script: &[usize]) -> Result<Outcome> {
    let model = Model { script: script.to_vec(), ..Model::default() };
    let mut store = Store::new(&app.engine, model);
    let instance: Instance = app.pre.instantiate(&mut store)?;
    let memory = instance.get_memory(&mut store, "memory").unwrap();
    let allocate = instance.get_typed_func(&mut store, "cabi_realloc")?;
    store.data_mut().exports = Some((memory, allocate));
    if let Some(initialize) = instance.get_func(&mut store, "_initialize") {
        initialize.call(&mut store, &[], &mut [])?;
    }
    let begin = instance.get_func(&mut store, "[async-lift]run").unwrap();
    let callback =
        instance.get_typed_func::<(i32, i32, i32), i32>(&mut store, "[callback][async-lift]run")?;
    let in_use = |store: &Store<Model>| {
        let blocks = runtime::blocks(memory.data(store), app.heap_start).unwrap();
        blocks.into_iter().filter(|b| !b.is_free() && !b.is_permanent()).count()
    };
    let before = in_use(&store);
    let handle = |store: &mut Store<Model>, root: usize, code: i32| match code & 15 {
        EXIT => {
            let root = &mut store.data_mut().roots[root];
            assert!(root.result.is_some(), "it exits without a result");
            root.is_done = true;
        }
        WAIT => store.data_mut().roots[root].set = code >> 4,
        _ => panic!("unexpected code {code}"),
    };
    for (root, number) in numbers.iter().enumerate() {
        let new = Root { context: 0, set: 0, result: None, is_cancelled: false, is_done: false };
        store.data_mut().roots.push(new);
        store.data_mut().current = root;
        let mut code = [Val::I32(0)];
        begin.call(&mut store, &[Val::I64(*number)], &mut code)?;
        handle(&mut store, root, code[0].unwrap_i32());
    }
    loop {
        // What can happen now: an event for a root, or a caller that cancels it.
        let model = store.data_mut();
        let roots: HashMap<i32, usize> = (model.roots.iter().enumerate())
            .filter(|(_, root)| !root.is_done)
            .map(|(i, root)| (root.set, i))
            .collect();
        let calls = model.calls.iter().filter(|(_, call)| match call.result {
            _ if call.is_done => false,
            Reply::Drained(of) => call.takes.is_some() || model.is_drained(of),
            _ => true,
        });
        let mut events: Vec<_> =
            calls.map(|(id, call)| (roots.get(&call.set), EVENT_SUBTASK, *id)).collect();
        let futures = model.futures.iter().filter(|(_, future)| future.is_ready);
        events.extend(futures.map(|(id, future)| (roots.get(&future.set), EVENT_READ, *id)));
        for (id, channel) in &model.channels {
            for end in [0, 1] {
                let is_idle = matches!(channel.partner, Partner::None);
                if channel.pending[end].is_some() && !is_idle {
                    let event = 2 + 2 * i32::from(channel.is_future) + end as i32;
                    events.push((roots.get(&channel.sets[end]), event, id | end as i32));
                }
            }
        }
        let mut events: Vec<_> = (events.into_iter())
            .map(|(root, event, id)| (*root.expect("somebody waits for it"), event, id))
            .collect();
        for (i, root) in model.roots.iter().enumerate() {
            if root.result.is_none() && !root.is_cancelled {
                events.push((i, EVENT_CANCELLED, 0));
            }
        }
        if events.is_empty() {
            break;
        }
        let choice = model.choose(events.len());
        let (root, event, id) = events[choice];
        model.current = root;
        let state = match event {
            EVENT_SUBTASK if model.calls[&id].takes.is_some() => {
                let reader = model.calls.get_mut(&id).unwrap().takes.take().unwrap();
                model.take_reader(reader);
                STARTED
            }
            EVENT_SUBTASK => {
                let call = model.calls.get_mut(&id).unwrap();
                call.is_done = true;
                let (at, result) = (call.at, call.result.clone());
                write(&mut store.as_context_mut(), at, result)?;
                RETURNED
            }
            EVENT_CANCELLED => {
                model.roots[root].is_cancelled = true;
                0
            }
            _ if model.channels.contains_key(&(id & !1)) => {
                let channel = model.channels.get_mut(&(id & !1)).unwrap();
                let place = channel.pending[id as usize & 1].take().unwrap();
                transfer(&mut store.as_context_mut(), id, place)?.unwrap()
            }
            _ => 0,
        };
        let code = callback.call(&mut store, (event, id, state))?;
        handle(&mut store, root, code);
    }
    // What the program keeps in its values stays.
    let left = in_use(&store) - before;
    let model = store.into_data();
    assert!(model.roots.iter().all(|root| root.is_done), "it waits forever");
    assert!(model.calls.is_empty() && model.sets.is_empty() && model.futures.is_empty());
    // The end that writes to a future stays if whoever had to do that was cancelled.
    let is_left = |c: &Channel| !c.is_future || c.has[0] || !matches!(c.partner, Partner::Gone(_));
    assert!(!model.channels.values().any(is_left), "streams are left");
    if !numbers.iter().any(|n| [7, 11, 12].contains(n)) {
        assert_eq!(left, 0, "blocks are left");
    }
    let results = model.roots.into_iter().map(|root| root.result.unwrap()).collect();
    Ok(Outcome { results, notes: model.notes, wakes: model.wakes, choices: model.choices })
}

/// Follows every script, or as many as there is time for.
fn explore(app: &Compiled, numbers: &[i64], mut check: impl FnMut(&Outcome)) -> usize {
    const MOST: usize = 4000;
    let mut waiting = vec![Vec::new()];
    let mut count = 0;
    let mut random = 7_u64;
    while let Some(script) = waiting.pop() {
        let context = format!("{numbers:?} {script:?}");
        let ran = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let outcome = run(app, numbers, &script).unwrap_or_else(|e| panic!("{e:?}"));
            check(&outcome);
            outcome
        }));
        let Ok(outcome) = ran else { panic!("in {context}") };
        count += 1;
        if count == MOST {
            break;
        }
        for at in script.len()..outcome.choices.len() {
            for choice in 1..outcome.choices[at] {
                let mut script = script.clone();
                script.resize(at, 0);
                script.push(choice);
                waiting.push(script);
            }
        }
        // If there are too many, the ones that are left out should be of all kinds.
        if waiting.len() > 1 {
            random = random.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let last = waiting.len() - 1;
            waiting.swap((random >> 33) as usize % (last + 1), last);
        }
    }
    count
}

#[test]
fn tasks_end_in_any_order() {
    let app = compile(TASKS);
    let expected = [
        (0, "abBabAabB"),
        (1, "left1!"),
        (2, "k1k1a-A"),
        (3, "err bad!"),
        (4, "err bad!"),
        (5, "aba?b?"),
        (6, "as expected"),
        (9, "TLLTLRTRLTRR"),
        (10, "m1M1m2M2m3M3"),
        (11, "bconfCONFaconfCONFconfCONF"),
        (12, "bconfCONFconfCONF"),
        (13, "5"),
        (14, "ended"),
        (15, "nothinga!"),
        (16, "k1-K1k1bc"),
        (17, "err bad!"),
        (18, "err bad!"),
        (19, "[\"p1P1\" \"p2P2\" \"p3P3\"]"),
        (20, "U1U1?U"),
        (22, "O1O1"),
    ];
    std::thread::scope(|scope| {
        for (number, expected) in expected {
            let app = &app;
            scope.spawn(move || {
                let mut cancelled = 0;
                let count = explore(app, &[number], |outcome| {
                    let result = &outcome.results[0];
                    let notes = &outcome.notes;
                    if result == "(cancelled)" {
                        cancelled += 1;
                        return;
                    }
                    assert_eq!(result, expected);
                    match number {
                        // Nothing stops the tasks that are left.
                        1 => {
                            assert_eq!(notes.len(), 2, "{notes:?}");
                        }
                        11 => assert_eq!(notes, &["computing", "computed"]),
                        12 => {
                            assert_eq!(notes.last().unwrap(), "computed");
                            assert!(notes.len() <= 3, "{notes:?}");
                        }
                        16 => assert_eq!(notes, &["k1-K1", "all"]),
                        // The first can be done before the second fails.
                        17 => assert!(notes.is_empty() || notes == &["x"], "{notes:?}"),
                        18 => assert!(notes.is_empty(), "{notes:?}"),
                        13..=15 => assert_eq!(notes, &["seen"]),
                        // Those in a scope don't go on after it.
                        2 => {
                            assert_eq!(notes.last().unwrap(), "left");
                            assert!(notes.contains(&"a-A".into()));
                        }
                        _ => {}
                    }
                });
                println!("{number}: {count} orders, {cancelled} cancelled");
                // These return before they wait.
                assert!(cancelled > 0 || [1, 14].contains(&number));
            });
        }
    });
}

/// Whatever `defer` promises is done exactly once, wherever a task is cancelled.
#[test]
fn deferred_cleanup_always_runs() {
    let app = compile(TASKS);
    let (mut cancelled, mut begun) = (0, [0; 4]);
    let mut check = |outcome: &Outcome| {
        let count = |start| outcome.notes.iter().filter(|note| note.starts_with(start)).count();
        assert_eq!(count("begin"), count("end"), "{:?}", outcome.notes);
        assert!(outcome.notes.last().unwrap().starts_with("end 0"), "{:?}", outcome.notes);
        cancelled += outcome.results.iter().filter(|result| *result == "(cancelled)").count();
        begun[count("begin").min(4) - 1] += 1;
    };
    explore(&app, &[20], &mut check);
    explore(&app, &[21], &mut check);
    explore(&app, &[22], &mut check);
    explore(&app, &[20, 21], &mut check);
    explore(&app, &[22, 20], &mut check);
    println!("{cancelled} cancelled, {begun:?} began");
    assert!(cancelled > 100 && begun.iter().filter(|count| **count > 0).count() > 2);
}

/// Each task sees what is bound for it, also while it is cancelled.
#[test]
fn bindings_in_any_order() {
    let app = compile(BINDING);
    let check = |expected: &'static [&str]| {
        move |outcome: &Outcome| {
            assert!(outcome.notes.iter().all(|note| note == "right"), "{:?}", outcome.notes);
            for (result, expected) in outcome.results.iter().zip(expected) {
                assert!(result == expected || result == "(cancelled)", "{result}");
            }
        }
    };
    const AROUND: &str = "b11Kb11,b12Kb12,b11Kb11,nobody1Knobody1,";
    const TOGETHER: &str = "t10Kt10,t11Kt11,c11Kc11,t11";
    explore(&app, &[0], check(&[AROUND]));
    explore(&app, &[1], check(&[TOGETHER]));
    explore(&app, &[2], check(&["U1U1"]));
    explore(&app, &[3], check(&["one nobody2"]));
    const LIMITED: &str = r#"["P0-" "P1-" "P2-" "P3-" "P4-"]"#;
    explore(&app, &[4], check(&[LIMITED]));
    explore(&app, &[4, 4], check(&[LIMITED, LIMITED]));
    explore(&app, &[0, 1], check(&[AROUND, TOGETHER]));
    explore(&app, &[3, 2], check(&["one nobody2", "U1U1"]));
}

#[test]
fn streams_in_any_order() {
    let app = compile_for("flowing", STREAMS);
    let expected = [
        "x3x2x1",
        "x3x2x1",
        "abcd",
        "a1b true",
        "a1bc true",
        "abc",
        "abc",
        "abc",
        "whole",
        "l1l1",
        "l1",
        "r1",
        "r1",
        "s1",
        "ignored",
    ];
    let failures = std::thread::scope(|scope| {
        let runs: Vec<_> = (0..)
            .zip(expected)
            .map(|(number, expected)| {
                let app = &app;
                scope.spawn(move || {
                    let mut cancelled = 0;
                    let count = explore(app, &[number], |outcome| match &outcome.results[0][..] {
                        "(cancelled)" => cancelled += 1,
                        result => assert_eq!(result, expected),
                    });
                    println!("{number}: {count} orders, {cancelled} cancelled");
                })
            })
            .collect();
        runs.into_iter().filter_map(|run| run.join().err()).count()
    });
    assert_eq!(failures, 0);
}

#[test]
fn exports_can_wait_for_each_others_tasks() {
    let app = compile(TASKS);
    let (mut wakes, mut got) = (0, 0);
    explore(&app, &[7, 8, 8], |outcome| {
        wakes += outcome.wakes;
        for result in &outcome.results[1..] {
            assert!(["got sh1-SH1", "(cancelled)"].contains(&&result[..]), "{result}");
            got += usize::from(result.starts_with("got"));
        }
    });
    explore(&app, &[8, 7, 2], |_| ());
    // Whoever needs a lazy value can be cancelled, and another export computes it then.
    let mut again = 0;
    explore(&app, &[11, 12, 11], |outcome| {
        let count = |text| outcome.notes.iter().filter(|note| *note == text).count();
        assert!(count("computed") <= 1);
        again += usize::from(count("computing") > 1 && count("computed") == 1);
    });
    assert!(again > 50, "{again}");
    assert!(wakes > 100 && got > 100, "{wakes} {got}");
}

/// Random programs give the same result in any order, and leave nothing behind.
fn random_programs(seeds: std::ops::Range<u64>) {
    let (mut waited, mut cancelled) = (0, 0);
    for seed in seeds {
        let body = Generator::program(seed, true, true);
        let app = compile(&format!(
            "(ns app (:require [\"demo:wait/source\" :as source]))\n{TYPES}
             (defn fetch [^string k] (str \"<\" (source/fetch k) \">\"))
             (defn f [^string text ^Item item ^List list] {body})
             (defn ^:export run [n]
               (match (f \"ab\" (->Item (fetch \"i\") 3 (none)) shared-list)
                 (some s) (str \"some \" s)
                 (none) \"none\"))"
        ));
        // Everything at once.
        let expected = run(&app, &[1], &[1; 10_000]).unwrap_or_else(|e| panic!("{seed} {e:?}"));
        let mut random = seed + 1;
        for turn in 0..12 {
            let script: Vec<_> = (0..10_000)
                .map(|_| {
                    random =
                        random.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                    // In some turns, a cancellation comes later.
                    (random >> 33) as usize % [2, 7, 1000][turn % 3]
                })
                .collect();
            let context = format!("seed {seed} {turn}\n{body}");
            let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                run(&app, &[1, 1], &script).unwrap_or_else(|e| panic!("{e:?}"))
            }))
            .unwrap_or_else(|_| panic!("{context}"));
            waited += outcome.choices.len();
            for result in outcome.results {
                match &result[..] {
                    "(cancelled)" => cancelled += 1,
                    result => assert_eq!(result, expected.results[0], "{context}"),
                }
            }
        }
    }
    println!("{waited} choices, {cancelled} cancelled");
    assert!(waited > 1000 && cancelled > 50);
}

// In parts, so that they run in parallel.
#[test]
fn random_programs_1() {
    random_programs(0..150);
}

#[test]
fn random_programs_2() {
    random_programs(1000..1150);
}

/// The same programs in a component that Wasmtime runs, with calls that overlap.
#[test]
fn real_components() -> Result<()> {
    let packages = Packages::parse(WIT, Some("tasks")).unwrap();
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(packages.clone()));
    let built = compiler.load_file("app.abel", TASKS).and_then(|_| packages.build(&compiler));
    let bytes = built.unwrap_or_else(|e| panic!("{}", e[0].message)).bytes;
    let engine = Engine::default();
    let component = Component::new(&engine, bytes)?;
    let mut linker = ComponentLinker::<Vec<String>>::new(&engine);
    let mut source = linker.instance("demo:wait/source")?;
    source.func_wrap_concurrent("fetch", |_, (key,): (String,)| {
        Box::pin(async move {
            sleep(Duration::from_millis(5 + key.len() as u64)).await;
            Ok((key.to_uppercase(),))
        })
    })?;
    source.func_wrap_concurrent("pick", |_, (_, all, _): (String, Vec<String>, i64)| {
        Box::pin(async move {
            sleep(Duration::from_millis(3)).await;
            Ok((Ok::<_, String>(all),))
        })
    })?;
    source.func_wrap_concurrent("pause", |_, (_,): (u32,)| {
        Box::pin(async move {
            sleep(Duration::from_millis(1)).await;
            Ok(())
        })
    })?;
    linker.instance("demo:wait/log")?.func_wrap("note", |mut store, (note,): (String,)| {
        store.data_mut().push(note);
        Ok(())
    })?;
    let runtime =
        tokio::runtime::Builder::new_current_thread().enable_time().start_paused(true).build()?;
    runtime.block_on(async {
        let mut store = Store::new(&engine, Vec::new());
        let instance = linker.instantiate_async(&mut store, &component).await?;
        let run = instance.get_typed_func::<(i64,), (String,)>(&mut store, "run")?;
        for turn in 0..3 {
            let numbers = [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12];
            let found = store
                .run_concurrent(async |a| {
                    let calls = numbers.map(|n| run.call_concurrent(a, (n,)));
                    let found = futures::future::try_join_all(calls).await;
                    // Time for the tasks that go on.
                    sleep(Duration::from_millis(100)).await;
                    found
                })
                .await??;
            let found: Vec<_> = found.iter().map(|(text,)| &text[..]).collect();
            let expected = [
                "abBabAabB",
                "left1!",
                "k1k1a-A",
                "err bad!",
                "err bad!",
                "aba?b?",
                "as expected",
                "shared",
                "got sh1-SH1",
                "got sh1-SH1",
                "TLLTLRTRLTRR",
                "m1M1m2M2m3M3",
                "bconfCONFaconfCONFconfCONF",
                "bconfCONFconfCONF",
            ];
            assert_eq!(found, expected);
            let notes = std::mem::take(store.data_mut());
            for note in ["left1-LEFT1", "left1x-LEFT1X", "a-A", "left", "sh1-SH1"] {
                assert_eq!(notes.iter().filter(|n| *n == note).count(), 1, "{note} {notes:?}");
            }
            assert!(!notes.contains(&"c-C".into()), "{notes:?}");
            assert_eq!(notes.contains(&"computed".into()), turn == 0);
        }
        store.assert_concurrent_state_empty();
        Ok(())
    })
}
