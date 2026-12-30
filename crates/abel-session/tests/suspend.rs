//! Async exports that wait while they hold values.
//!
//! The first tests stand in for the component model, so that they can choose every
//! order of events and read the memory at any time. The others run real components.

mod random;

use self::random::{Generator, TYPES};
use abel_compiler::emit::{self, Fault, Options};
use abel_compiler::runtime::{self, Block};
use abel_compiler::{Compiler, NoLoader};
use abel_session::{Error, Program, Session};
use abel_syntax::read_all;
use abel_wit::Packages;
use futures::future::try_join_all;
use std::sync::LazyLock;
use std::time::Duration;
use tokio::time::{Instant, sleep};
use wasmtime::component::{Accessor, Component, Linker as ComponentLinker, Val as Value};
use wasmtime::{
    AsContextMut, Caller, Engine, Instance, Linker, Memory, Module, Result, Store, StoreContextMut,
    TypedFunc, Val,
};
use wit_component::{ComponentEncoder, StringEncoding, embed_component_metadata};
use wit_parser::Resolve;

const WIT: &str = include_str!("suspend/wait.wit");
const APP: &str = include_str!("suspend/app.abel");

fn compile(text: &str) -> std::result::Result<Compiler, String> {
    compile_for("app", text)
}

fn compile_for(world: &str, text: &str) -> std::result::Result<Compiler, String> {
    let packages = Packages::parse(WIT, Some(world)).unwrap();
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(packages));
    match compiler.load_file("app.abel", text) {
        Ok(_) => Ok(compiler),
        Err(errors) => Err(Error::Compile(errors).render(&compiler.sources, false)),
    }
}

fn module(text: &str, options: Options) -> emit::Output {
    module_for("app", text, options)
}

fn module_for(world: &str, text: &str, options: Options) -> emit::Output {
    let compiler = compile_for(world, text).unwrap_or_else(|e| panic!("{e}"));
    let state = compiler.state();
    let exports = state.defs().filter_map(|(id, def)| Some((def.export_name.clone()?, id)));
    emit::component(state, &exports.collect::<Vec<_>>(), options)
}

/// What happens to a call that the export makes.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Plan {
    AtOnce,
    /// It is done after an event that says that it has started.
    Later,
    /// It starts at once and is done later.
    Started,
    /// The export is cancelled while the call waits to start, after an event that says that
    /// it has started, or if it started at once.
    CancelWaiting,
    CancelLater,
    CancelStarted,
    /// It is cancelled, but the call is done by then.
    CancelDone,
}

const PLANS: [Plan; 7] = [
    Plan::AtOnce,
    Plan::Later,
    Plan::Started,
    Plan::CancelWaiting,
    Plan::CancelLater,
    Plan::CancelStarted,
    Plan::CancelDone,
];

impl Plan {
    fn cancels(self) -> bool {
        !matches!(self, Plan::AtOnce | Plan::Later | Plan::Started)
    }
}

const STARTING: i32 = 0;
const STARTED: i32 = 1;
const RETURNED: i32 = 2;
const CANCELLED: i32 = 6;
const SUBTASK: i32 = 0x51;
const SET: i32 = 0x5e;

/// What the component model would know.
#[derive(Default)]
struct Model {
    /// One for each call. Those after them are done at once.
    plans: Vec<Plan>,
    calls: usize,
    /// The call that hasn't started, with its parameters.
    pending: Option<(&'static str, Vec<i32>)>,
    /// What a call that has started will return, and where.
    results: Option<(i32, Results)>,
    done: bool,
    context: i32,
    set: bool,
    subtask: bool,
    joined: bool,
    result: Option<Vec<i32>>,
    texts: Vec<String>,
    cancelled: bool,
    /// What the module exports.
    exports: Option<(Memory, Allocate)>,
}

impl Model {
    /// What happens to the last call.
    fn plan(&self) -> Plan {
        self.plans.get(self.calls - 1).copied().unwrap_or(Plan::AtOnce)
    }
}

enum Results {
    Unit,
    Text(String),
    Texts(std::result::Result<Vec<String>, String>),
}

type Context<'a> = Caller<'a, Model>;
type Allocate = TypedFunc<(i32, i32, i32, i32), i32>;

fn words(data: &[u8], at: i32, count: usize) -> Vec<i32> {
    let word = |i| i32::from_le_bytes(data[at as usize + 4 * i..][..4].try_into().unwrap());
    (0..count).map(word).collect()
}

fn text(data: &[u8], at: i32) -> String {
    let [at, length] = words(data, at, 2)[..] else { unreachable!() };
    String::from_utf8(data[at as usize..][..length as usize].to_vec()).unwrap()
}

fn list(data: &[u8], at: i32) -> Vec<String> {
    let [at, length] = words(data, at, 2)[..] else { unreachable!() };
    (0..length).map(|i| text(data, at + 8 * i)).collect()
}

fn memory(store: &StoreContextMut<Model>) -> Memory {
    store.data().exports.as_ref().unwrap().0
}

fn write(caller: &mut StoreContextMut<Model>, at: i32, words: &[i32]) {
    let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    memory(caller).write(caller, at as usize, &bytes).unwrap();
}

/// Allocates as a caller that passes data in does.
fn allocate(caller: &mut StoreContextMut<Model>, bytes: &[u8]) -> Result<i32> {
    let realloc = caller.data().exports.as_ref().unwrap().1.clone();
    let at = realloc.call(&mut *caller, (0, 0, 4, bytes.len() as i32))?;
    memory(caller).write(caller, at as usize, bytes)?;
    Ok(at)
}

fn write_text(caller: &mut StoreContextMut<Model>, at: i32, text: &str) -> Result<()> {
    let address = allocate(caller, text.as_bytes())?;
    write(caller, at, &[address, text.len() as i32]);
    Ok(())
}

/// Starts the pending call, which reads its parameters.
fn start(caller: &mut StoreContextMut<Model>) -> Result<()> {
    let (name, args) = caller.data_mut().pending.take().expect("a call is pending");
    let data = memory(caller).data(&*caller);
    let results = match name {
        "fetch" => {
            let key = String::from_utf8(data[args[0] as usize..][..args[1] as usize].to_vec())?;
            Results::Text(key.to_uppercase())
        }
        "pick" => {
            let (a, all) = (text(data, args[0]), list(data, args[0] + 8));
            let n = words(data, args[0] + 16, 1)[0] as usize;
            Results::Texts(match n > all.len() {
                true => Err(format!("{a} has no {n}")),
                false => Ok(all[..n].to_vec()),
            })
        }
        _ => Results::Unit,
    };
    caller.data_mut().results = Some((*args.last().unwrap(), results));
    Ok(())
}

/// Ends the call that has started, writing its result.
fn complete(caller: &mut StoreContextMut<Model>) -> Result<()> {
    let (at, results) = caller.data_mut().results.take().expect("a call has started");
    caller.data_mut().done = true;
    match results {
        Results::Unit => {}
        Results::Text(text) => write_text(caller, at, &text)?,
        Results::Texts(Err(message)) => {
            write(caller, at, &[1]);
            write_text(caller, at + 4, &message)?;
        }
        Results::Texts(Ok(all)) => {
            write(caller, at, &[0]);
            let items = allocate(caller, &vec![0; 8 * all.len()])?;
            for (i, item) in all.iter().enumerate() {
                write_text(caller, items + 8 * i as i32, item)?;
            }
            write(caller, at + 4, &[items, all.len() as i32]);
        }
    }
    Ok(())
}

fn call(mut caller: Context, name: &'static str, args: Vec<i32>) -> Result<i32> {
    let model = caller.data_mut();
    assert!(!model.subtask, "one call at a time");
    model.pending = Some((name, args));
    model.calls += 1;
    let plan = model.plan();
    let caller = &mut caller.as_context_mut();
    if !matches!(plan, Plan::Later | Plan::CancelWaiting | Plan::CancelLater) {
        start(caller)?;
    }
    if plan == Plan::AtOnce {
        complete(caller)?;
        return Ok(RETURNED);
    }
    let model = caller.data_mut();
    (model.subtask, model.done) = (true, false);
    Ok(SUBTASK << 4 | if model.pending.is_some() { STARTING } else { STARTED })
}

fn linker(engine: &Engine) -> Result<Linker<Model>> {
    let mut linker = Linker::new(engine);
    let source = "demo:wait/source";
    linker.func_wrap(source, "[async-lower]fetch", |c: Context, a: i32, b: i32, r: i32| {
        call(c, "fetch", vec![a, b, r])
    })?;
    linker.func_wrap(source, "[async-lower]pick", |c: Context, args: i32, r: i32| {
        call(c, "pick", vec![args, r])
    })?;
    linker.func_wrap(source, "[async-lower]pause", |c: Context, ms: i32| {
        call(c, "pause", vec![ms])
    })?;
    let root = "$root";
    linker.func_wrap(root, "[context-get-0]", |c: Context| c.data().context)?;
    linker
        .func_wrap(root, "[context-set-0]", |mut c: Context, to: i32| c.data_mut().context = to)?;
    linker.func_wrap(root, "[waitable-set-new]", |mut c: Context| {
        assert!(!std::mem::replace(&mut c.data_mut().set, true));
        SET
    })?;
    linker.func_wrap(root, "[waitable-join]", |mut c: Context, subtask: i32, set: i32| {
        assert!(subtask == SUBTASK && [0, SET].contains(&set) && c.data().subtask);
        c.data_mut().joined = set != 0;
    })?;
    linker.func_wrap(root, "[waitable-set-drop]", |mut c: Context, set: i32| {
        assert!(set == SET && !c.data().joined);
        assert!(std::mem::replace(&mut c.data_mut().set, false));
    })?;
    linker.func_wrap(root, "[subtask-drop]", |mut c: Context, subtask: i32| {
        assert!(subtask == SUBTASK && !c.data().joined && c.data().done);
        assert!(std::mem::replace(&mut c.data_mut().subtask, false));
    })?;
    linker.func_wrap(root, "[subtask-cancel]", |mut c: Context, _: i32| -> Result<i32> {
        assert!(!c.data().joined && !c.data().done);
        let state = match c.data().plan() {
            Plan::CancelWaiting => 3,
            Plan::CancelLater | Plan::CancelStarted => 4,
            _ => {
                complete(&mut c.as_context_mut())?;
                RETURNED
            }
        };
        (c.data_mut().pending, c.data_mut().results) = (None, None);
        c.data_mut().done = true;
        Ok(state)
    })?;
    linker.func_wrap("[export]$root", "[task-cancel]", |mut c: Context| {
        c.data_mut().cancelled = true
    })?;
    // The result is read when it is returned, since the export frees it afterwards.
    let jobs = "[export]demo:wait/jobs";
    for name in ["greet", "nested", "quick"].into_iter().chain(LISTS) {
        let name = format!("[task-return]{name}");
        linker.func_wrap(jobs, &name, |mut c: Context, at: i32, length: i32| {
            let data =
                memory(&c.as_context_mut()).data(&c)[at as usize..][..length as usize].to_vec();
            c.data_mut().texts = vec![String::from_utf8(data).unwrap()];
            c.data_mut().result = Some(vec![]);
        })?;
    }
    linker.func_wrap(jobs, "[task-return]many", |mut c: Context, tag: i32, at: i32, n: i32| {
        let data = memory(&c.as_context_mut()).data(&c).to_vec();
        c.data_mut().texts = match tag {
            0 => (0..n).map(|i| text(&data, at + 8 * i)).collect(),
            _ => vec![String::from_utf8(data[at as usize..][..n as usize].to_vec()).unwrap()],
        };
        c.data_mut().result = Some(vec![tag]);
    })?;
    linker.func_wrap(jobs, "[task-return]wide", |_: i32| ())?;
    Ok(linker)
}

/// The blocks in use, in memory where they begin at `start`.
fn in_use(memory: &[u8], start: u32) -> Vec<Block> {
    let blocks = runtime::blocks(memory, start).unwrap();
    blocks.into_iter().filter(|b| !b.is_free() && !b.is_permanent()).collect()
}

/// The exports that take a list and a number, and return a string.
const LISTS: [&str; 12] = [
    "branches",
    "matches",
    "loops",
    "starts",
    "calls",
    "recursive",
    "tails",
    "closures",
    "higher",
    "methods",
    "returns",
    "numbers",
];

/// A compiled program.
struct Compiled {
    engine: Engine,
    module: Module,
    heap_start: u32,
}

impl Compiled {
    fn new(text: &str, options: Options) -> Self {
        let engine = Engine::default();
        let output = module(text, options);
        let module = Module::new(&engine, output.wasm).unwrap();
        Self { engine, module, heap_start: output.heap_start }
    }
}

static CHECKED_APP: LazyLock<Compiled> = LazyLock::new(|| Compiled::new(APP, CHECKED));

struct Run {
    texts: Vec<String>,
    /// How many imports were called.
    calls: usize,
    /// How many blocks were in use each time that the export waited, and at the end.
    waits: Vec<usize>,
    left: usize,
    cancelled: bool,
}

/// Runs an export, following one plan for each call it makes.
fn run(
    app: &Compiled,
    name: &str,
    args: &[&[&str]],
    n: Option<i64>,
    plans: &[Plan],
) -> Result<Run> {
    let Compiled { engine, module, heap_start } = app;
    let mut store = Store::new(engine, Model { plans: plans.to_vec(), ..Model::default() });
    let instance: Instance = linker(engine)?.instantiate(&mut store, module)?;
    let memory = instance.get_memory(&mut store, "memory").unwrap();
    let realloc: Allocate = instance.get_typed_func(&mut store, "cabi_realloc")?;
    store.data_mut().exports = Some((memory, realloc.clone()));
    if let Some(initialize) = instance.get_func(&mut store, "_initialize") {
        initialize.call(&mut store, &[], &mut [])?;
    }
    // Values stay in use.
    let before = in_use(memory.data(&store), *heap_start).len();
    let new = |store: &mut Store<Model>, bytes: &[u8]| -> Result<i32> {
        let at = realloc.call(&mut *store, (0, 0, 4, bytes.len() as i32))?;
        memory.write(store, at as usize, bytes)?;
        Ok(at)
    };
    let mut params = Vec::new();
    for arg in args {
        let mut parts = Vec::new();
        for text in *arg {
            parts.extend(new(&mut store, text.as_bytes())?.to_le_bytes());
            parts.extend((text.len() as i32).to_le_bytes());
        }
        // A number means that the argument is a list.
        params.extend(match n {
            Some(_) => vec![new(&mut store, &parts)?, arg.len() as i32],
            None => words(&parts, 0, 2),
        });
    }
    let mut params: Vec<Val> = params.into_iter().map(Val::I32).collect();
    params.extend(n.map(Val::I64));

    let export = format!("[async-lift]demo:wait/jobs#{name}");
    let begin = instance.get_func(&mut store, &export).unwrap();
    let callback = format!("[callback]{export}");
    let callback = instance.get_typed_func::<(i32, i32, i32), i32>(&mut store, &callback)?;
    let mut code = [Val::I32(0)];
    begin.call(&mut store, &params, &mut code)?;
    let mut code = code[0].unwrap_i32();
    let mut waits = Vec::new();
    while code != 0 {
        assert_eq!(code, SET << 4 | 2);
        assert!(store.data().joined);
        waits.push(in_use(memory.data(&store), *heap_start).len() - before);
        let plan = store.data().plan();
        if matches!(plan, Plan::Later | Plan::CancelLater) {
            start(&mut store.as_context_mut())?;
            assert_eq!(callback.call(&mut store, (1, SUBTASK, STARTED))?, code);
            waits.push(in_use(memory.data(&store), *heap_start).len() - before);
        }
        let event = match plan.cancels() {
            true => (CANCELLED, 0, 0),
            false => {
                complete(&mut store.as_context_mut())?;
                (1, SUBTASK, RETURNED)
            }
        };
        code = callback.call(&mut store, event)?;
    }
    let left = in_use(memory.data(&store), *heap_start).len() - before;
    let model = store.into_data();
    assert!(!model.set && !model.subtask && !model.joined, "a handle is left");
    assert_ne!(model.cancelled, model.result.is_some());
    let (texts, calls, cancelled) = (model.texts, model.calls, model.cancelled);
    Ok(Run { texts, calls, waits, left, cancelled })
}

const CHECKED: Options = Options { checked: true, fault: None };

/// Runs an export with every order of events and each way that it can end, returning how
/// many there are. It must give the expected result, and leave nothing behind.
fn explore(name: &str, args: &[&[&str]], n: Option<i64>, expected: &[&str]) -> Result<usize> {
    let mut waiting: Vec<Vec<Plan>> = vec![Vec::new()];
    let mut count = 0;
    while let Some(plans) = waiting.pop() {
        let context = format!("{name} {n:?} {plans:?}");
        let run =
            run(&CHECKED_APP, name, args, n, &plans).map_err(|e| e.context(context.clone()))?;
        assert_eq!(run.left, 0, "{context}");
        assert_eq!(run.cancelled, plans.last().is_some_and(|plan| plan.cancels()), "{context}");
        assert_eq!(run.texts, if run.cancelled { &[] } else { expected }, "{context}");
        count += 1;
        // The calls after those in the plan were done at once.
        for before in plans.len()..run.calls {
            let mut plans = plans.clone();
            plans.resize(before, Plan::AtOnce);
            waiting.extend(PLANS[1..].iter().map(|plan| [&plans[..], &[*plan]].concat()));
        }
    }
    Ok(count)
}

#[test]
fn a_string_survives_waiting() -> Result<()> {
    assert_eq!(explore("greet", &[&["bob"]], None, &["hello bob, KEY-BOB and bob"])?, 7);
    // The task, the frames of the function and of the call, the name, the greeting and,
    // until the call has started, the key.
    for (plan, waits) in [
        (Plan::AtOnce, &[][..]),
        (Plan::Later, &[6, 5]),
        (Plan::Started, &[5]),
        (Plan::CancelWaiting, &[6]),
    ] {
        let run = run(&CHECKED_APP, "greet", &[&["bob"]], None, &[plan])?;
        assert_eq!(run.waits, waits, "{plan:?}");
    }
    Ok(())
}

/// A function with three calls.
#[test]
fn several_waits() -> Result<()> {
    let names: &[&str] = &["a", "b", "c"];
    for (n, expected) in [(1, &["a", "b", "A"][..]), (0, &["only <A>"]), (3, &["A has no 4"])] {
        assert_eq!(explore("many", &[names], Some(n), expected)?, (1 + 3 + 9) * 4 + 27);
    }
    Ok(())
}

/// Exports called with `["a", "b", "c"]` and a number, and what they return.
const CASES: [(&str, i64, &str); 21] = [
    ("branches", 0, "Aa+0"),
    ("branches", 1, "a+a-"),
    ("branches", 2, "Baca+2"),
    ("matches", 1, "few1"),
    ("matches", 2, "B2b"),
    ("matches", 4, "a has no 4E"),
    ("loops", 1, "b1Aa1a1Ca1"),
    ("starts", 0, "AA1A1"),
    ("starts", 2, "A1AA1"),
    ("calls", 0, "a<A>ak<K>kc"),
    ("calls", 1, "a<A>a2<A2>ak<K>kc"),
    ("recursive", 0, "A0B1C2.c2b1a0"),
    ("tails", 5, "A"),
    ("closures", 0, "0!Aa'0!Bb'0!"),
    ("closures", 1, "1!Aa'b1!1!"),
    ("higher", 1, "a?b?c?z??"),
    ("methods", 0, "Aab"),
    ("methods", 1, "bAa"),
    ("returns", 0, "ok 112233"),
    ("returns", 1, "err 12233 has no 4"),
    ("numbers", 3, "X2000.512000000000a10.5true"),
];

/// Waiting in all parts of the language.
#[test]
fn waiting_anywhere() -> Result<()> {
    let mut count = 0;
    std::thread::scope(|scope| -> Result<()> {
        let threads: Vec<_> = (CASES.iter())
            .map(|(name, n, expected)| {
                scope.spawn(move || explore(name, &[&["a", "b", "c"]], Some(*n), &[expected]))
            })
            .collect();
        for thread in threads {
            count += thread.join().unwrap()?;
        }
        Ok(())
    })?;
    println!("{count} orders");
    Ok(())
}

/// Calls of each function that `higher` can choose, which are too many to try all orders.
#[test]
fn functions_that_wait_are_values() -> Result<()> {
    for (n, expected) in [(0, "ABCZ"), (2, "a<A>b<B>c<C>z<Z><Z<Z>>")] {
        for plan in PLANS {
            for before in 0..5 {
                let mut plans =
                    vec![if before % 2 == 0 { Plan::Later } else { Plan::Started }; before];
                plans.push(plan);
                let run = run(&CHECKED_APP, "higher", &[&["a", "b", "c"]], Some(n), &plans)?;
                assert_eq!((run.left, run.calls), (0, if plan.cancels() { before + 1 } else { 5 }));
                assert_eq!(run.texts, if run.cancelled { vec![] } else { vec![expected] });
            }
        }
    }
    Ok(())
}

/// Tail calls and loops need no more memory or stack the longer they go on.
#[test]
fn tail_calls_keep_no_frames() -> Result<()> {
    let run_all = |name, n, plans: &[Plan]| run(&CHECKED_APP, name, &[&["a"]], Some(n), plans);
    let run = run_all("tails", 200_000, &[])?;
    assert_eq!((run.left, run.calls, run.waits.len()), (0, 100_000, 0));
    let run = run_all("tails", 2_000, &[Plan::Later; 1_000])?;
    assert_eq!((run.left, run.calls), (0, 1_000));
    // The task, one frame, the call and, until it has started, what it is given.
    assert!(run.waits.chunks(2).all(|waits| waits == [4, 3]), "{:?}", &run.waits[..4]);
    Ok(())
}

/// Random programs give the same results as when nothing waits.
fn random_programs(seeds: std::ops::Range<u64>) -> Result<()> {
    let program = |body: &str, fetch: &str| {
        format!(
            "(ns app (:require [\"demo:wait/source\" :as source]))\n{TYPES}\n{fetch}\n
             (defn f [^string text ^Item item ^List list] {body})
             (defn ^:export greet [name]
               (match (f name (->Item (str name \"i\") 3 (none)) shared-list)
                 (some s) (str \"some \" s)
                 (none) \"none\"))"
        )
    };
    let ways = [
        "(defn fetch [^string k] (do (source/pause 1) (str \"<\" k \">\")))",
        "(defn fetch [^string k]
           (match (source/pick k (array k) 1)
             (ok all) (str \"<\" (nth all 0) \">\")
             (err e) e))",
    ];
    let (mut waited, mut cancelled) = (0, 0);
    for seed in seeds {
        let body = Generator::program(seed, true);
        let plain = program(&body, "(defn fetch [^string k] (str \"<\" k \">\"))");
        let expected = run(&Compiled::new(&plain, CHECKED), "greet", &[&["ab"]], None, &[])?.texts;
        let text = program(&body, ways[seed as usize % 2]);
        let app = Compiled::new(&text, CHECKED);
        let mut random = seed + 1;
        let mut plan = |among: &[Plan]| {
            random = random.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            among[(random >> 33) as usize % among.len()]
        };
        let calls = run(&app, "greet", &[&["ab"]], None, &[])?.calls;
        let mut all = vec![vec![], vec![Plan::Later; calls], vec![Plan::Started; calls]];
        all.push((0..calls).map(|_| plan(&PLANS[..3])).collect());
        for before in (0..calls).take(8) {
            let mut plans: Vec<_> = (0..before).map(|_| plan(&PLANS[..3])).collect();
            plans.push(plan(&PLANS[3..]));
            all.push(plans);
        }
        for plans in all {
            let run = run(&app, "greet", &[&["ab"]], None, &plans)
                .map_err(|e| e.context(format!("seed {seed} {plans:?}\n{text}")))?;
            assert_eq!(run.left, 0, "seed {seed} {plans:?}\n{text}");
            waited += run.waits.len();
            match run.cancelled {
                true => cancelled += 1,
                false => assert_eq!(run.texts, expected, "seed {seed} {plans:?}\n{text}"),
            }
        }
    }
    println!("waited {waited} times, cancelled {cancelled} times");
    assert!(waited > 100 && cancelled > 30);
    Ok(())
}

// In parts, so that they run in parallel.
#[test]
fn random_programs_1() -> Result<()> {
    random_programs(0..150)
}

#[test]
fn random_programs_2() -> Result<()> {
    random_programs(1000..1150)
}

#[test]
fn random_programs_3() -> Result<()> {
    random_programs(2000..2150)
}

#[test]
fn a_call_can_be_an_operand() -> Result<()> {
    explore("nested", &[&["x"]], None, &["x1X2x3"])?;
    assert_eq!(explore("quick", &[&["x"]], None, &["x"])?, 1);
    Ok(())
}

/// A compiler that forgets what the frame holds is caught.
#[test]
fn leaks_are_found() -> Result<()> {
    let app = Compiled::new(APP, Options { checked: true, fault: Some(Fault::Leak) });
    let run = run(&app, "greet", &[&["bob"]], None, &[Plan::CancelStarted])?;
    // The name and the greeting.
    assert_eq!(run.left, 2);
    Ok(())
}

#[test]
fn a_value_cant_wait_yet() {
    let text = "(ns app (:require [\"demo:wait/source\" :as source]))\n(def x (source/fetch \"\"))";
    let error = compile(text).err().unwrap();
    assert!(error.contains("computing `x` may suspend, which isn't supported yet"), "{error}");
    assert!(error.contains("--> app.abel:2:"), "{error}");
}

/// Functions that wait can be defined in a session, and those that don't get to a call that
/// waits work.
#[test]
fn a_session_cant_wait_yet() {
    let packages = Packages::parse(WIT, Some("app")).unwrap();
    let mut session = Session::with_options(Box::new(NoLoader), packages, CHECKED).unwrap();
    let mut eval = |text: &str| {
        let file = session.compiler.sources.add("test", text);
        let form = &read_all(file, text).unwrap()[0];
        let result = session.eval(form).map(|value| value.to_string());
        session.check_memory().unwrap();
        result.map_err(|e| e.render(&session.compiler.sources, false))
    };
    eval("(ns user (:require [\"demo:wait/source\" :as source]))").unwrap();
    eval("(defn cached [k] (if (= k \"\") \"none\" (str k (source/fetch (str k \"1\")))))")
        .unwrap();
    assert_eq!(eval("(cached \"\")").unwrap(), "\"none\" : string");
    let error = eval("(cached \"a\")").unwrap_err();
    assert!(
        error.contains("`fetch` may suspend, which isn't supported in a session yet"),
        "{error}"
    );
}

#[test]
fn imports_start_suspension() {
    let compile = |text: &str| {
        compile(&format!("(ns app (:require [\"demo:wait/source\" :as source]))\n{text}"))
    };
    let cases = [
        "(defn ^:export greet ^string [k] (source/fetch k))",
        "(defn ^:export greet ^string [k] (let [f (fn [k] (source/fetch k))] (f k)))",
        "(defn use ^string [f k] (f k)) (defn ^:export greet [k] (use source/fetch k))",
    ];
    for text in cases {
        let error = compile(text).err().expect(text);
        assert!(error.contains("can't suspend, but"), "{text}: {error}");
        assert!(error.contains("`fetch` is an async import"), "{text}: {error}");
    }
    let compiler = compile("(defn ^:export greet [k] (source/fetch k))").ok().unwrap();
    let state = compiler.state();
    let ty = |name: &str| {
        state.signature(state.defs().find(|(_, d)| d.name == name).unwrap().0).to_string()
    };
    assert_eq!(ty("fetch"), "(Fn [string] (~> string))");
    assert_eq!(ty("greet"), "(Fn [string] (~> string))");
}

/// The text of a component, named so that it can be nested in another one.
fn encode(module: &mut Vec<u8>, world: &str) -> String {
    let text = wasmprinter::print_bytes(encode_bytes(module, world)).unwrap();
    text.replacen("(component", &format!("(component ${world}"), 1)
}

fn encode_bytes(module: &mut Vec<u8>, world: &str) -> Vec<u8> {
    let mut resolve = Resolve::default();
    let package = resolve.push_source("wait.wit", WIT).unwrap();
    let id = resolve.select_world(&[package], Some(world)).unwrap();
    embed_component_metadata(module, &resolve, id, StringEncoding::UTF8).unwrap();
    let mut encoder = ComponentEncoder::default();
    encoder.validate(true).module(module).unwrap().encode().unwrap()
}

/// The compiled program and one that calls it, joined.
fn composed(app: &[u8]) -> String {
    let text = wasmprinter::print_bytes(app).unwrap();
    // Nothing else uses the first 8 bytes.
    let heap = r#"(func (export "heap") (result i32)
        (i32.store (i32.const 0) (i32.const 0))
        (i32.store (i32.const 4) (i32.mul (memory.size) (i32.const 65536)))
        (i32.const 0)))"#;
    let end = text.rfind(')').unwrap();
    let app = encode(&mut wat::parse_str(format!("{}{heap}", &text[..end])).unwrap(), "app");
    let race = encode(&mut wat::parse_str(include_str!("suspend/race.wat")).unwrap(), "race");
    format!(
        r#"(component
          (import "demo:wait/source" (instance $source
            (export "fetch" (func async (param "key" string) (result string)))
            (export "pick" (func async (param "a" string) (param "all" (list string))
              (param "n" s64) (result (result (list string) (error string)))))
            (export "pause" (func async (param "ms" u32)))))
          {app}
          {race}
          (instance $a (instantiate $app (with "demo:wait/source" (instance $source))))
          (instance $r (instantiate $race
            (with "demo:wait/source" (instance $source))
            (with "demo:wait/jobs" (instance $a "demo:wait/jobs"))))
          (export "race" (func $r "race"))
          (export "heap" (func $a "heap"))
          (export "jobs" (instance $a "demo:wait/jobs")))"#
    )
}

/// The functions that the program imports. `fetch` takes as long as `delay` says.
fn source(
    engine: &Engine,
    delay: impl Fn(&str) -> u32 + Send + Sync + 'static,
) -> Result<ComponentLinker<()>> {
    let mut linker = ComponentLinker::<()>::new(engine);
    let mut source = linker.instance("demo:wait/source")?;
    let wait = |ms: u32| sleep(Duration::from_millis(ms.into()));
    source.func_wrap_concurrent("fetch", move |_, (key,): (String,)| {
        let delay = delay(&key);
        Box::pin(async move {
            wait(delay).await;
            Ok((key.to_uppercase(),))
        })
    })?;
    source.func_wrap_concurrent("pick", move |_, (a, all, n): (String, Vec<String>, i64)| {
        Box::pin(async move {
            wait(1).await;
            Ok((match all.get(..n as usize) {
                Some(found) => Ok(found.to_vec()),
                None => Err(format!("{a} has no {n}")),
            },))
        })
    })?;
    source.func_wrap_concurrent("pause", move |_, (ms,): (u32,)| {
        Box::pin(async move {
            wait(ms).await;
            Ok(())
        })
    })?;
    Ok(linker)
}

/// Races `greet`, whose import takes 20 ms, against a timer in real components. Returns
/// the outcome and how many blocks are left.
fn race(fault: Option<Fault>, ms: u32) -> Result<(u32, usize)> {
    let engine = Engine::default();
    let app = module(APP, Options { checked: true, fault });
    let component = Component::new(&engine, composed(&app.wasm))?;
    let linker = source(&engine, |_| 20)?;
    // Time is simulated, so that each cancellation comes at a known point.
    let runtime =
        tokio::runtime::Builder::new_current_thread().enable_time().start_paused(true).build()?;
    runtime.block_on(async {
        let mut store = Store::new(&engine, ());
        let instance = linker.instantiate_async(&mut store, &component).await?;
        let race = instance.get_typed_func::<(u32,), (u32,)>(&mut store, "race")?;
        let mut outcome = 0;
        for _ in 0..3 {
            outcome = race.call_async(&mut store, (ms,)).await?.0;
        }
        let jobs = instance.get_export_index(&mut store, None, "jobs").unwrap();
        let greet = instance.get_export_index(&mut store, Some(&jobs), "greet").unwrap();
        let greet = instance.get_func(&mut store, greet).unwrap();
        let mut text = [Value::Bool(false)];
        greet.call_async(&mut store, &[Value::String("al".into())], &mut text).await?;
        assert_eq!(text[0], Value::String("hello al, KEY-AL and al".into()));
        let wide = instance.get_export_index(&mut store, Some(&jobs), "wide").unwrap();
        let wide = instance.get_func(&mut store, wide).unwrap();
        let names = Value::Tuple((0..9).map(|i| Value::String(format!("name {i}"))).collect());
        wide.call_async(&mut store, std::slice::from_ref(&names), &mut text).await?;
        assert_eq!(text[0], names);
        // With a mistake, only the calls that are cancelled are of interest.
        for (name, n, expected) in CASES.into_iter().filter(|_| fault.is_none()) {
            let function = instance.get_export_index(&mut store, Some(&jobs), name).unwrap();
            let function = instance.get_func(&mut store, function).unwrap();
            let names = ["a", "b", "c"].map(|name| Value::String(name.into()));
            let args = [Value::List(names.into()), Value::S64(n)];
            function.call_async(&mut store, &args, &mut text).await?;
            assert_eq!(text[0], Value::String(expected.into()), "{name} {n}");
        }
        let heap = instance.get_typed_func::<(), (Vec<u8>,)>(&mut store, "heap")?;
        let (memory,) = heap.call_async(&mut store, ()).await?;
        store.assert_concurrent_state_empty();
        Ok((outcome, in_use(&memory, app.heap_start).len()))
    })
}

#[test]
fn real_components() -> Result<()> {
    const CANCELLED: u32 = 4;
    let length = "hello bob, KEY-BOB and bob".len() as u32;
    assert_eq!(race(None, 5)?, (CANCELLED, 0));
    assert_eq!(race(None, 50)?, (1000 + length, 0));
    // Both are done at the same time, in either order.
    let (_, left) = race(None, 20)?;
    assert_eq!(left, 0);
    // Each of the three cancelled calls forgets the name and the greeting.
    assert_eq!(race(Some(Fault::Leak), 5)?, (CANCELLED, 6));
    Ok(())
}

/// Calls everything at the same time in one instance, together with a call that is
/// cancelled. Each call takes as long as it would alone, and returns the same.
#[test]
fn overlapping_calls() -> Result<()> {
    let engine = Engine::default();
    let app = module(APP, Options { checked: true, fault: None });
    let component = Component::new(&engine, composed(&app.wasm))?;
    let run = |seed: u32| {
        // Another order of events for each seed.
        let delay = move |key: &str| {
            let hash = key.bytes().fold(seed, |h, b| (h ^ b as u32).wrapping_mul(0x0100_0193));
            1 + (hash >> 8) % 40
        };
        let linker = source(&engine, delay)?;
        let runtime = tokio::runtime::Builder::new_current_thread()
            .enable_time()
            .start_paused(true)
            .build()?;
        runtime.block_on(async {
            let mut store = Store::new(&engine, ());
            let instance = linker.instantiate_async(&mut store, &component).await?;
            let race = instance.get_typed_func::<(u32,), (u32,)>(&mut store, "race")?;
            let heap = instance.get_typed_func::<(), (Vec<u8>,)>(&mut store, "heap")?;
            let jobs = instance.get_export_index(&mut store, None, "jobs").unwrap();
            let mut calls = Vec::new();
            for (name, n, expected) in CASES {
                let function = instance.get_export_index(&mut store, Some(&jobs), name).unwrap();
                let function = instance.get_func(&mut store, function).unwrap();
                calls.push((function, name, n, expected));
            }
            let call = async |accessor: &Accessor<()>, (function, name, n, expected): &_| {
                let function: &wasmtime::component::Func = function;
                let names = ["a", "b", "c"].map(|name| Value::String(name.into()));
                let args = [Value::List(names.into()), Value::S64(*n)];
                let mut text = [Value::Bool(false)];
                let start = Instant::now();
                function.call_concurrent(accessor, &args, &mut text).await?;
                let expected: &&str = expected;
                assert_eq!(text[0], Value::String(expected.to_string()), "{seed} {name} {n}");
                wasmtime::error::Ok(start.elapsed())
            };
            let mut alone = Vec::new();
            for one in &calls {
                alone.push(store.run_concurrent(async |a| call(a, one).await).await??);
            }
            // `greet` fetches this key, and is cancelled just before it has it.
            let ms = delay("key-bob") - 1;
            let start = Instant::now();
            let (together, raced) = store
                .run_concurrent(async |a| {
                    let all = try_join_all(calls.iter().map(|one| call(a, one)));
                    futures::future::try_join(all, race.call_concurrent(a, (ms,))).await
                })
                .await??;
            assert_eq!(together, alone, "{seed}");
            assert_eq!(start.elapsed(), *alone.iter().max().unwrap(), "{seed}");
            let (memory,) = heap.call_async(&mut store, ()).await?;
            assert_eq!(in_use(&memory, app.heap_start).len(), 0, "{seed}");
            store.assert_concurrent_state_empty();
            wasmtime::error::Ok(raced.0)
        })
    };
    for seed in 1..=30 {
        // It is cancelled while it waits, except if it takes no time at all.
        assert_eq!(run(seed)?, 4, "{seed}");
    }
    Ok(())
}

/// What one call does to an atom is seen by the others when they continue.
#[test]
fn overlapping_calls_share_state() -> Result<()> {
    let engine = Engine::default();
    let text = r#"(ns room (:require ["demo:wait/source" :as source]))
; Other calls change the atom while this one waits.
(def ^(Atom (Vec string)) present (atom []))
(defn ^:export visit [name]
  (swap! present conj name)
  (source/fetch name)
  (let [all @present]
    (reset! present (filter (fn [other] (not= other name)) all))
    (reduce (fn [out other] (str out other " ")) "" all)))"#;
    let mut app = module_for("room", text, Options { checked: true, fault: None });
    let component = Component::new(&engine, encode(&mut app.wasm, "room"))?;
    let linker = source(&engine, |key| key.parse().unwrap())?;
    let runtime =
        tokio::runtime::Builder::new_current_thread().enable_time().start_paused(true).build()?;
    runtime.block_on(async {
        let mut store = Store::new(&engine, ());
        let instance = linker.instantiate_async(&mut store, &component).await?;
        let visit = instance.get_typed_func::<(String,), (String,)>(&mut store, "visit")?;
        let found = store
            .run_concurrent(async |a| {
                let call = |name: &str| visit.call_concurrent(a, (name.to_owned(),));
                try_join_all(["30", "10", "20"].map(call)).await
            })
            .await??;
        assert_eq!(
            found.iter().map(|(text,)| &text[..]).collect::<Vec<_>>(),
            ["30 ", "30 10 20 ", "30 20 "]
        );
        Ok(())
    })
}

/// A program that runs from the command line can wait for the host and for components
/// that wait themselves.
#[test]
fn programs_wait_for_imports() -> Result<()> {
    let app = encode_bytes(&mut module(APP, Options { checked: true, fault: None }).wasm, "plain");
    let relay = r#"(ns relay (:require ["demo:wait/jobs" :as jobs]))
(defn ^:export twice [name] (str (jobs/greet name) "; " (jobs/greet (str name "2"))))"#;
    let relay = encode_bytes(
        &mut module_for("relay", relay, Options { checked: true, fault: None }).wasm,
        "relay",
    );
    let mut program = Program::new(&relay)?;
    let mut source = program.host.linker.instance("demo:wait/source")?;
    source.func_wrap_concurrent("fetch", |_, (key,): (String,)| {
        Box::pin(async move {
            sleep(Duration::from_millis(2)).await;
            match &key[..] {
                "key-bad" => Err(wasmtime::format_err!("the line is dead")),
                _ => Ok((key.to_uppercase(),)),
            }
        })
    })?;
    source.func_wrap_concurrent("pick", |_, (_, all, _): (String, Vec<String>, i64)| {
        Box::pin(async move { Ok((Ok::<_, String>(all),)) })
    })?;
    source.func_wrap_concurrent("pause", |_, (_,): (u32,)| Box::pin(async { Ok(()) }))?;
    program.host.add("app", &app)?;
    let call =
        |text: &str| program.call(text, None).map_err(|e| e.render(&Default::default(), false));
    let expected = "\"hello al, KEY-AL and al; hello al2, KEY-AL2 and al2\"";
    assert_eq!(call("twice(\"al\")").unwrap().unwrap(), expected);
    let error = call("twice(\"bad\")").unwrap_err();
    assert!(error.contains("the line is dead"), "{error}");
    Ok(())
}

/// `atomic` is only a check.
#[test]
fn atomic_adds_no_code() {
    let text = r#"(ns room (:require ["demo:wait/source" :as source]))
(def visits (atom 0))
(defn total [^s64 n] (loop [i 0 sum 0] (BODY (if (< i n) (recur (inc i) (+ sum i)) sum))))
(defn ^:export visit [name]
  (let [found (source/fetch name)
        n (BODY (swap! visits inc) (reset! visits (* @visits 2)) (total @visits))]
    (str found n name)))"#;
    let module = |name: &str| {
        let text = text.replace("BODY", name);
        module_for("room", &text, Options { checked: false, fault: None }).wasm
    };
    assert!(module("atomic") == module("do"));
}
