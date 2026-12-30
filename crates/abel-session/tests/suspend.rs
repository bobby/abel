//! Async exports that wait while they hold values.
//!
//! The first tests stand in for the component model, so that they can choose every
//! order of events and read the memory at any time. The others run real components.

use abel_compiler::emit::{self, Fault, Options};
use abel_compiler::runtime::{self, Block};
use abel_compiler::{Compiler, NoLoader};
use abel_session::Error;
use abel_wit::Packages;
use std::time::Duration;
use tokio::time::sleep;
use wasmtime::component::{Component, Linker as ComponentLinker, Val as Value};
use wasmtime::{
    AsContextMut, Caller, Engine, Instance, Linker, Memory, Module, Result, Store, StoreContextMut,
    TypedFunc, Val,
};
use wit_component::{ComponentEncoder, StringEncoding, embed_component_metadata};
use wit_parser::Resolve;

const WIT: &str = include_str!("suspend/wait.wit");
const APP: &str = include_str!("suspend/app.abel");

fn compile(text: &str) -> std::result::Result<Compiler, String> {
    let packages = Packages::parse(WIT, Some("app")).unwrap();
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(packages));
    match compiler.load_file("app.abel", text) {
        Ok(_) => Ok(compiler),
        Err(errors) => Err(Error::Compile(errors).render(&compiler.sources, false)),
    }
}

fn module(options: Options) -> emit::Output {
    let compiler = compile(APP).unwrap_or_else(|e| panic!("{e}"));
    let state = compiler.state();
    let exports = state.defs().filter_map(|(id, def)| Some((def.export_name.clone()?, id)));
    emit::component(state, &exports.collect::<Vec<_>>(), options)
}

/// When a call that the export makes is done.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Plan {
    AtOnce,
    /// After an event that says it has started.
    Later,
    /// The export is cancelled while the call waits to start or to finish.
    CancelWaiting,
    CancelStarted,
    /// It is cancelled, but the call is done by then.
    CancelDone,
}

const PLANS: [Plan; 5] =
    [Plan::AtOnce, Plan::Later, Plan::CancelWaiting, Plan::CancelStarted, Plan::CancelDone];

const STARTING: i32 = 0;
const STARTED: i32 = 1;
const RETURNED: i32 = 2;
const CANCELLED: i32 = 6;
const SUBTASK: i32 = 0x51;
const SET: i32 = 0x5e;

/// What the component model would know.
#[derive(Default)]
struct Model {
    plans: Vec<Plan>,
    /// The call in progress, with its parameters.
    pending: Option<(&'static str, Vec<i32>)>,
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

/// Does what an imported function does, reading its parameters only now.
fn complete(caller: &mut StoreContextMut<Model>) -> Result<()> {
    let (name, args) = caller.data_mut().pending.take().expect("a call is pending");
    caller.data_mut().done = true;
    let data = memory(caller).data(&*caller).to_vec();
    match name {
        "fetch" => {
            let key = String::from_utf8(data[args[0] as usize..][..args[1] as usize].to_vec())?;
            write_text(caller, args[2], &key.to_uppercase())?;
        }
        "pick" => {
            let (a, all) = (text(&data, args[0]), list(&data, args[0] + 8));
            let n = words(&data, args[0] + 16, 1)[0] as usize;
            if n > all.len() {
                write(caller, args[1], &[1]);
                write_text(caller, args[1] + 4, &format!("{a} has no {n}"))?;
            } else {
                write(caller, args[1], &[0]);
                let items = allocate(caller, &vec![0; 8 * n])?;
                for (i, item) in all[..n].iter().enumerate() {
                    write_text(caller, items + 8 * i as i32, item)?;
                }
                write(caller, args[1] + 4, &[items, n as i32]);
            }
        }
        _ => {}
    }
    Ok(())
}

fn call(mut caller: Context, name: &'static str, args: Vec<i32>) -> Result<i32> {
    assert!(!caller.data().subtask, "one call at a time");
    caller.data_mut().pending = Some((name, args));
    let state = match caller.data().plans[0] {
        Plan::AtOnce => {
            complete(&mut caller.as_context_mut())?;
            caller.data_mut().plans.remove(0);
            return Ok(RETURNED);
        }
        Plan::Later | Plan::CancelWaiting => STARTING,
        Plan::CancelStarted | Plan::CancelDone => STARTED,
    };
    let model = caller.data_mut();
    (model.subtask, model.done) = (true, false);
    Ok(SUBTASK << 4 | state)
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
        let state = match c.data().plans[0] {
            Plan::CancelWaiting => 3,
            Plan::CancelStarted => 4,
            _ => {
                complete(&mut c.as_context_mut())?;
                RETURNED
            }
        };
        c.data_mut().pending = None;
        c.data_mut().done = true;
        Ok(state)
    })?;
    linker.func_wrap("[export]$root", "[task-cancel]", |mut c: Context| {
        c.data_mut().cancelled = true
    })?;
    // The result is read when it is returned, since the export frees it afterwards.
    let jobs = "[export]demo:wait/jobs";
    for name in ["greet", "nested", "quick"] {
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

struct Run {
    texts: Vec<String>,
    /// How many blocks were in use at each wait, and at the end.
    waits: Vec<usize>,
    left: usize,
    cancelled: bool,
}

/// Runs an export, following one plan for each call it makes.
fn run(
    options: Options,
    name: &str,
    args: &[&[&str]],
    n: Option<i64>,
    plans: &[Plan],
) -> Result<Run> {
    let engine = Engine::default();
    let output = module(options);
    let start = output.heap_start;
    let module = Module::new(&engine, output.wasm)?;
    let mut store = Store::new(&engine, Model { plans: plans.to_vec(), ..Model::default() });
    let instance: Instance = linker(&engine)?.instantiate(&mut store, &module)?;
    let memory = instance.get_memory(&mut store, "memory").unwrap();
    let realloc: Allocate = instance.get_typed_func(&mut store, "cabi_realloc")?;
    store.data_mut().exports = Some((memory, realloc.clone()));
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
        waits.push(in_use(memory.data(&store), start).len());
        let event = match store.data().plans[0] {
            Plan::Later => {
                assert_eq!(callback.call(&mut store, (1, SUBTASK, STARTED))?, code);
                assert_eq!(in_use(memory.data(&store), start).len(), waits[waits.len() - 1]);
                complete(&mut store.as_context_mut())?;
                store.data_mut().plans.remove(0);
                (1, SUBTASK, RETURNED)
            }
            _ => (CANCELLED, 0, 0),
        };
        code = callback.call(&mut store, event)?;
    }
    let left = in_use(memory.data(&store), start).len();
    let model = store.into_data();
    assert!(!model.set && !model.subtask && !model.joined, "a handle is left");
    assert_ne!(model.cancelled, model.result.is_some());
    Ok(Run { texts: model.texts, waits, left, cancelled: model.cancelled })
}

const CHECKED: Options = Options { checked: true, fault: None };

#[test]
fn a_string_survives_waiting() -> Result<()> {
    for plan in PLANS {
        let run = run(CHECKED, "greet", &[&["bob"]], None, &[plan])?;
        assert_eq!(run.left, 0, "{plan:?}");
        // The frame, the name, the greeting and the key that was passed on.
        assert_eq!(run.waits, if plan == Plan::AtOnce { vec![] } else { vec![4] }, "{plan:?}");
        let is_done = [Plan::AtOnce, Plan::Later].contains(&plan);
        assert_eq!(run.cancelled, !is_done);
        let expected = ["hello bob, KEY-BOB and bob"];
        assert_eq!(run.texts, if is_done { &expected[..] } else { &[] }, "{plan:?}");
    }
    Ok(())
}

/// Every order of events for a function with three calls, and each way it can end.
#[test]
fn several_waits() -> Result<()> {
    let mut plans: Vec<Vec<Plan>> = vec![Vec::new()];
    let mut all = Vec::new();
    for _ in 0..3 {
        let longer = plans.iter().flat_map(|p| PLANS.map(|next| [&p[..], &[next]].concat()));
        let (going, ended): (Vec<_>, Vec<_>) =
            longer.partition(|p| [Plan::AtOnce, Plan::Later].contains(p.last().unwrap()));
        all.extend(ended);
        plans = going;
    }
    all.extend(plans);
    assert_eq!(all.len(), (1 + 2 + 4) * 3 + 8);
    let names: &[&str] = &["a", "b", "c"];
    for (n, expected) in [(1, &["a", "b", "A"][..]), (0, &["only <A>"]), (3, &["A has no 4"])] {
        for plans in &all {
            let run = run(CHECKED, "many", &[names], Some(n), plans)?;
            assert_eq!(run.left, 0, "{n} {plans:?}");
            assert_eq!(run.texts, if run.cancelled { &[] } else { expected }, "{n} {plans:?}");
        }
    }
    Ok(())
}

#[test]
fn a_call_can_be_an_operand() -> Result<()> {
    for plan in PLANS {
        let run = run(CHECKED, "nested", &[&["x"]], None, &[plan])?;
        assert_eq!(run.left, 0);
        assert_eq!(run.texts, if run.cancelled { vec![] } else { vec!["x1X2x3"] });
    }
    let quick = run(CHECKED, "quick", &[&["x"]], None, &[])?;
    assert_eq!((quick.left, quick.texts), (0, vec!["x".to_owned()]));
    Ok(())
}

/// A compiler that forgets what the frame holds is caught.
#[test]
fn leaks_are_found() -> Result<()> {
    let options = Options { checked: true, fault: Some(Fault::Leak) };
    let run = run(options, "greet", &[&["bob"]], None, &[Plan::CancelStarted])?;
    // The name and the greeting.
    assert_eq!(run.left, 2);
    Ok(())
}

#[test]
fn what_is_not_supported_yet() {
    let cases = [
        ("(defn helper [k] (source/fetch k))", "only the body of a function that implements"),
        (
            "(defn ^:export greet [k] (if (= k \"\") k (source/fetch k)))",
            "it can't be called in a branch or a loop",
        ),
        ("(defn ^:export greet [k] ((fn [k] (source/fetch k)) k))", "isn't supported here yet"),
        ("(defn ^:export greet [k] (let [f source/fetch] (f k)))", "so it can't be a value yet"),
        ("(def x (source/fetch \"\"))", "isn't supported here yet"),
        (
            "(defn ^:export quick [k] k) (defn ^:export greet [k] (quick k))",
            "the async export `quick` can't be called yet",
        ),
    ];
    for (text, message) in cases {
        let error =
            compile(&format!("(ns app (:require [\"demo:wait/source\" :as source]))\n{text}"));
        let error = error.err().expect(text);
        assert!(error.contains(message) && error.contains("--> app.abel:2:"), "{text}: {error}");
    }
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

fn encode(module: &mut Vec<u8>, world: &str) -> String {
    let mut resolve = Resolve::default();
    let package = resolve.push_source("wait.wit", WIT).unwrap();
    let id = resolve.select_world(&[package], Some(world)).unwrap();
    embed_component_metadata(module, &resolve, id, StringEncoding::UTF8).unwrap();
    let mut encoder = ComponentEncoder::default();
    let bytes = encoder.validate(true).module(module).unwrap().encode().unwrap();
    let text = wasmprinter::print_bytes(bytes).unwrap();
    // Name the component so that it can be nested in another one.
    text.replacen("(component", &format!("(component ${world}"), 1)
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

/// Races `greet`, whose import takes 20 ms, against a timer in real components. Returns
/// the outcome and how many blocks are left.
fn race(fault: Option<Fault>, ms: u32) -> Result<(u32, usize)> {
    let engine = Engine::default();
    let app = module(Options { checked: true, fault });
    let component = Component::new(&engine, composed(&app.wasm))?;
    let mut linker = ComponentLinker::<()>::new(&engine);
    let mut source = linker.instance("demo:wait/source")?;
    let wait = |ms: u32| sleep(Duration::from_millis(ms.into()));
    source.func_wrap_concurrent("fetch", move |_, (key,): (String,)| {
        Box::pin(async move {
            wait(20).await;
            Ok((key.to_uppercase(),))
        })
    })?;
    source.func_wrap_concurrent("pick", |_, (_, _, _): (String, Vec<String>, i64)| {
        Box::pin(async move { Ok((Ok::<Vec<String>, String>(Vec::new()),)) })
    })?;
    source.func_wrap_concurrent("pause", move |_, (ms,): (u32,)| {
        Box::pin(async move {
            wait(ms).await;
            Ok(())
        })
    })?;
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
