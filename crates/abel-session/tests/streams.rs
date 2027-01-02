//! Streams and futures that go from one component to another, both written in Abel.

use abel_compiler::emit::Options;
use abel_compiler::{Compiler, NoLoader};
use abel_session::{Error, Host, MacroHost, Session};
use abel_syntax::read_all;
use abel_wit::Packages;
use std::time::Duration;
use wasmtime::component::{Component, Linker};
use wasmtime::{Config, Engine, Result, Store, StoreLimitsBuilder};

const WIT: &str = include_str!("streams/streams.wit");
const SOURCE: &str = include_str!("streams/source.abel");
const APP: &str = include_str!("streams/app.abel");

fn build(world: &str, text: &str) -> std::result::Result<Vec<u8>, String> {
    let packages = Packages::parse(WIT, Some(world)).unwrap();
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(packages.clone()));
    compiler.macros = Box::new(MacroHost::new().unwrap());
    let built = compiler.load_file("app.abel", text).and_then(|_| packages.build(&compiler));
    match built {
        Ok(component) => Ok(component.bytes),
        Err(errors) => Err(Error::Compile(errors).render(&compiler.sources, false)),
    }
}

/// An app that is joined with the component that it imports from.
struct App {
    engine: Engine,
    component: Component,
}

impl App {
    fn new(source: &str, app: &str) -> Self {
        let engine = Engine::new(&Config::new()).unwrap();
        let mut host = Host::new(&engine);
        let part = |world, text| build(world, text).unwrap_or_else(|e| panic!("{e}"));
        host.add("source", &part("provider", source)).unwrap();
        let component = host.join(Some(&part("app", app))).unwrap();
        Self { engine, component }
    }

    /// Makes some calls in one instance, first alone and then all at once.
    fn run(&self, numbers: &[u32]) -> Result<Vec<String>> {
        let runtime = tokio::runtime::Builder::new_current_thread().enable_time().build()?;
        runtime.block_on(async {
            let mut store = Store::new(&self.engine, ());
            let instance =
                Linker::new(&self.engine).instantiate_async(&mut store, &self.component).await?;
            let run = instance.get_typed_func::<(u32,), (String,)>(&mut store, "run")?;
            let mut found = Vec::new();
            let limit = Duration::from_secs(20);
            for all in numbers.iter().map(std::slice::from_ref).chain([numbers]) {
                let calls = store.run_concurrent(async |a| {
                    let calls = all.iter().map(|n| run.call_concurrent(a, (*n,)));
                    futures::future::try_join_all(calls).await
                });
                let calls = tokio::time::timeout(limit, calls).await;
                let calls =
                    calls.map_err(|_| wasmtime::format_err!("{all:?} take too long"))???;
                found.extend(calls.into_iter().map(|(text,)| text));
            }
            Ok(found)
        })
    }
}

const EXPECTED: [&str; 24] = [
    "0 1 2 3 4 5 ",
    "0item 0;1item 1;2item 2;",
    "wait...",
    "0 1 2 3 (ok 4)",
    "12",
    "a, b false",
    "1a!;2b!;3c!;4d!;",
    "0 1 2 3 ",
    "trueHello you",
    "3",
    "0 1 2 ",
    "nothing",
    "(some (array 0))(some (array 1))14",
    "after 0 1 ",
    "false",
    "ignored",
    "true",
    "40200",
    "nowHello now",
    "in...Hello in...",
    "x5 y0 z9 3",
    "222",
    "3",
    "873",
];

#[test]
fn streams_between_components() {
    let app = App::new(SOURCE, APP);
    let mut failures = Vec::new();
    for (number, expected) in (0..).zip(EXPECTED) {
        match app.run(&[number]) {
            Ok(found) if found == [expected; 2] => {}
            Ok(found) => failures.push(format!("{number}: {found:?}, not {expected:?}")),
            Err(e) => failures.push(format!("{number}: {e:?}")),
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    let numbers: Vec<_> = (0..EXPECTED.len() as u32).collect();
    let expected: Vec<_> = EXPECTED.iter().chain(&EXPECTED).collect();
    assert_eq!(app.run(&numbers).unwrap().iter().collect::<Vec<_>>(), expected);
}

/// What isn't dropped would soon fill the memory that is allowed.
#[test]
fn streams_leave_nothing_behind() -> Result<()> {
    let app = App::new(SOURCE, APP);
    let runtime = tokio::runtime::Builder::new_current_thread().enable_time().build()?;
    runtime.block_on(async {
        // 13 keeps a future whose promise nobody fulfils.
        for number in (0..EXPECTED.len()).filter(|n| *n != 13) {
            let limits = StoreLimitsBuilder::new().memory_size(4 << 16).build();
            let mut store = Store::new(&app.engine, limits);
            store.limiter(|limits| limits);
            let instance =
                Linker::new(&app.engine).instantiate_async(&mut store, &app.component).await?;
            let run = instance.get_typed_func::<(u32,), (String,)>(&mut store, "run")?;
            for turn in 0..400 {
                let call =
                    store.run_concurrent(async |a| run.call_concurrent(a, (number as u32,)).await);
                let (text,) = call.await?.map_err(|e| e.context(format!("{number}, {turn}")))?;
                assert_eq!(text, EXPECTED[number], "{number}, call {turn}");
            }
        }
        Ok(())
    })
}

/// Exports of a program without a world, some of which can't wait.
#[test]
fn streams_in_inferred_worlds() {
    let packages = Packages::parse("package a:b;", None).unwrap();
    let build = |text: &str| {
        let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(packages.clone()));
        let built = compiler.load_file("app.abel", text).and_then(|_| packages.build(&compiler));
        built.map_err(|errors| Error::Compile(errors).render(&compiler.sources, false))
    };
    let text = "(ns app)
        (defrecord Item [^u32 id ^string name])
        (defn ^:export same ^(Reader u8) [^(Reader u8) bytes] bytes)
        (defn ^:export both [^(Option (Reader Item)) items ^(Future string) name]
          (tuple items name))
        (defn ^:export starts ^(~> (Result (Reader Item) string)) []
          (match (stream)
            (tuple writer reader)
              (do (spawn (write! writer (array (->Item 1 \"a\")))) (ok reader))))
        (defn ^:export beats ^(~> unit) [^(Reader unit) beats] (read! beats) unit)";
    let component = build(text).unwrap_or_else(|e| panic!("{e}"));
    let text = wasmprinter::print_bytes(component.bytes).unwrap();
    for part in ["(stream u8)", "(stream)", "(future string)"] {
        assert!(text.contains(part), "no {part}");
    }
    for (text, reason) in [
        ("(defn ^:export f [^(Writer u8) w] unit)", "the end that writes can't be passed"),
        ("(defn ^:export f [^(Promise u8) p] unit)", "the end that writes can't be passed"),
        ("(defn ^:export f [^(Buffer u8) b] unit)", "use `freeze` and pass the `Array`"),
    ] {
        let error = build(&format!("(ns app) {text}")).err().expect(text);
        assert!(error.contains(reason), "{error}");
    }
}

#[test]
fn streams_of_streams_arent_supported() {
    let wit =
        "package a:b; interface i { f: async func() -> list<stream<u8>>; } world w { import i; }";
    let packages = Packages::parse(wit, Some("w")).unwrap();
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(packages));
    let text = "(ns app (:require [\"a:b/i\" :as i])) (defn g [] (i/f))";
    let errors = compiler.load_file("app.abel", text).err().unwrap();
    assert!(
        errors[0].message.contains("streams or futures aren't supported"),
        "{}",
        errors[0].message
    );
}

/// A session with the component that `SOURCE` makes.
fn session() -> Session {
    let packages = Packages::parse(WIT, None).unwrap();
    let options = Options { checked: true, fault: None, names: false, naive: false };
    let mut session = Session::with_options(Box::new(NoLoader), packages, options).unwrap();
    session.host().add("source", &build("provider", SOURCE).unwrap()).unwrap();
    session.load_file("app.abel", APP).unwrap_or_else(|e| panic!("{}", show(&session, &e)));
    session
}

fn show(session: &Session, error: &Error) -> String {
    error.render(&session.compiler.sources, false)
}

fn eval(session: &mut Session, text: &str) -> std::result::Result<String, String> {
    let file = session.compiler.sources.add("prompt", text);
    let mut last = String::new();
    for form in read_all(file, text).unwrap() {
        match session.eval(&form) {
            Ok(found) => last = found.typed(),
            Err(error) => return Err(show(session, &error)),
        }
        session.check_memory().unwrap_or_else(|e| panic!("{text}: {e}"));
    }
    Ok(last)
}

#[test]
fn streams_in_a_session() {
    let mut session = session();
    let mut failures = Vec::new();
    for turn in 0..3 {
        for (number, expected) in EXPECTED.iter().enumerate() {
            let expected = Ok(format!("{expected:?} : string"));
            let found = eval(&mut session, &format!("(run {number})"));
            if found != expected {
                failures.push(format!("{number}, {turn}: {found:?}"));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

const REQUIRE: &str = "(ns user (:require [\"demo:streams/source\" :as s]))";

/// Forms, each with its result or a part of its error.
fn check_forms(session: &mut Session, forms: &[(&str, std::result::Result<&str, &str>)]) {
    for (form, expected) in forms {
        match (eval(session, form), expected) {
            (Ok(found), Ok(expected)) if *expected == found => {}
            (Err(error), Err(expected)) if error.contains(expected) => {}
            (found, _) => panic!("{form}: {found:?} instead of {expected:?}"),
        }
    }
}

/// Later forms read what earlier ones got.
#[test]
fn a_session_holds_streams() {
    let session = &mut session();
    check_forms(
        session,
        &[
            (REQUIRE, Ok("in user")),
            ("(def numbers (s/count-up 6))", Ok("numbers : (Reader u32)")),
            ("numbers", Ok("#<reader> : (Reader u32)")),
            ("(read! numbers)", Ok("(some (array 0)) : (Option (Array u32))")),
            ("(read! numbers 1)", Ok("(some (array 1)) : (Option (Array u32))")),
            ("(nth [1] 2)", Err("out of range")),
            ("(read! numbers 1)", Ok("(some (array 2)) : (Option (Array u32))")),
            ("(def items (s/items 2))", Ok("items : (Reader item)")),
            ("(read! items)", Ok("(some (array (s/->item 0 \"item 0\"))) : (Option (Array item))")),
            ("(def text (s/later \"soon\"))", Ok("text : (Future string)")),
            ("(await text)", Ok("\"soon...\" : string")),
            ("(await text)", Ok("\"soon...\" : string")),
            ("(read! items)", Ok("(some (array (s/->item 1 \"item 1\"))) : (Option (Array item))")),
            ("(read! items)", Ok("(none) : (Option (Array item))")),
            ("(read! numbers)", Ok("(some (array 3 4)) : (Option (Array u32))")),
            // The old stream is dropped.
            ("(def numbers (s/count-up 1))", Ok("numbers : (Reader u32)")),
            ("(read! numbers)", Ok("(some (array 0)) : (Option (Array u32))")),
            ("(read! numbers)", Ok("(none) : (Option (Array u32))")),
        ],
    );
}

/// A copy can't read what the original reads, and doesn't disturb it.
#[test]
fn copies_have_no_streams() {
    let session = &mut session();
    let make = [
        (REQUIRE, Ok("in user")),
        ("(def numbers (s/count-up 6))", Ok("numbers : (Reader u32)")),
        ("(read! numbers 1)", Ok("(some (array 0)) : (Option (Array u32))")),
        ("(def waits (spawn (await (s/never))))", Ok("waits : (Task string)")),
    ];
    check_forms(session, &make);
    let image = session.image();
    assert!(image.open().handles >= 1);
    assert_eq!(image.open().tasks, 1);
    let first = session.go_to(&image).unwrap();
    session.check_memory().unwrap();
    assert!(!session.has_tasks());
    let copy = [
        ("(read! numbers 1)", Err("is gone")),
        ("(def others (s/count-up 2))", Ok("others : (Reader u32)")),
        ("(read! others 1)", Ok("(some (array 0)) : (Option (Array u32))")),
    ];
    check_forms(session, &copy);
    let second = session.switch(first);
    assert!(session.has_tasks());
    check_forms(session, &[("(read! numbers 1)", Ok("(some (array 1)) : (Option (Array u32))"))]);
    session.switch(second);
    check_forms(session, &[("(read! others 1)", Ok("(some (array 1)) : (Option (Array u32))"))]);
    session.check_memory().unwrap();
}

/// A session that goes back can read on, but what was read since is gone.
#[test]
fn going_back_keeps_streams() {
    let session = &mut session();
    let make = [
        (REQUIRE, Ok("in user")),
        ("(def numbers (s/count-up 6))", Ok("numbers : (Reader u32)")),
        ("(def few (s/count-up 2))", Ok("few : (Reader u32)")),
        ("(def text (s/later \"x\"))", Ok("text : (Future string)")),
        ("(read! numbers 1)", Ok("(some (array 0)) : (Option (Array u32))")),
        // This one reads when the session goes back.
        ("(def waits (spawn (await (s/never))))", Ok("waits : (Task string)")),
    ];
    check_forms(session, &make);
    let image = session.image();
    let change = [
        ("(read! numbers 1)", Ok("(some (array 1)) : (Option (Array u32))")),
        ("(read! few)", Ok("(some (array 0)) : (Option (Array u32))")),
        ("(read! few)", Ok("(some (array 1)) : (Option (Array u32))")),
        ("(read! few)", Ok("(none) : (Option (Array u32))")),
        ("(await text)", Ok("\"x...\" : string")),
        ("(def more (s/count-up 9))", Ok("more : (Reader u32)")),
        ("(def reads (spawn (await (s/never))))", Ok("reads : (Task string)")),
    ];
    check_forms(session, &change);
    let (first, lost) = session.go_back(&image).unwrap();
    assert_eq!((lost.tasks, lost.handles), (1, 1));
    session.check_memory().unwrap();
    assert!(!session.has_tasks());
    // The session doesn't know any more that `few` has ended, but its component does.
    let after = [
        ("(read! few)", Ok("(none) : (Option (Array u32))")),
        ("(read! few)", Ok("(none) : (Option (Array u32))")),
        ("(read! numbers 1)", Ok("(some (array 2)) : (Option (Array u32))")),
        ("(await text)", Err("the other end of this stream or future is gone")),
        ("(def more (s/count-up 1))", Ok("more : (Reader u32)")),
        ("(read! more)", Ok("(some (array 0)) : (Option (Array u32))")),
    ];
    check_forms(session, &after);
    assert_eq!(session.take_restarts(), []);
    session.switch(first);
    let restarts = session.take_restarts();
    assert_eq!((restarts.len(), restarts[0].streams, restarts[0].tasks), (1, 3, 2), "{restarts:?}");
    check_forms(session, &[("(read! numbers 1)", Err("is gone"))]);
    assert!(!session.has_tasks());
}

/// Tasks read while no form is evaluated.
#[test]
fn tasks_read_between_forms() {
    let session = &mut session();
    check_forms(
        session,
        &[
            ("(ns user (:require [\"demo:streams/source\" :as s] [app :as app]))", Ok("in user")),
            ("(def t (spawn (app/all (s/count-up 50) \"\")))", Ok("t : (Task string)")),
            ("(def u (spawn (await (s/never))))", Ok("u : (Task string)")),
        ],
    );
    static ENOUGH: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
    let interrupter = session.interrupter();
    let stop = std::thread::spawn(move || {
        std::thread::sleep(Duration::from_millis(500));
        ENOUGH.store(true, std::sync::atomic::Ordering::SeqCst);
        interrupter.wake();
    });
    session.run_tasks(&ENOUGH);
    stop.join().unwrap();
    session.check_memory().unwrap();
    let all: String = (0..50).map(|n| format!("{n} ")).collect();
    check_forms(session, &[("(join t)", Ok(&format!("{all:?} : string")))]);
    assert!(session.has_tasks());
    session.cancel_tasks();
    session.check_memory().unwrap();
}

/// A failure closes what it was working on, and leaves the rest.
#[test]
fn failures_close_streams() {
    let session = &mut session();
    check_forms(
        session,
        &[
            (REQUIRE, Ok("in user")),
            ("(def numbers (s/count-up 6))", Ok("numbers : (Reader u32)")),
            ("(let [r (s/count-up 3)] (read! r) (nth [1] 2) (read! r) 1)", Err("out of range")),
            ("(do (s/later \"x\") (s/items 5) (nth [1] 2))", Err("out of range")),
            // A task waits for a stream when the form fails.
            ("(def t (spawn (await (s/never))))", Ok("t : (Task string)")),
            ("(do (read! numbers) (nth [1] 2))", Err("out of range")),
            ("(read! numbers)", Ok("(some (array 1 2)) : (Option (Array u32))")),
            // This also ends the tasks.
            (
                "(select [a (await (s/never))] 1 [b (do (read! numbers) (nth [1] 2))] b)",
                // The task that failed tells why.
                Err("cancelled"),
            ),
            ("(read! numbers)", Ok("(some (array 5)) : (Option (Array u32))")),
            ("(do (cancel t) (try-join t))", Ok("(none) : (Option string)")),
        ],
    );
    session.cancel_tasks();
    session.check_memory().unwrap();
    assert!(session.take_task_failures().len() <= 1);
    // Without the components, a stream can't go on, but new ones can.
    check_forms(session, &[("(def numbers (s/count-up 6))", Ok("numbers : (Reader u32)"))]);
    let source = build("provider", SOURCE).unwrap();
    session.host().add("source", &source).unwrap();
    check_forms(
        session,
        &[
            ("(def more (s/count-up 2))", Ok("more : (Reader u32)")),
            ("(read! numbers)", Err("the other end of this stream or future is gone")),
            ("(read! more)", Ok("(some (array 0)) : (Option (Array u32))")),
            ("(def numbers 1)", Ok("numbers : s64")),
            ("(read! more)", Ok("(some (array 1)) : (Option (Array u32))")),
        ],
    );
}

/// A form that waits for a stream can be interrupted.
#[test]
fn interrupts_end_reads() {
    let mut session = session();
    let interrupter = session.interrupter();
    check_forms(&mut session, &[(REQUIRE, Ok("in user"))]);
    for form in [
        "(await (s/never))",
        "(match (stream) (tuple ^(Writer u32) w r)
           (let [sum (spawn (s/sum-all r))] (write! w (array 1)) (join sum) (write! w (array 1))))",
        "(match (stream) (tuple ^(Writer u32) w r)
           (let [same (s/pass r)] (write! w (array 1)) (read! same) 1))",
    ] {
        let interrupter = interrupter.clone();
        let stop = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(300));
            interrupter.interrupt();
        });
        let error = eval(&mut session, form).unwrap_err();
        assert_eq!(error, "error: interrupted\n", "{form}");
        stop.join().unwrap();
    }
    check_forms(&mut session, &[("(await (s/later \"a\"))", Ok("\"a...\" : string"))]);
}

/// Prints how fast a session writes and reads.
#[test]
#[ignore = "a measurement"]
fn throughput() {
    const WIT: &str = "package demo:bytes;
interface echo { pass: async func(data: stream<u8>) -> stream<u8>; }
world provider { export echo; }
world app { import echo; }";
    let packages = Packages::parse(WIT, Some("provider")).unwrap();
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(packages.clone()));
    let text = "(ns echo (:require [\"demo:bytes/echo\" :as e])) (defn ^:export pass [data] data)";
    compiler.load_file("echo.abel", text).unwrap();
    let echo = packages.build(&compiler).unwrap().bytes;
    let packages = Packages::parse(WIT, Some("app")).unwrap();
    let mut session = Session::new(Box::new(NoLoader), packages).unwrap();
    session.host().add("echo", &echo).unwrap();
    eval(&mut session, "(ns user (:require [\"demo:bytes/echo\" :as e]))").unwrap();
    eval(
        &mut session,
        "(def block (bytes (reduce str \"\" (map (fn [i] \"x\") (range 0 65536)))))",
    )
    .unwrap();
    let form = "(match (stream) (tuple w r)
      (let [same (e/pass r)]
        (spawn (loop [i 0] (when (< i 160) (write! w block) (recur (inc i)))) (close! w))
        (loop [n 0] (match (read! same) (some all) (recur (+ n (count all))) (none) n))))";
    let start = std::time::Instant::now();
    assert_eq!(eval(&mut session, form).unwrap(), "10485760 : s64");
    let time = start.elapsed().as_secs_f64();
    println!("{:.1} MB/s", 10.485760 / time);
}

/// The host's own streams, from a function that isn't async.
#[test]
fn a_session_uses_the_hosts_streams() {
    const HOST: &str = "package demo:host;
interface pipes {
  read-via-stream: func() -> tuple<stream<u8>, future<result<_, string>>>;
  write-via-stream: func(data: stream<u8>) -> future<result<_, string>>;
}
world app { import pipes; }";
    use std::sync::{Arc, Mutex};
    use wasmtime::component::{FutureReader, StreamReader};
    type Outcome = std::result::Result<(), String>;
    let packages = Packages::parse(HOST, None).unwrap();
    let options = Options { checked: true, fault: None, names: false, naive: false };
    let mut session = Session::with_options(Box::new(NoLoader), packages, options).unwrap();
    let written = Arc::new(Mutex::new(Vec::new()));
    let known = written.clone();
    let mut pipes = session.host().linker.instance("demo:host/pipes").unwrap();
    pipes
        .func_wrap("read-via-stream", |mut store, (): ()| {
            let data = StreamReader::new(&mut store, b"hello".to_vec())?;
            let done =
                FutureReader::new(&mut store, async { Ok::<Outcome, wasmtime::Error>(Ok(())) })?;
            Ok(((data, done),))
        })
        .unwrap();
    pipes
        .func_wrap("write-via-stream", move |mut store, (data,): (StreamReader<u8>,)| {
            data.pipe(&mut store, Collect(known.clone()))?;
            let done = async { Ok::<Outcome, wasmtime::Error>(Err("full".to_owned())) };
            Ok((FutureReader::new(&mut store, done)?,))
        })
        .unwrap();
    check_forms(
        &mut session,
        &[
            ("(ns user (:require [\"demo:host/pipes\" :as p]))", Ok("in user")),
            (
                "(def in (p/read-via-stream))",
                Ok("in : (Tuple (Reader u8) (Future (Result unit string)))"),
            ),
            (
                "(match in (tuple data done) (tuple (read! data) (read! data) (await done)))",
                Ok("(tuple (some (array 104 101 108 108 111)) (none) (ok unit)) : \
                    (Tuple (Option (Array u8)) (Option (Array u8)) (Result unit string))"),
            ),
            (
                "(match (stream) (tuple w r)
                   (let [done (p/write-via-stream r)]
                     (write! w (array 1 2 3)) (write! w (array 4)) (close! w) (await done)))",
                Ok("(err \"full\") : (Result unit string)"),
            ),
        ],
    );
    assert_eq!(*written.lock().unwrap(), [1, 2, 3, 4]);
}

/// Keeps what is written to a stream.
struct Collect(std::sync::Arc<std::sync::Mutex<Vec<u8>>>);

impl<D> wasmtime::component::StreamConsumer<D> for Collect {
    type Item = u8;

    fn poll_consume(
        self: std::pin::Pin<&mut Self>,
        _: &mut std::task::Context<'_>,
        store: wasmtime::StoreContextMut<D>,
        mut source: wasmtime::component::Source<'_, u8>,
        _: bool,
    ) -> std::task::Poll<Result<wasmtime::component::StreamResult>> {
        let mut items = Vec::with_capacity(64);
        source.read(store, &mut items)?;
        self.0.lock().unwrap().extend(items);
        std::task::Poll::Ready(Ok(wasmtime::component::StreamResult::Completed))
    }
}
