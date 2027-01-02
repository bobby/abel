//! Resources of a component that is written in Rust, or of the host.

use abel_compiler::emit::Options;
use abel_compiler::{Compiler, NoLoader};
use abel_session::{Error, Host, MacroHost, Restart, Session};
use abel_syntax::read_all;
use abel_wit::Packages;
use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicU32, Ordering::SeqCst};
use std::sync::{Arc, LazyLock};
use std::time::Duration;
use wasmtime::component::{FutureReader, Linker, Resource, ResourceType};
use wasmtime::{Engine, ResourceLimiter, Store, StoreContextMut};
use wit_component::ComponentEncoder;

const WIT: &str = include_str!("../../../tests/components/things/wit/things.wit");
const APP: &str = include_str!("resources/app.abel");
const LENDER: &str = include_str!("resources/lender.abel");

const COUNTING: &str = include_str!("../../../tests/components/counting/wit/counting.wit");
const COUNTERS: &str = include_str!("resources/counters.abel");

static THINGS: LazyLock<Vec<u8>> = LazyLock::new(|| rust("things"));

/// Builds one of the components in Rust.
fn rust(name: &str) -> Vec<u8> {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/components");
    let target = directory.join("../../target/components");
    let status = Command::new(env!("CARGO"))
        .args(["build", "--quiet", "--release", "--locked", "--target", "wasm32-unknown-unknown"])
        .current_dir(directory.join(name))
        .env("CARGO_TARGET_DIR", &target)
        .env_remove("RUSTFLAGS")
        .status()
        .unwrap();
    assert!(status.success(), "try `rustup target add wasm32-unknown-unknown`");
    let module = target.join(format!("wasm32-unknown-unknown/release/{name}.wasm"));
    let module = std::fs::read(module).unwrap();
    ComponentEncoder::default().validate(true).module(&module).unwrap().encode().unwrap()
}

fn build(world: &str, text: &str) -> Result<Vec<u8>, String> {
    build_with(WIT, world, text)
}

fn build_with(wit: &str, world: &str, text: &str) -> Result<Vec<u8>, String> {
    let packages = Packages::parse(wit, Some(world)).unwrap();
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(packages.clone()));
    compiler.macros = Box::new(MacroHost::new().unwrap());
    let built = compiler.load_file("app.abel", text).and_then(|_| packages.build(&compiler));
    match built {
        Ok(component) => Ok(component.bytes),
        Err(errors) => Err(Error::Compile(errors).render(&compiler.sources, false)),
    }
}

const EXPECTED: [&str; 45] = [
    "a",
    "1b0",
    "2a+ab0",
    "le+ft",
    "nothing to split",
    "x",
    "yx",
    "nothing",
    "the x x",
    "a b c d i e f g h0",
    "a b d i 70",
    "abbaaa0",
    "late",
    "eaten",
    "p",
    "no name",
    "ignored",
    "sent",
    "unwanted",
    "s ok",
    "shared1shared0",
    "ss0",
    "ssss0",
    "lx",
    "20",
    "truefalse#<item>",
    "aaaaa00",
    "none0",
    "at oncea",
    "at once",
    "ab0",
    "none y c m d 20",
    "back",
    "none0",
    "33abc0",
    "ab0",
    "anote 0b-",
    "anonec0",
    "ab20",
    "abc0",
    "a",
    "abc0",
    "abfalse0",
    "00",
    "aaaaaabb0",
];

#[test]
fn resources_between_components() {
    let engine = Engine::default();
    let mut host = Host::new(&engine);
    host.add("things", &THINGS).unwrap();
    let component = host.join(Some(&build("app", APP).unwrap_or_else(|e| panic!("{e}")))).unwrap();
    let runtime = tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap();
    runtime.block_on(async {
        let mut failures = Vec::new();
        for (number, expected) in (0..).zip(EXPECTED) {
            let mut store = Store::new(&engine, ());
            let instance =
                Linker::new(&engine).instantiate_async(&mut store, &component).await.unwrap();
            let run =
                instance.get_typed_func::<(u32,), (String,)>(&mut store, "run-async").unwrap();
            // The second call of each finds what the first left behind.
            for (n, expected) in [(number, expected), (number, expected), (100, "0")] {
                let call = store.run_concurrent(async |a| run.call_concurrent(a, (n,)).await);
                match tokio::time::timeout(Duration::from_secs(20), call).await {
                    Ok(Ok(Ok((found,)))) if found == expected => {}
                    found => {
                        failures.push(format!("{number}, {n}: {found:?}, not {expected:?}"));
                        break;
                    }
                }
            }
        }
        assert!(failures.is_empty(), "{}", failures.join("\n"));
    });
}

/// Counts how often a memory grows.
#[derive(Default)]
struct Growth(u32);

impl ResourceLimiter for Growth {
    fn memory_growing(&mut self, _: usize, _: usize, _: Option<usize>) -> wasmtime::Result<bool> {
        self.0 += 1;
        Ok(true)
    }

    fn table_growing(&mut self, _: usize, _: usize, _: Option<usize>) -> wasmtime::Result<bool> {
        Ok(true)
    }
}

/// Blocks that aren't freed would need more and more memory.
#[test]
fn resources_leave_no_memory_behind() {
    let engine = Engine::default();
    let mut host = Host::new(&engine);
    host.add("things", &THINGS).unwrap();
    let component = host.join(Some(&build("app", APP).unwrap_or_else(|e| panic!("{e}")))).unwrap();
    let grown = |number: usize| {
        let runtime = tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap();
        runtime.block_on(async {
            let mut store = Store::new(&engine, Growth::default());
            store.limiter(|growth| growth);
            let instance =
                Linker::new(&engine).instantiate_async(&mut store, &component).await.unwrap();
            let run =
                instance.get_typed_func::<(u32,), (String,)>(&mut store, "run-async").unwrap();
            let mut before = 0;
            for turn in 0..8000 {
                if turn == 300 {
                    before = store.data().0;
                }
                let args = (number as u32,);
                let call = store.run_concurrent(async |a| run.call_concurrent(a, args).await);
                assert_eq!(call.await.unwrap().unwrap().0, EXPECTED[number], "{number}");
            }
            store.data().0 - before
        })
    };
    std::thread::scope(|scope| {
        let threads: Vec<_> = (0..4)
            .map(|part| {
                let grown = &grown;
                scope.spawn(move || {
                    let numbers = (part..EXPECTED.len()).step_by(4);
                    numbers.map(|number| (number, grown(number))).collect::<Vec<_>>()
                })
            })
            .collect();
        let all = threads.into_iter().flat_map(|thread| thread.join().unwrap());
        let failures: Vec<_> = all.filter(|(_, count)| *count > 0).collect();
        assert!(failures.is_empty(), "case and how often memory grew: {failures:?}");
    });
}

fn session() -> Session {
    let packages = Packages::parse(WIT, None).unwrap();
    let options = Options { checked: true, fault: None, names: false, naive: false };
    let mut session = Session::with_options(Box::new(NoLoader), packages, options).unwrap();
    session.host().add("things", &THINGS).unwrap();
    session
}

fn show(session: &Session, error: &Error) -> String {
    error.render(&session.compiler.sources, false)
}

fn eval(session: &mut Session, text: &str) -> Result<String, String> {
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
fn resources_in_a_session() {
    let mut session = session();
    session.load_file("app.abel", APP).unwrap_or_else(|e| panic!("{}", show(&session, &e)));
    let mut failures = Vec::new();
    for turn in 0..2 {
        for (number, expected) in EXPECTED.iter().enumerate() {
            let mut run = |number, expected: &str| {
                let expected = Ok(format!("{expected:?} : string"));
                let found = eval(&mut session, &format!("(run-async {number})"));
                (found != expected).then(|| format!("{number}, {turn}: {found:?}"))
            };
            failures.extend(run(number, expected));
            // What nobody took from a future comes back a little later.
            if run(100, "0").is_some() {
                failures.extend(run(11, EXPECTED[11]));
                failures.extend(run(100, "0"));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

const REQUIRE: &str = "(ns user (:require [\"demo:things/things\" :as t]
                                         [\"demo:things/many\" :as m]
                                         [\"demo:things/unsupported\" :as u]))";

/// Forms, each with its result or a part of its error.
fn check_forms(session: &mut Session, forms: &[(&str, Result<&str, &str>)]) {
    for (form, expected) in forms {
        match (eval(session, form), expected) {
            (Ok(found), Ok(expected)) if *expected == found => {}
            (Err(error), Err(expected)) if error.contains(expected) => {}
            (found, _) => panic!("{form}: {found:?} instead of {expected:?}"),
        }
    }
}

#[test]
fn a_session_holds_resources() {
    let session = &mut session();
    check_forms(
        session,
        &[
            (REQUIRE, Ok("in user")),
            ("(def a (t/->item \"a\"))", Ok("a : item")),
            ("a", Ok("#<t/item> : item")),
            ("(pr-str a)", Ok("\"#<item>\" : string")),
            ("(t/item.name a)", Ok("\"a\" : string")),
            ("(t/item.rename a \"b\")", Ok("unit : unit")),
            ("(t/item.wait a a)", Ok("\"bb\" : string")),
            ("(t/count)", Ok("1 : u32")),
            ("[(= a a) (= a (t/->item \"b\"))]", Ok("[true false] : (Vec bool)")),
            ("(t/consume a)", Err("`a` can't be given away")),
            // It goes when its name gets another value.
            ("(def a (t/->item \"c\"))", Ok("a : item")),
            ("(t/count)", Ok("1 : u32")),
            ("(def l (t/add-label (t/->item \"x\")))", Ok("l : labelled")),
            ("l", Ok("(t/->labelled \"the x\" #<t/item>) : labelled")),
            ("(def s (share (t/->item \"s\")))", Ok("s : (Shared item)")),
            ("s", Ok("#<shared> : (Shared item)")),
            ("(def u [s s])", Ok("u : (Vec (Shared item))")),
            ("(def s 1)", Ok("s : s64")),
            ("(t/item.name @(nth u 1))", Ok("\"s\" : string")),
            ("(t/count)", Ok("3 : u32")),
            ("(def u 1)", Ok("u : s64")),
            ("(t/count)", Ok("2 : u32")),
            ("(def all (m/make (array \"x\" \"y\")))", Ok("all : (Array (Shared item))")),
            ("(t/count)", Ok("4 : u32")),
            ("(m/names all)", Ok("(array \"x\" \"y\") : (Array string)")),
            ("(t/item.name @(nth all 0))", Err("this resource was given to another component")),
            ("(m/names all)", Err("this resource was given to another component")),
            ("(t/count)", Ok("2 : u32")),
            // Other mistakes leave everything as it was.
            ("(let [b (t/->item \"b\")] (nth [1] 2) (t/item.name b))", Err("out of range")),
            ("(t/count)", Ok("2 : u32")),
        ],
    );
}

#[test]
fn mistakes_with_resources() {
    let session = &mut session();
    let away = "is used after it was given away";
    check_forms(
        session,
        &[
            (REQUIRE, Ok("in user")),
            ("(defn f [^t/item a] (t/consume a) (t/item.name a))", Err(away)),
            ("(defn f [^t/item a] (t/item.join a a))", Err(away)),
            ("(defn f [^t/item a] [a])", Err("t/item")),
            (
                "(defn f [^(Shared t/item) s] (t/consume @s))",
                Err("a shared value can't be given away"),
            ),
            (
                "(defn f [^(Shared t/item) s] (let [a @s] (t/consume a)))",
                Err("a shared value can't be given away"),
            ),
            ("(defn f [^(Shared t/item) s] (fn [] @s))", Err("a shared value can't be given away")),
            ("(let [a (t/->item \"a\") s (share a)] (t/item.name a))", Err(away)),
            ("(u/all)", Err("lists and streams of records or variants with resources")),
            ("(u/each 1)", Err("lists, streams and futures of streams or futures")),
            ("(u/later)", Err("streams and futures of lists with resources")),
            ("(u/look (none))", Err("`borrow` types inside of others")),
            // `@` still works for atoms, also where the type is found later.
            ("(defn g [a] (+ 1 @a))", Ok("g : (Fn [(Atom a)] a), where a is a number")),
        ],
    );
    // Components can't be given what is shared.
    let packages = Packages::parse(WIT, None).unwrap();
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(packages.clone()));
    let text = "(ns app (:require [\"demo:things/things\" :as t]))
        (defn ^:export f [^(Shared t/item) s] unit)";
    let built = compiler.load_file("app.abel", text).and_then(|_| packages.build(&compiler));
    let error = Error::Compile(built.err().unwrap()).render(&compiler.sources, false);
    assert!(error.contains("shared values can't be passed"), "{error}");
}

/// A program without a world says which resources it only borrows.
#[test]
fn inferred_worlds_with_resources() {
    let packages = Packages::parse(WIT, None).unwrap();
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(packages.clone()));
    let text = "(ns app (:require [\"demo:things/things\" :as t]))
        (defn ^:export look [^t/item item] (t/item.name item))
        (defn ^:export pass ^t/item [^t/item item] item)
        (defn ^:export pair [^t/item a ^t/item b] (tuple a (t/item.name b)))
        (defn ^:export all [^t/item a] (array (tuple (share a) 1)))";
    let built = compiler.load_file("app.abel", text).and_then(|_| packages.build(&compiler));
    let built = built.unwrap_or_else(|e| {
        panic!("{}", Error::Compile(e).render(&compiler.sources, false));
    });
    let text = wasmprinter::print_bytes(built.bytes).unwrap();
    assert!(text.contains("(borrow "), "{text}");
}

/// A component whose exports have resources of another one, called from a session.
#[test]
fn exports_with_resources() {
    let session = &mut session();
    let lender = build("lender", LENDER).unwrap_or_else(|e| panic!("{e}"));
    session.host().add("lender", &lender).unwrap();
    let require =
        "(ns user (:require [\"demo:things/things\" :as t] [\"demo:things/lending\" :as l]))";
    check_forms(
        session,
        &[
            (require, Ok("in user")),
            ("(def a (t/->item \"a\"))", Ok("a : item")),
            ("(l/look a)", Ok("\"look a\" : string")),
            ("(l/look-later a)", Ok("\"later aa\" : string")),
            ("(def b (l/pass (t/->item \"b\")))", Ok("b : item")),
            ("(t/item.name b)", Ok("\"b\" : string")),
            (
                "(match (l/swap (tuple (t/->item \"c\") (t/->item \"d\")))
                   (tuple d c) (str (t/item.name d) (t/item.name c)))",
                Ok("\"dc\" : string"),
            ),
            ("(t/item.name (await (l/later (t/->item \"e\"))))", Ok("\"e\" : string")),
            ("(def f (l/later (t/->item \"f\")))", Ok("f : (Future item)")),
            ("(t/item.name (await f))", Err("`f` can't be given away")),
            ("(def f 1)", Ok("f : s64")),
            ("(t/item.wait b a)", Ok("\"ba\" : string")),
            ("(t/count)", Ok("2 : u32")),
        ],
    );
    for (function, reason) in [
        ("look [item] (t/item.name (t/item.join item item))", "`item` can't be given away"),
        ("look [item] (let [s (share item)] (t/item.name @s))", "`item` can't be given away"),
    ] {
        let start = LENDER.find("look [").unwrap();
        let end = start + LENDER[start..].find('\n').unwrap();
        let text = format!("{}{function}){}", &LENDER[..start], &LENDER[end..]);
        let error = build("lender", &text).unwrap_err();
        assert!(error.contains(reason) && error.contains("only lends it"), "{error}");
    }
}

const COUNTED: [&str; 11] = [
    "6",
    "2 1",
    "6 6",
    "12 not a number: x",
    "3 2",
    "7",
    "8 [4, 3, 2, 1] 0",
    "2 1",
    "8 0",
    "Some(9) true",
    "5 3",
];

/// A component in Rust makes, uses and drops resources of a program in Abel.
#[test]
fn resources_of_a_program() {
    let engine = Engine::default();
    let mut host = Host::new(&engine);
    let program = build_with(COUNTING, "program", COUNTERS).unwrap_or_else(|e| panic!("{e}"));
    host.add("program", &program).unwrap();
    let component = host.join(Some(&rust("counting"))).unwrap();
    let runtime = tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap();
    runtime.block_on(async {
        let mut failures = Vec::new();
        for (number, expected) in (0..).zip(COUNTED) {
            let mut store = Store::new(&engine, Growth::default());
            store.limiter(|growth| growth);
            let instance =
                Linker::new(&engine).instantiate_async(&mut store, &component).await.unwrap();
            let run = instance.get_typed_func::<(u32,), (String,)>(&mut store, "run").unwrap();
            let mut before = 0;
            for turn in 0..8000 {
                if turn == 300 {
                    before = store.data().0;
                }
                let call = store.run_concurrent(async |a| run.call_concurrent(a, (number,)).await);
                match tokio::time::timeout(Duration::from_secs(20), call).await {
                    Ok(Ok(Ok((found,)))) if found == expected => {}
                    found => {
                        failures.push(format!("{number}, {turn}: {found:?}, not {expected:?}"));
                        break;
                    }
                }
            }
            if store.data().0 > before {
                failures.push(format!("{number}: values were left behind"));
            }
        }
        assert!(failures.is_empty(), "{}", failures.join("\n"));
    });
}

/// In a session, they are ordinary values.
#[test]
fn resources_of_a_program_in_a_session() {
    let packages = Packages::parse(COUNTING, Some("program")).unwrap();
    let options = Options { checked: true, fault: None, names: false, naive: false };
    let session = &mut Session::with_options(Box::new(NoLoader), packages, options).unwrap();
    session.load_file("app.abel", COUNTERS).unwrap_or_else(|e| panic!("{}", show(session, &e)));
    check_forms(
        session,
        &[
            ("(def a (->counter 1))", Ok("a : Counter")),
            ("(counter.add a 2)", Ok("unit : unit")),
            ("(counter.get a)", Ok("3 : s64")),
            ("(def b (counter.merge a (->counter 1)))", Ok("b : Counter")),
            (
                "(match (swap (tuple a b)) (tuple b a) (tuple (counter.get b) (counter.get a)))",
                Ok("(tuple 4 3) : (Tuple s64 s64)"),
            ),
            ("(map counter.get (reverse-all (array a b)))", Ok("[4 3] : (Vec s64)")),
            (
                "(defn ^:export counter.get [self] (* 2 @(:value self)))",
                Ok("counter.get : (Fn [Counter] s64)"),
            ),
            ("(counter.get a)", Ok("6 : s64")),
            ("(defn ^:export counter.get [self] 1.5)", Err("s64")),
            ("(defn ^:export counter.nothing [self] 1)", Err("doesn't export")),
        ],
    );
}

#[test]
fn mistakes_with_exported_resources() {
    const WRONG: &str = "package demo:wrong;
        interface a {
          resource thing { get: func() -> u32; }
          record holder { thing: thing }
          hold: func(holder: holder);
          all: func(things: stream<thing>);
        }
        interface b { resource thing; }
        interface c { resource one { get: func() -> u32; } }
        world w { export a; export b; export c; }
        world none { export f: func(); }";
    let one = "(defrecord ^:export One [^u32 n]) (defn ^:export one.get [one] (:n one))";
    let failures: Vec<_> = [
        (
            "w",
            "(defrecord ^:export Thing [])",
            "several exported interfaces have a resource `thing`",
        ),
        ("w", "(defrecord ^:export Other [])", "doesn't export a resource `other`"),
        ("none", "(defrecord ^:export Other [])", "it exports no resources"),
        ("w", "(defn ^:export one.get [one] 1)", "nothing implements the resource `one`"),
        ("w", "(defrecord ^:export One [^a n])", "a type with variables can't be exported"),
        ("w", "(defrecord ^:export One [^(Future u8) n])", "because it has one owner"),
        (
            "w",
            "(defrecord ^:export One []) (defrecord ^{:export \"demo:wrong/c#one\"} Two [])",
            "`one` is exported twice",
        ),
        ("w", "(def ^:export one 1)", "only functions and types can be exported"),
        ("w", "(defn ^:export hold [holder] unit)", "records and variants with exported resources"),
        ("w", "(defn ^:export all [things] unit)", "streams and futures of exported resources"),
        ("w", one, "nothing implements the resource `demo:wrong/a#thing`"),
        (
            "w",
            "(defrecord ^:export One [^u32 n]) (defn ^:export one.get [one] (:m one))",
            "has no field `:m`",
        ),
    ]
    .into_iter()
    .filter_map(|(world, text, expected)| {
        let found = build_with(WRONG, world, &format!("(ns app)\n{text}"));
        let is_right = found.as_ref().is_err_and(|error| error.contains(expected));
        (!is_right).then(|| format!("{text}: {:?}", found.map(|_| "it was built")))
    })
    .collect();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    let unmarked = COUNTERS.replace("(defrecord ^:export", "(defrecord");
    let error = build_with(COUNTING, "program", &unmarked).unwrap_err();
    assert_eq!(error.matches("error:").count(), 1, "{error}");
}

/// When a component fails, all of them start again, and what they gave is gone.
#[test]
fn failures_lose_resources() {
    let session = &mut session();
    check_forms(
        session,
        &[
            (REQUIRE, Ok("in user")),
            ("(def a (t/->item \"a\"))", Ok("a : item")),
            ("(def s (share (t/->item \"s\")))", Ok("s : (Shared item)")),
            ("(t/fail a)", Err("")),
            ("(t/item.name a)", Err("this resource is gone")),
            ("(t/item.name @s)", Err("this resource is gone")),
            ("(t/item.wait @s a)", Err("this resource is gone")),
            ("a", Ok("#<t/item> : item")),
            ("(t/count)", Ok("0 : u32")),
            ("(def a (t/->item \"b\"))", Ok("a : item")),
            ("(t/item.name a)", Ok("\"b\" : string")),
            ("(def s 1)", Ok("s : s64")),
            ("(t/count)", Ok("1 : u32")),
        ],
    );
    let module = Some("demo:things/things@1.0.0".to_owned());
    let lost = Restart { module, resources: 2, ..Restart::default() };
    assert_eq!(session.take_restarts(), [lost]);
}

/// Files of the host, and how many it has dropped.
fn add_files(session: &mut Session) -> Arc<AtomicU32> {
    struct File;
    let dropped = Arc::new(AtomicU32::new(0));
    let count = dropped.clone();
    let mut files = session.host().linker.instance("demo:things/files@1.0.0").unwrap();
    let ty = ResourceType::host::<File>();
    let drop = move |_: StoreContextMut<'_, abel_session::wasi::Wasi>, _| {
        count.fetch_add(1, SeqCst);
        Ok(())
    };
    files.resource("file", ty, drop).unwrap();
    let make = |name: &str| Resource::<File>::new_own(name.len() as u32);
    files.func_wrap("[constructor]file", move |_, (name,): (String,)| Ok((make(&name),))).unwrap();
    let size = |_: StoreContextMut<'_, abel_session::wasi::Wasi>, (file,): (Resource<File>,)| {
        Ok((u64::from(file.rep()),))
    };
    files.func_wrap("[method]file.size", size).unwrap();
    files
        .func_wrap_concurrent("[method]file.read", |_, (file, n): (Resource<File>, u32)| {
            Box::pin(async move {
                tokio::time::sleep(Duration::from_millis(1)).await;
                Ok(("x".repeat(file.rep().min(n) as usize),))
            })
        })
        .unwrap();
    files
        .func_wrap_concurrent("[static]file.open", move |_, (name,): (String,)| {
            Box::pin(async move {
                tokio::time::sleep(Duration::from_millis(1)).await;
                Ok((if name.is_empty() { Err("no name".to_owned()) } else { Ok(make(&name)) },))
            })
        })
        .unwrap();
    let same =
        |_: StoreContextMut<'_, abel_session::wasi::Wasi>,
         (a, b): (Resource<File>, Resource<File>)| { Ok((a.rep() == b.rep(),)) };
    files.func_wrap("same", same).unwrap();
    let count = dropped.clone();
    files
        .func_wrap("close", move |_, (file,): (Resource<File>,)| {
            // What the host takes over isn't dropped by itself.
            count.fetch_add(1, SeqCst);
            Ok((format!("closed {}", file.rep()),))
        })
        .unwrap();
    files
        .func_wrap_concurrent("open-later", move |accessor, (name,): (String,)| {
            Box::pin(async move {
                accessor.with(|store| {
                    let value = async move { wasmtime::error::Ok(make(&name)) };
                    Ok((FutureReader::new(store, value)?,))
                })
            })
        })
        .unwrap();
    dropped
}

/// WASI's resources are like these.
#[test]
fn resources_of_the_host() {
    let session = &mut session();
    let dropped = add_files(session);
    check_forms(
        session,
        &[
            ("(ns user (:require [\"demo:things/files\" :as f]))", Ok("in user")),
            ("(def a (f/->file \"abc\"))", Ok("a : file")),
            ("(f/file.size a)", Ok("3 : u64")),
            ("(f/file.read a 2)", Ok("\"xx\" : string")),
            ("(f/same a a)", Ok("true : bool")),
            ("(f/same a (f/->file \"x\"))", Ok("false : bool")),
        ],
    );
    assert_eq!(dropped.load(SeqCst), 1);
    check_forms(
        session,
        &[
            ("(match (f/file.open \"four\") (ok f) (f/file.size f) (err e) 0)", Ok("4 : u64")),
            ("(match (f/file.open \"\") (ok f) \"ok\" (err e) e)", Ok("\"no name\" : string")),
            ("(f/close (f/->file \"12\"))", Ok("\"closed 2\" : string")),
            ("(f/file.size (await (f/open-later \"later\")))", Ok("5 : u64")),
        ],
    );
    assert_eq!(dropped.load(SeqCst), 4);
    check_forms(session, &[("(def a 1)", Ok("a : s64"))]);
    assert_eq!(dropped.load(SeqCst), 5);
}

/// A copy of a session has its values, but not what components gave it. The original still does.
#[test]
fn copies_have_no_resources() {
    let session = &mut session();
    let make = [
        (REQUIRE, Ok("in user")),
        ("(def a (t/->item \"a\"))", Ok("a : item")),
        ("(def n (atom 1))", Ok("n : (Atom s64)")),
    ];
    check_forms(session, &make);
    let image = session.image();
    assert_eq!(image.open().handles, 1);
    let first = session.go_to(&image).unwrap();
    session.check_memory().unwrap();
    // The new resource has another number, so the old name doesn't mean it.
    let copy = [
        ("(def b (t/->item \"b\"))", Ok("b : item")),
        ("(t/item.name a)", Err("this resource is gone")),
        ("(t/item.name b)", Ok("\"b\" : string")),
        ("(def a 1)", Ok("a : s64")),
        ("(t/item.name b)", Ok("\"b\" : string")),
        ("(reset! n 2)", Ok("2 : s64")),
    ];
    check_forms(session, &copy);
    session.check_memory().unwrap();
    let second = session.switch(first);
    check_forms(session, &[("(t/item.name a)", Ok("\"a\" : string")), ("@n", Ok("1 : s64"))]);
    session.check_memory().unwrap();
    session.switch(second);
    check_forms(session, &[("(t/item.name b)", Ok("\"b\" : string")), ("@n", Ok("2 : s64"))]);
    session.check_memory().unwrap();
}

/// A session that goes back keeps the resources that it had then. Newer ones are dropped.
#[test]
fn going_back_keeps_resources() {
    let session = &mut session();
    let make = [
        (REQUIRE, Ok("in user")),
        ("(def a (t/->item \"a\"))", Ok("a : item")),
        ("(def b (t/->item \"b\"))", Ok("b : item")),
    ];
    check_forms(session, &make);
    let image = session.image();
    // The new resource can get the number that `b` had.
    let change = [
        ("(def b 1)", Ok("b : s64")),
        ("(def c (t/->item \"c\"))", Ok("c : item")),
        ("(t/count)", Ok("2 : u32")),
    ];
    check_forms(session, &change);
    let (first, lost) = session.go_back(&image).unwrap();
    assert_eq!((lost.tasks, lost.handles), (0, 1));
    session.check_memory().unwrap();
    let after = [
        ("(t/count)", Ok("1 : u32")),
        ("(t/item.name a)", Ok("\"a\" : string")),
        ("(def d (t/->item \"d\"))", Ok("d : item")),
        ("(t/item.name b)", Err("this resource is gone")),
        ("(t/count)", Ok("2 : u32")),
    ];
    check_forms(session, &after);
    assert_eq!(session.take_restarts(), []);
    let second = session.switch(first);
    assert_eq!(session.take_restarts(), [Restart { resources: 2, ..Restart::default() }]);
    let old = [("(t/item.name c)", Err("this resource is gone")), ("(t/count)", Ok("0 : u32"))];
    check_forms(session, &old);
    session.switch(second);
    check_forms(session, &[("(t/item.name d)", Ok("\"d\" : string"))]);
    assert_eq!(session.take_restarts(), []);
}
