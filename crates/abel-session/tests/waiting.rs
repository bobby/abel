//! Sessions that wait for async imports.

#[path = "suspend/cases.rs"]
mod cases;
mod random;

use self::cases::CASES;
use self::random::{Generator, TYPES};
use abel_compiler::emit::Options;
use abel_compiler::{Compiler, NoLoader};
use abel_session::{Error, Interrupter, Session};
use abel_syntax::read_all;
use abel_wit::Packages;
use std::sync::atomic::{AtomicU32, Ordering::SeqCst};
use std::sync::{Arc, Mutex};
use std::time::Duration;

const WIT: &str = include_str!("suspend/wait.wit");
const APP: &str = include_str!("suspend/app.abel");
const CHECKED: Options = Options { checked: true, fault: None };

/// What the host's functions share with a test.
#[derive(Default)]
struct Shared {
    /// How many calls there were, and which of them the user interrupts, from 1.
    calls: AtomicU32,
    interrupted: AtomicU32,
    active: AtomicU32,
    interrupter: Mutex<Option<Interrupter>>,
}

struct Active(Arc<Shared>);

impl Drop for Active {
    fn drop(&mut self) {
        self.0.active.fetch_sub(1, SeqCst);
    }
}

/// Waits for some time, or until it is cancelled.
fn wait(shared: &Arc<Shared>) -> impl Future<Output = ()> + Send + use<> {
    shared.active.fetch_add(1, SeqCst);
    let active = Active(shared.clone());
    async move {
        let call = active.0.calls.fetch_add(1, SeqCst) + 1;
        for _ in 0..call % 4 {
            tokio::task::yield_now().await;
        }
        if call == active.0.interrupted.load(SeqCst) {
            active.0.interrupter.lock().unwrap().as_ref().unwrap().interrupt();
            std::future::pending::<()>().await;
        }
    }
}

struct Test {
    session: Session,
    shared: Arc<Shared>,
}

impl Test {
    fn new() -> Self {
        let packages = Packages::parse(WIT, Some("app")).unwrap();
        let mut session = Session::with_options(Box::new(NoLoader), packages, CHECKED).unwrap();
        let shared = Arc::new(Shared::default());
        *shared.interrupter.lock().unwrap() = Some(session.interrupter());
        let mut source = session.host().linker.instance("demo:wait/source").unwrap();
        let known = shared.clone();
        source
            .func_wrap_concurrent("fetch", move |_, (key,): (String,)| {
                let wait = wait(&known);
                Box::pin(async move {
                    wait.await;
                    match &key[..] {
                        "bad" => Err(wasmtime::format_err!("the line is dead")),
                        _ => Ok((key.to_uppercase(),)),
                    }
                })
            })
            .unwrap();
        let known = shared.clone();
        source
            .func_wrap_concurrent("pick", move |_, (a, all, n): (String, Vec<String>, i64)| {
                let wait = wait(&known);
                Box::pin(async move {
                    wait.await;
                    Ok((match all.get(..n as usize) {
                        Some(found) => Ok(found.to_vec()),
                        None => Err(format!("{a} has no {n}")),
                    },))
                })
            })
            .unwrap();
        let known = shared.clone();
        source
            .func_wrap_concurrent("pause", move |_, (_,): (u32,)| {
                let wait = wait(&known);
                Box::pin(async move {
                    wait.await;
                    Ok(())
                })
            })
            .unwrap();
        let mut test = Self { session, shared };
        test.eval("(ns user (:require [\"demo:wait/source\" :as source]))").unwrap();
        test
    }

    fn with_app(text: &str) -> Self {
        let mut test = Self::new();
        test.session
            .load_file("app.abel", text)
            .unwrap_or_else(|e| panic!("{}", e.render(&test.session.compiler.sources, false)));
        test
    }

    /// Evaluates a form. It must leave nothing behind.
    fn eval(&mut self, text: &str) -> Result<String, String> {
        let file = self.session.compiler.sources.add("test", text);
        let form = &read_all(file, text).unwrap()[0];
        let result = self.session.eval(form).map(|value| value.to_string());
        self.session.check_memory().unwrap_or_else(|e| panic!("{text}: {e}"));
        assert_eq!(self.shared.active.load(SeqCst), 0, "{text}");
        result.map_err(|e| e.render(&self.session.compiler.sources, false))
    }

    fn calls(&self) -> u32 {
        self.shared.calls.swap(0, SeqCst)
    }

    /// Evaluates a form without interrupts and then with one for each call that it waits
    /// for. Returns the result and how many calls there are.
    fn explore(&mut self, text: &str) -> (Result<String, String>, u32) {
        self.calls();
        let result = self.eval(text);
        let calls = self.calls();
        for call in 1..=calls {
            self.shared.interrupted.store(call, SeqCst);
            assert_eq!(self.eval(text).unwrap_err(), "error: interrupted\n", "{text} {call}");
            assert_eq!(self.calls(), call, "{text}");
        }
        self.shared.interrupted.store(0, SeqCst);
        assert_eq!(self.eval(text), result, "{text}");
        self.calls();
        (result, calls)
    }
}

/// The exports that the component tests use, at the prompt.
#[test]
fn everything_that_waits_in_a_component_waits_in_a_session() {
    let mut test = Test::with_app(APP);
    for keep_last in [false, true] {
        test.session.compiler.keep_last = keep_last;
        let mut waits = 0;
        for (name, n, expected) in CASES {
            let (result, calls) = test.explore(&format!("({name} (array \"a\" \"b\" \"c\") {n})"));
            assert_eq!(result.unwrap(), format!("{expected:?} : string"), "{name} {n}");
            waits += calls;
        }
        assert_eq!(waits, 41);
        let (result, calls) = test.explore("(many (array \"a\" \"b\" \"c\") 1)");
        let expected = "(ok (array \"a\" \"b\" \"A\")) : (Result (Array string) string)";
        assert_eq!((result.unwrap(), calls), (expected.to_owned(), 3));
    }
    assert_eq!(test.eval("*1").unwrap(), test.eval("*1").unwrap());
}

/// The expression at the prompt can itself wait anywhere.
#[test]
fn expressions_wait() {
    let mut test = Test::new();
    for (text, expected) in [
        ("(source/fetch \"a\")", "\"A\" : string"),
        ("(source/pause 1)", "() : unit"),
        ("(do (source/pause 1) 5)", "5 : s64"),
        (
            "(let [a (str \"x\" 1) b (source/fetch a)] [a b (source/fetch b)])",
            "[\"x1\" \"X1\" \"X1\"] : (Vec string)",
        ),
        ("(map source/fetch [\"a\" \"b\"])", "[\"A\" \"B\"] : (Vec string)"),
        (
            "(let [k (str \"k\" 1) f (fn [x] (str k (source/fetch x)))] (str (f \"a\") (f k)))",
            "\"k1Ak1K1\" : string",
        ),
        (
            "(loop [i 0 out \"\"] (if (< i 3) (recur (inc i) (str out (source/fetch (str \"a\" i)))) out))",
            "\"A0A1A2\" : string",
        ),
        ("(let [a (atom \"a\")] (reset! a (source/fetch @a)) @a)", "\"A\" : string"),
    ] {
        for keep_last in [false, true] {
            test.session.compiler.keep_last = keep_last;
            let (result, calls) = test.explore(text);
            assert_eq!(result.unwrap(), expected, "{text}");
            assert!(calls > 0);
        }
    }
    // Redefinitions reach what is called by functions that wait, and can change whether
    // they do.
    test.eval("(defn get-it [k] (source/fetch k))").unwrap();
    test.eval("(defn use-it [k] (str \"<\" (get-it k) \">\"))").unwrap();
    assert_eq!(test.eval("(use-it \"a\")").unwrap(), "\"<A>\" : string");
    test.eval("(defn get-it [k] (str k k))").unwrap();
    assert_eq!(test.eval("(use-it \"a\")").unwrap(), "\"<aa>\" : string");
    test.eval("(defn get-it [k] (str (source/fetch k) k))").unwrap();
    assert_eq!(test.eval("(use-it \"a\")").unwrap(), "\"<Aa>\" : string");
    test.eval("(defn get-it [k n] (source/fetch k))").unwrap();
    let error = test.eval("(use-it \"a\")").unwrap_err();
    assert!(error.contains("`use-it` can't run because it no longer type-checks"), "{error}");
}

#[test]
fn definitions_wait() {
    let mut test = Test::new();
    assert_eq!(test.explore("(def a (source/fetch \"a\"))").0.unwrap(), "a : string");
    assert_eq!(test.eval("a").unwrap(), "\"A\" : string");
    // The old value stays until there is a new one, whatever its type.
    test.eval("(defn use-a [] (str a \"!\"))").unwrap();
    for text in ["(def a (source/fetch \"b\"))", "(def a [(source/fetch \"b\") \"c\"])"] {
        test.shared.interrupted.store(1, SeqCst);
        test.calls();
        assert!(test.eval(text).unwrap_err().contains("interrupted"));
        assert_eq!(test.eval("(use-a)").unwrap(), "\"A!\" : string");
        test.shared.interrupted.store(0, SeqCst);
        assert!(test.eval("(def a (str 1 (source/fetch \"bad\")))").is_err());
        assert_eq!(test.eval("(use-a)").unwrap(), "\"A!\" : string");
    }
    test.eval("(def a (str 1 (source/fetch \"b\")))").unwrap();
    assert_eq!(test.eval("(use-a)").unwrap(), "\"1B!\" : string");
    let text = "(def a [(str 2) (source/fetch \"c\")])";
    assert_eq!(test.explore(text).0.unwrap(), "a : (Vec string)");
    assert_eq!(test.eval("a").unwrap(), "[\"2\" \"C\"] : (Vec string)");

    // Several at once, of which only some wait.
    test.eval(
        "(defmacro define-all [a b c]
           (ok `(do (def ~a (str \"a\" 1)) (def ~b (source/fetch ~a)) (def ~c (array ~a ~b)))))",
    )
    .unwrap();
    for _ in 0..2 {
        let (result, calls) = test.explore("(define-all x y z)");
        assert_eq!((result.unwrap(), calls), ("z : (Array string)".to_owned(), 1));
        assert_eq!(test.eval("z").unwrap(), "(array \"a1\" \"A1\") : (Array string)");
    }
}

#[test]
fn failures_end_the_wait() {
    let mut test = Test::with_app(APP);
    test.eval("(def kept (str \"ke\" \"pt\"))").unwrap();
    let error = test.eval("(let [a (str kept 1)] (str a (source/fetch \"bad\")))").unwrap_err();
    assert!(error.contains("the import `fetch` failed: the line is dead"), "{error}");
    // A trap after waiting is explained like any other.
    let error = test.eval("(let [a (source/fetch kept)] (nth (array a) 1))").unwrap_err();
    assert!(error.contains("the index is out of range"), "{error}");
    assert!(error.contains("(nth (array a) 1)"), "{error}");
    assert_eq!(test.eval("(source/fetch kept)").unwrap(), "\"KEPT\" : string");

    // Nothing implements this interface.
    test.eval("(ns user (:require [\"demo:wait/jobs\" :as jobs]))").unwrap();
    let error = test.eval("(jobs/greet \"a\")").unwrap_err();
    assert!(error.contains("nothing implements `demo:wait/jobs#greet`"), "{error}");
}

/// Compiles the program that the tests use to a component.
fn component(world: &str, text: &str) -> Vec<u8> {
    let packages = Packages::parse(WIT, Some(world)).unwrap();
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(packages.clone()));
    let built = compiler.load_file("app.abel", text).and_then(|_| packages.build(&compiler));
    built.unwrap_or_else(|e| panic!("{}", Error::Compile(e).render(&compiler.sources, false))).bytes
}

/// The component waits for the host, and is cancelled with the session's form.
#[test]
fn a_session_waits_for_components() {
    let mut test = Test::new();
    test.session.host().add("app", &component("plain", APP)).unwrap();
    test.eval("(ns user (:require [\"demo:wait/jobs\" :as jobs]))").unwrap();
    for (name, n, expected) in CASES {
        let (result, _) = test.explore(&format!("(jobs/{name} (array \"a\" \"b\" \"c\") {n})"));
        assert_eq!(result.unwrap(), format!("{expected:?} : string"), "{name} {n}");
    }
    let names: String = (0..9).map(|i| format!(" \"n{i}\"")).collect();
    let (result, _) = test.explore(&format!("(jobs/wide (tuple{names}))"));
    assert!(result.unwrap().starts_with(&format!("(tuple{names}) : ")));
    let (result, _) = test.explore("(jobs/many (array \"a\" \"b\") 0)");
    assert_eq!(result.unwrap(), "(err \"only <A>\") : (Result (Array string) string)");
}

/// The rest of a component works if one of its functions isn't what the WIT says.
#[test]
fn a_component_with_another_type_is_refused() {
    let wit = |ty: &str| {
        format!(
            "package demo:app;
             interface api {{ get: async func() -> {ty}; other: async func() -> s64; }}
             world w {{ export api; }}"
        )
    };
    let provider = Packages::parse(&wit("s64"), Some("w")).unwrap();
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(provider.clone()));
    compiler.load_file("a", "(defn ^:export get [] 5) (defn ^:export other [] 6)").unwrap();
    let bytes = provider.build(&compiler).ok().unwrap().bytes;
    let packages = Packages::parse(&wit("string"), None).unwrap();
    let mut session = Session::with_options(Box::new(NoLoader), packages, CHECKED).unwrap();
    session.host().add("api", &bytes).unwrap();
    let mut test = Test { session, shared: Arc::default() };
    test.eval("(ns user (:require [\"demo:app/api\" :as api]))").unwrap();
    let error = test.eval("(api/get)").unwrap_err();
    assert!(error.contains("has another type than the project's WIT says"), "{error}");
    assert!(error.contains("async func() -> string"), "{error}");
    assert!(error.contains("async func() -> s64"), "{error}");
    assert_eq!(test.eval("(api/other)").unwrap(), "6 : s64");
}

#[test]
fn async_imports_can_be_replaced() {
    let mut test = Test::with_app(APP);
    for (text, expected, calls) in [
        // One that doesn't wait, one that does, and one that calls what it replaces.
        ("(with-redefs [source/fetch (fn [k] (str \"<\" k \">\"))] (greet \"al\"))",
         "\"hello al, <key-al> and al\" : string", 0),
        ("(let [mark (str \"m\" 1)]
            (with-redefs [source/fetch (fn [k] (source/pause 1) (str mark k))]
              (str (source/fetch \"a\") (source/fetch \"b\"))))",
         "\"m1am1b\" : string", 2),
        ("(let [log (atom [])]
            (with-redefs [source/fetch (fn [k] (swap! log conj k) k)] (nested \"a\"))
            [(source/fetch \"b\") (str (count @log))])",
         "[\"B\" \"1\"] : (Vec string)", 1),
        // The body waits.
        ("(str (with-redefs [source/pick (fn [a all n] (ok (array a)))]
                 (match (source/pick (source/fetch \"a\") (array) 7) (ok all) (nth all 0) (err e) e))
               (source/fetch \"b\"))",
         "\"AB\" : string", 2),
        ("(with-redefs [source/fetch (fn [k] \"1\")]
            (str (with-redefs [source/fetch (fn [k] (source/pause 1) \"2\")] (source/fetch \"\"))
                 (source/fetch \"\")))",
         "\"21\" : string", 1),
    ] {
        let (result, found) = test.explore(text);
        assert_eq!(result.unwrap(), expected, "{text}");
        assert_eq!(found, calls, "{text}");
        // An interrupt ends a replacement as well.
        assert_eq!(test.eval("(source/fetch \"now\")").unwrap(), "\"NOW\" : string");
        test.calls();
    }
}

/// It means the same in a component.
#[test]
fn async_imports_can_be_replaced_in_a_component() {
    let text = r#"(ns relay (:require ["demo:wait/jobs" :as jobs]))
(defn ^:export twice [name]
  (let [mark (str name "!")
        inside (with-redefs [jobs/greet (fn [x] (str mark (jobs/quick x)))]
                 (str (jobs/greet name) (jobs/quick "q")))]
    (str inside " " (jobs/greet name))))"#;
    let mut test = Test::new();
    test.session.host().add("app", &component("plain", APP)).unwrap();
    test.session.host().add("relay", &component("relay2", text)).unwrap();
    test.eval("(ns user (:require [\"demo:wait/relayed\" :as relayed]))").unwrap();
    for _ in 0..2 {
        let result = test.eval("(relayed/twice \"a\")").unwrap();
        assert_eq!(result, "\"a!aq hello a, KEY-A and a\" : string");
    }
}

/// Random programs give the same results as when nothing waits.
fn random_programs(seeds: std::ops::Range<u64>) {
    let program = |body: &str, fetch: &str| {
        format!(
            "(ns app (:require [\"demo:wait/source\" :as source]))\n{TYPES}\n{fetch}\n
             (defn f [^string text ^Item item ^List list] {body})
             (defn greet [name]
               (match (f name (->Item (str name \"i\") 3 (none)) shared-list)
                 (some s) (str \"some \" s)
                 (none) \"none\"))"
        )
    };
    let mut waited = 0;
    for seed in seeds {
        let body = Generator::program(seed, true);
        let plain = program(&body, "(defn fetch [^string k] (str \"<\" k \">\"))");
        let expected = Test::with_app(&plain).eval("(greet \"ab\")").unwrap();
        let fetch = "(defn fetch [^string k] (do (source/pause 1) (str \"<\" k \">\")))";
        let text = program(&body, fetch);
        let mut test = Test::with_app(&text);
        assert_eq!(test.eval("(greet \"ab\")").unwrap(), expected, "seed {seed}\n{text}");
        let calls = test.calls();
        waited += calls;
        for call in (1..=calls).take(6) {
            test.shared.interrupted.store(call, SeqCst);
            test.calls();
            let error = test.eval("(greet \"ab\")").unwrap_err();
            assert!(error.contains("interrupted"), "seed {seed} {call}: {error}\n{text}");
        }
    }
    println!("waited {waited} times");
    assert!(waited > 50);
}

#[test]
fn random_programs_1() {
    random_programs(0..150);
}

#[test]
fn random_programs_2() {
    random_programs(1000..1150);
}

#[test]
fn random_programs_3() {
    random_programs(2000..2150);
}

/// An interrupt from another thread, while nothing else happens.
#[test]
fn a_long_wait_can_be_interrupted() {
    let mut test = Test::new();
    let mut source = test.session.host().linker.instance("demo:wait/jobs").unwrap();
    source
        .func_wrap_concurrent("quick", |_, (_,): (String,)| {
            Box::pin(async move {
                tokio::time::sleep(Duration::from_secs(3600)).await;
                Ok((String::new(),))
            })
        })
        .unwrap();
    test.eval("(ns user (:require [\"demo:wait/jobs\" :as jobs]))").unwrap();
    for _ in 0..3 {
        let interrupter = test.session.interrupter();
        let thread = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(30));
            interrupter.interrupt();
        });
        let error = test.eval("(str \"a\" (jobs/quick (str 1)))").unwrap_err();
        assert_eq!(error, "error: interrupted\n");
        thread.join().unwrap();
        assert_eq!(test.eval("(+ 1 2)").unwrap(), "3 : s64");
    }
}

/// A component that waits forever, and one that does so even if it is cancelled.
const STUCK: &str = r#"(component
  (core module $m
    (import "" "new" (func $new (result i32)))
    (import "" "cancel" (func $cancel))
    (func (export "start") (result i32)
      (i32.or (i32.shl (call $new) (i32.const 4)) (i32.const 2)))
    (func (export "stop") (param i32 i32 i32) (result i32)
      (call $cancel) (i32.const 0))
    (func (export "stay") (param i32 i32 i32) (result i32)
      (i32.or (i32.shl (call $new) (i32.const 4)) (i32.const 2))))
  (core func $new (canon waitable-set.new))
  (core func $cancel (canon task.cancel))
  (core instance $i (instantiate $m (with "" (instance
    (export "new" (func $new)) (export "cancel" (func $cancel))))))
  (type $f (func async))
  (func $polite (type $f)
    (canon lift (core func $i "start") async (callback (core func $i "stop"))))
  (func $deaf (type $f)
    (canon lift (core func $i "start") async (callback (core func $i "stay"))))
  (instance $stuck (export "polite" (func $polite)) (export "deaf" (func $deaf)))
  (export "demo:stuck/stuck" (instance $stuck)))"#;

/// A component that doesn't stop when it is asked to needs a second interrupt.
#[test]
fn a_second_interrupt_gives_up() {
    let wit = "package demo:stuck; interface stuck { polite: async func(); deaf: async func(); }";
    let packages = Packages::parse(wit, None).unwrap();
    let mut session = Session::with_options(Box::new(NoLoader), packages, CHECKED).unwrap();
    session.host().add("stuck", &wat::parse_str(STUCK).unwrap()).unwrap();
    let mut test = Test { session, shared: Arc::default() };
    test.eval("(ns user (:require [\"demo:stuck/stuck\" :as stuck]))").unwrap();
    test.eval("(def kept (str \"ke\" \"pt\"))").unwrap();
    // The first call also builds what the later ones need, which must not take part of the
    // time that they are given to start waiting.
    for (name, stays) in [("polite", false), ("deaf", true), ("polite", false), ("deaf", true)] {
        let interrupter = test.session.interrupter();
        let (done, is_done) = std::sync::mpsc::channel::<()>();
        let thread = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_secs(1));
            interrupter.interrupt();
            if stays {
                let ended = is_done.recv_timeout(Duration::from_millis(300)).is_ok();
                interrupter.interrupt();
                assert!(!ended, "one interrupt was enough");
            }
        });
        let error = test.eval(&format!("(let [a (str kept 1)] (stuck/{name}) a)")).unwrap_err();
        let _ = done.send(());
        thread.join().unwrap();
        assert_eq!(error, "error: interrupted\n", "{name}");
        assert_eq!(test.eval("kept").unwrap(), "\"kept\" : string");
    }
}
