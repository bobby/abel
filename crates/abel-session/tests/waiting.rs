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
const CHECKED: Options = Options { checked: true, fault: None, names: false, naive: false };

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
        Self::for_world("app")
    }

    fn for_world(world: &str) -> Self {
        let packages = Packages::parse(WIT, Some(world)).unwrap();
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
        let result = self.session.eval(form).map(|value| value.typed());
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
        ("(source/pause 1)", "unit : unit"),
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

const DYNAMIC: &str = "
(def ^:dynamic *name* \"nobody\")
(def ^:dynamic *names* [(str \"a\" 1)])
(defn seen [] (str *name* (count *names*)))
(defn ask [k] (let [before (seen)] (str before (source/fetch k) (seen))))
(defn log-to [log] (defer (swap! log str (seen)) unit) (source/fetch \"d\"))";

/// Whatever ends the wait, each task keeps what is bound for it, and the next form sees the
/// definitions again.
#[test]
fn bindings_last_while_their_body_waits() {
    let mut test = Test::with_app(DYNAMIC);
    for (text, expected, calls) in [
        ("(str (binding [*name* (str \"b\" 1)] (ask \"x\")) (ask \"y\"))",
         "b11Xb11nobody1Ynobody1", 2),
        ("(binding [*names* [(source/fetch \"n\") \"m\"]]
            (str (ask \"x\") (binding [*name* (source/fetch \"i\")] (ask \"y\")) (ask \"z\")))",
         "nobody2Xnobody2I2YI2nobody2Znobody2", 5),
        // Tasks that overlap, whose calls aren't counted, and one that outlives the binding that it was started in.
        ("(with-scope
            (let [early (binding [*name* (str \"e\" 1)] (spawn (ask \"e\")))]
              (par [a (binding [*name* (str \"a\" 1)] (ask \"a\"))
                    b (binding [*names* []] (ask \"b\"))
                    c (ask \"c\")]
                (str a b c (join early) (seen)))))",
         "a11Aa11nobody0Bnobody0nobody1Cnobody1e11Ee11nobody1", 0),
        ("(binding [*name* (str \"o\" 1)]
            (select [a (binding [*names* []] (ask \"a\"))] a [_ (source/fetch (source/fetch \"b\"))] \"b\"))",
         "o10Ao10", 0),
        ("(let [log (atom \"\")
                t (spawn (binding [*name* (str \"t\" 1)] (log-to log)))]
            (cancel t)
            (str @log (seen)))",
         "t11nobody1", 1),
    ] {
        // Those that overlap are stopped at some point between the calls.
        for call in 1..=4 {
            test.shared.interrupted.store(call, SeqCst);
            test.calls();
            let _ = test.eval(text);
        }
        test.shared.interrupted.store(0, SeqCst);
        let (result, found) = match calls {
            0 => (test.eval(text), 0),
            _ => test.explore(text),
        };
        assert_eq!(result.unwrap(), format!("{expected:?} : string"), "{text}");
        assert_eq!(found, calls, "{text}");
        assert_eq!(test.eval("(seen)").unwrap(), "\"nobody1\" : string");
        test.calls();
    }
    for text in [
        "(binding [*name* (str \"t\" 1)] (nth *names* 7))",
        "(binding [*name* (str \"t\" 1)] (source/fetch \"a\") (nth *names* 7))",
        "(binding [*name* (str \"t\" 1)] (source/fetch \"bad\"))",
        "(binding [*name* (str \"t\" 1)] (join (spawn (do (source/fetch \"a\") (nth *names* 7)))))",
        "(binding [*name* (str \"t\" 1) *names* [(nth *names* 7)]] (seen))",
    ] {
        assert!(test.eval(text).is_err(), "{text}");
        assert_eq!(test.eval("(ask \"a\")").unwrap(), "\"nobody1Anobody1\" : string", "{text}");
    }
    // What a form does at its end sees what was bound.
    test.eval("(def log (atom \"\"))").unwrap();
    test.eval("(defn fails [] (defer (swap! log str (seen)) unit) (source/fetch \"bad\"))")
        .unwrap();
    assert!(test.eval("(binding [*name* (str \"f\" 1)] (fails))").is_err());
    assert_eq!(test.eval("@log").unwrap(), "\"f11\" : string");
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
        let body = Generator::program(seed, true, false);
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

/// The same for programs that start tasks, which can go on after a form.
#[test]
fn random_programs_with_tasks() {
    let mut waited = 0;
    for seed in 0..100 {
        let body = Generator::program(seed, true, true);
        let program = |fetch: &str| {
            format!(
                "(ns app (:require [\"demo:wait/source\" :as source]))\n{TYPES}
                 (defn fetch [^string k] {fetch})
                 (defn f [^string text ^Item item ^List list] {body})
                 (defn greet [name]
                   (match (f name (->Item (str name \"i\") 3 (none)) shared-list)
                     (some s) (str \"some \" s)
                     (none) \"none\"))"
            )
        };
        let greet = |test: &mut Test| eval_with_tasks(test, "(greet \"ab\")");
        let expected = greet(&mut Test::with_app(&program("(str \"<\" k \">\")"))).unwrap();
        let test = &mut Test::with_app(&program("(str \"<\" (do (source/pause 1) k) \">\")"));
        assert_eq!(greet(test).unwrap(), expected, "seed {seed}\n{body}");
        test.session.run_tasks(&ENOUGH);
        assert!(!test.session.has_tasks(), "seed {seed}\n{body}");
        let calls = test.calls();
        waited += calls;
        for call in (1..=calls).take(6) {
            test.shared.interrupted.store(call, SeqCst);
            // It could also be the call of a task that nothing waits for.
            let result = greet(test);
            assert!(result.is_err() || result.as_ref() == Ok(&expected), "seed {seed}\n{body}");
            // A call that starts now could be the one that is interrupted.
            test.shared.interrupted.store(0, SeqCst);
            test.session.cancel_tasks();
            test.session.check_memory().unwrap_or_else(|e| panic!("seed {seed}: {e}\n{body}"));
            assert_eq!(test.shared.active.load(SeqCst), 0);
            test.calls();
        }
        assert_eq!(failures(test), "", "seed {seed}\n{body}");
    }
    println!("waited {waited} times");
    assert!(waited > 40);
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
                let has_ended = || is_done.recv_timeout(Duration::from_millis(300)).is_ok();
                assert!(!has_ended(), "one interrupt was enough");
                // On a busy computer, the second can come before the first has had its effect.
                interrupter.interrupt();
                while !has_ended() {
                    interrupter.interrupt();
                }
            }
        });
        let error = test.eval(&format!("(let [a (str kept 1)] (stuck/{name}) a)")).unwrap_err();
        let _ = done.send(());
        thread.join().unwrap();
        assert_eq!(error, "error: interrupted\n", "{name}");
        assert_eq!(test.eval("kept").unwrap(), "\"kept\" : string");
    }
}

/// Evaluates forms while tasks go on, checking memory after each.
fn eval_with_tasks(test: &mut Test, text: &str) -> Result<String, String> {
    let file = test.session.compiler.sources.add("test", text);
    let form = &read_all(file, text).unwrap()[0];
    let result = test.session.eval(form).map(|value| value.typed());
    test.session.check_memory().unwrap_or_else(|e| panic!("{text}: {e}"));
    result.map_err(|e| e.render(&test.session.compiler.sources, false))
}

fn failures(test: &mut Test) -> String {
    let failures = test.session.take_task_failures();
    failures.iter().map(|f| f.render(&test.session.compiler.sources, false)).collect()
}

/// `quick` waits until the test lets it go on.
fn with_gates() -> (Test, Arc<tokio::sync::Semaphore>) {
    let mut test = Test::new();
    let gate = Arc::new(tokio::sync::Semaphore::new(0));
    let known = gate.clone();
    let shared = test.shared.clone();
    let mut source = test.session.host().linker.instance("demo:wait/jobs").unwrap();
    source
        .func_wrap_concurrent("quick", move |_, (key,): (String,)| {
            let gate = known.clone();
            shared.active.fetch_add(1, SeqCst);
            let active = Active(shared.clone());
            Box::pin(async move {
                let _active = active;
                gate.acquire().await.unwrap().forget();
                match &key[..] {
                    "bad" => Err(wasmtime::format_err!("the line is dead")),
                    _ => Ok((key.to_uppercase(),)),
                }
            })
        })
        .unwrap();
    let ns = "(ns user (:require [\"demo:wait/source\" :as source] [\"demo:wait/jobs\" :as jobs]))";
    test.eval(ns).unwrap();
    (test, gate)
}

static ENOUGH: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

#[test]
fn tasks_go_on_between_forms() {
    let (mut test, gate) = with_gates();
    let test = &mut test;
    let run = |test: &mut Test, text: &str| eval_with_tasks(test, text).unwrap();
    run(test, "(def ^(Atom (Vec string)) done (atom []))");
    run(
        test,
        "(defn work [name] (let [k (str name 1) x (jobs/quick k)] (swap! done conj x) (str k x)))",
    );
    assert_eq!(run(test, "(def t (spawn (work \"a\")))"), "t : (Task string)");
    assert_eq!(run(test, "t"), "#<task> : (Task string)");
    // A form that doesn't wait, and one that waits for something else.
    assert_eq!(run(test, "@done"), "[] : (Vec string)");
    assert_eq!(run(test, "(source/fetch \"x\")"), "\"X\" : string");
    // The task goes on in the old code.
    run(test, "(defn work [^s64 name] (jobs/quick \"new\") (jobs/quick \"newer\") name)");
    run(test, "(def u (spawn (work 5)))");
    gate.add_permits(3);
    assert_eq!(run(test, "(join t)"), "\"a1A1\" : string");
    assert_eq!(run(test, "(tuple (join u) (join t))"), "(tuple 5 \"a1A1\") : (Tuple s64 string)");
    assert_eq!(run(test, "@done"), "[\"A1\"] : (Vec string)");
    assert!(!test.session.has_tasks());
    // While nothing is evaluated
    run(test, "(def v (spawn (do (jobs/quick \"b\") (swap! done conj \"idle\") unit)))");
    gate.add_permits(1);
    test.session.run_tasks(&ENOUGH);
    assert!(!test.session.has_tasks());
    assert_eq!(run(test, "@done"), "[\"A1\" \"idle\"] : (Vec string)");
    // Cancelling all
    run(test, "(def w (spawn (do (jobs/quick (str 1)) (swap! done conj \"never\") unit)))");
    run(test, "(def x (spawn (join w)))");
    test.session.cancel_tasks();
    assert!(!test.session.has_tasks());
    assert_eq!(test.shared.active.load(SeqCst), 0);
    assert_eq!(
        run(test, "(tuple (try-join w) (try-join x))"),
        "(tuple (none) (none)) : (Tuple (Option unit) (Option unit))"
    );
    let error = eval_with_tasks(test, "(join w)").unwrap_err();
    assert!(error.contains("cancelled"), "{error}");
    assert_eq!(failures(test), "");
}

/// A trap ends only the task that it happens in.
#[test]
fn a_failure_ends_one_task() {
    let (mut test, gate) = with_gates();
    let test = &mut test;
    let run = |test: &mut Test, text: &str| eval_with_tasks(test, text).unwrap();
    run(test, "(def kept (str \"ke\" \"pt\"))");
    run(test, "(def ok-1 (spawn (let [k (str kept 1)] (str k (jobs/quick k)))))");
    run(test, "(def bad (spawn (let [k (str kept 2)] (nth [(jobs/quick k)] 1))))");
    run(test, "(def follows (spawn (str (match (try-join bad) (some a) a (none) \"gone\") kept)))");
    // This form isn't the one that fails.
    gate.add_permits(2);
    assert_eq!(run(test, "(join ok-1)"), "\"kept1KEPT1\" : string");
    assert_eq!(run(test, "(join follows)"), "\"gonekept\" : string");
    let failed = failures(test);
    assert!(failed.contains("the index is out of range"), "{failed}");
    assert!(failed.contains("this ended a task"), "{failed}");
    assert!(!test.session.has_tasks());
    // A task that fails before it waits ends the form as well, but not the others.
    run(test, "(def ok-2 (spawn (let [k (str kept 1)] (str k (jobs/quick k)))))");
    let error = eval_with_tasks(test, "(do (spawn (nth [(str 1)] 1)) 5)").unwrap_err();
    assert!(error.contains("the index is out of range"), "{error}");
    // Nor does a form that fails.
    let error = eval_with_tasks(test, "(str (source/fetch \"a\") (nth [(str 1)] 1))").unwrap_err();
    assert!(error.contains("the index is out of range"), "{error}");
    assert!(eval_with_tasks(test, "(quot 1 0)").is_err());
    assert_eq!(failures(test), "");
    gate.add_permits(1);
    assert_eq!(run(test, "(join ok-2)"), "\"kept1KEPT1\" : string");
    // An import that fails stops all components, and so all that wait for them.
    run(test, "(def lost-1 (spawn (let [k (str kept 1)] (str k (jobs/quick k)))))");
    run(test, "(def lost-2 (spawn (let [k (str kept 1)] (str k (jobs/quick \"bad\")))))");
    run(
        test,
        "(def waits (spawn (str (match (try-join lost-1) (some a) a (none) \"gone\") kept)))",
    );
    gate.add_permits(2);
    test.session.run_tasks(&ENOUGH);
    let failed = failures(test);
    assert!(failed.contains("the import `quick` failed"), "{failed}");
    assert_eq!(run(test, "(source/fetch kept)"), "\"KEPT\" : string");
    assert!(!test.session.has_tasks());
}

/// Where there is no function to return from, a failure ends the form.
#[test]
fn failures_end_a_form() {
    let (mut test, gate) = with_gates();
    let test = &mut test;
    let run = |test: &mut Test, text: &str| eval_with_tasks(test, text);
    run(test, "(defn half [n] (if (even? n) (ok (quot n 2)) (err (str n \" is odd\"))))").unwrap();
    run(
        test,
        "(defn slow [n] (let [k (str n)] (source/pause 1) (if (= k \"\") (err k) (half n))))",
    )
    .unwrap();
    for (text, expected) in [
        ("(? (half 6))", "3 : s64"),
        ("(+ (? (some 1)) (? (slow 8)))", "5 : s64"),
        // Nothing says what the failure could have been.
        ("(? (ok 1))", "1 : s64"),
        ("(def a (? (half 8)))", "a : s64"),
        ("(with-scope (? (slow 2)))", "1 : s64"),
        ("(par [a (? (slow 2)) b (? (some 5))] (+ a b))", "6 : s64"),
    ] {
        assert_eq!(run(test, text).unwrap(), expected, "{text}");
    }
    for (text, shown, place) in [
        ("(? (half 3))", "(err \"3 is odd\")", 1),
        ("(str \"a\" 1 (? (get {1 2} 3)))", "(none)", 12),
        ("(def a (? (slow 9)))", "(err \"9 is odd\")", 8),
        ("(let [k (str \"k\" 1)] (str k (? (slow 5))))", "(err \"5 is odd\")", 29),
        ("(? (slow 5) (fn [e] (str e \"!\")))", "(err \"5 is odd!\")", 1),
        ("(with-scope (? (slow 3)))", "(err \"3 is odd\")", 13),
        ("(atomic (? (half 3)))", "(err \"3 is odd\")", 9),
        ("(par [a (slow 2) b (? (slow 3))] b)", "(err \"3 is odd\")", 20),
        ("(select [a (? (slow 3))] a)", "(err \"3 is odd\")", 12),
    ] {
        let error = run(test, text).unwrap_err();
        let expected = format!("error: this failed with `{shown}`\n --> test:1:{place}\n");
        assert!(error.starts_with(&expected), "{text}: {error}");
        assert_eq!(failures(test), "", "{text}");
    }
    // The old definition is still there, and functions return as ever.
    assert_eq!(run(test, "a").unwrap(), "4 : s64");
    run(test, "(defn f [] (? (half 3)) (ok 1))").unwrap();
    assert_eq!(run(test, "(f)").unwrap(), "(err \"3 is odd\") : (Result s64 string)");
    // Other tasks go on, also one that the form started.
    run(test, "(def t (spawn (jobs/quick \"a\")))").unwrap();
    run(test, "(def ^(Atom (Vec string)) done (atom []))").unwrap();
    let text = "(do (spawn (swap! done conj (jobs/quick \"b\"))) (? (slow 3)))";
    run(test, text).unwrap_err();
    gate.add_permits(2);
    assert_eq!(run(test, "(join t)").unwrap(), "\"A\" : string");
    test.session.run_tasks(&ENOUGH);
    assert_eq!(run(test, "@done").unwrap(), "[\"B\"] : (Vec string)");
    // A file isn't a prompt.
    let error = test.session.load_file("app.abel", "(ns app) (def b (? (some 1)))").unwrap_err();
    let error = error.render(&test.session.compiler.sources, false);
    assert!(error.contains("`?` can only be used in a function"), "{error}");
}

#[test]
fn mistakes_with_tasks() {
    let (mut test, gate) = with_gates();
    let test = &mut test;
    let run = |test: &mut Test, text: &str| eval_with_tasks(test, text);
    let itself = "(let [me (atom (none)) t (spawn (do (source/pause 1)
                    (match @me (some t) (join t) (none) 0)))]
                  (reset! me (some t)) (join t))";
    let error = run(test, itself).unwrap_err();
    assert_eq!(error, "error: the task that this joins was cancelled\n");
    let failed = failures(test);
    assert!(failed.contains("itself"), "{failed}");
    // Two that wait for each other
    let circle = "(let [other (atom (none))
           a (spawn (do (source/pause 1) (match @other (some t) (join t) (none) 0)))
           b (spawn (join a))]
       (reset! other (some b))
       (join b))";
    let error = run(test, circle).unwrap_err();
    assert!(error.contains("waits forever"), "{error}");
    assert!(test.session.has_tasks());
    assert_eq!(run(test, "(+ 1 1)").unwrap(), "2 : s64");
    test.session.run_tasks(&ENOUGH);
    test.session.cancel_tasks();
    assert!(!test.session.has_tasks());
    // An interrupt stops the form, not what it has started.
    test.shared.interrupted.store(1, SeqCst);
    test.calls();
    run(test, "(def ^(Atom (Option (Task string))) t (atom (none)))").unwrap();
    let form = "(do (reset! t (some (spawn (jobs/quick \"x\")))) (source/pause 1) 5)";
    let error = run(test, form).unwrap_err();
    assert_eq!(error, "error: interrupted\n");
    assert!(test.session.has_tasks());
    gate.add_permits(1);
    assert_eq!(run(test, "(match @t (some t) (join t) (none) \"\")").unwrap(), "\"X\" : string");
    assert_eq!(failures(test), "");
}

/// If one of several traps, the others don't go on.
#[test]
fn a_trap_ends_all_at_once() {
    let (mut test, _) = with_gates();
    let test = &mut test;
    let text = "(let [k (str \"k\" 1)]
        (par [a (str k (jobs/quick k)) b (do (source/pause 1) (nth [k] 1))] (str a b)))";
    for _ in 0..2 {
        let error = eval_with_tasks(test, text).unwrap_err();
        assert!(error.contains("this joins was cancelled\n --> test:2:42"), "{error}");
        let failed = failures(test);
        assert!(failed.contains("the index is out of range"), "{failed}");
        assert!(!test.session.has_tasks());
        assert_eq!(test.shared.active.load(SeqCst), 0);
    }
    let text = "(pmap (fn [k] (source/fetch k)) [\"a\" \"b\" \"c\"])";
    for interrupted in 0..=3 {
        test.calls();
        test.shared.interrupted.store(interrupted, SeqCst);
        match test.eval(text) {
            Ok(result) => assert_eq!(result, "[\"A\" \"B\" \"C\"] : (Vec string)"),
            Err(error) => assert!(interrupted > 0 && error == "error: interrupted\n", "{error}"),
        }
        assert_eq!(test.calls(), 3);
    }
}

/// Others start as soon as one has ended, and none does after an interrupt or a failure.
#[test]
fn only_some_calls_of_pmap_go_on_at_once() {
    let (mut test, gate) = with_gates();
    let test = &mut test;
    let run = |test: &mut Test, text: &str| eval_with_tasks(test, text);
    run(test, "(def running (atom 0))").unwrap();
    run(test, "(def most (atom 0))").unwrap();
    run(
        test,
        "(defn ask [k]
           (swap! running inc)
           (swap! most max @running)
           (let [answer (source/fetch k)] (swap! running dec) answer))",
    )
    .unwrap();
    for limit in [1, 2, 4, 5, 9] {
        let bind = |body: &str| format!("(binding [*pmap-limit* {limit}] {body})");
        for interrupted in 0..=5 {
            test.calls();
            run(test, "(do (reset! running 0) (reset! most 0))").unwrap();
            test.shared.interrupted.store(interrupted, SeqCst);
            let all = "(reduce str (pmap ask [\"a\" \"b\" \"c\" \"d\" \"e\"]))";
            match run(test, &bind(all)) {
                Ok(result) => {
                    assert_eq!((result, test.calls()), ("\"ABCDE\" : string".to_owned(), 5));
                    let most = format!("{} : s64", limit.min(5));
                    assert_eq!(run(test, "@most").unwrap(), most);
                }
                Err(error) => {
                    assert!(interrupted > 0 && error == "error: interrupted\n", "{error}");
                    // One can end, and another begin, before the interrupt is noticed.
                    assert!(test.calls() <= interrupted + limit, "{limit} {interrupted}");
                }
            }
            test.shared.interrupted.store(0, SeqCst);
            // A call that was started as the interrupt came ends when others go on.
            run(test, "(source/fetch \"k\")").unwrap();
            assert_eq!(test.shared.active.load(SeqCst), 0);
        }
        test.calls();
        let all =
            "(pmap ask [\"bad\" \"b\" \"c\" \"d\" \"e\" \"f\" \"g\" \"h\" \"i\" \"j\" \"k\"])";
        assert!(run(test, &bind(all)).is_err());
        assert!(!test.session.has_tasks());
        // While the first one waits, others can end.
        assert!(test.calls() < 11);
        failures(test);
    }

    run(test, "(def begun (atom 0))").unwrap();
    run(test, "(defn waits [k] (swap! begun inc) (jobs/quick k))").unwrap();
    run(
        test,
        "(def t (spawn (binding [*pmap-limit* 2]
           (pmap waits [\"a\" \"b\" \"c\" \"d\" \"e\"]))))",
    )
    .unwrap();
    for begun in [2, 3, 4, 5, 5] {
        // What can go on does so meanwhile.
        for _ in 0..5 {
            run(test, "(source/fetch \"k\")").unwrap();
        }
        assert_eq!(run(test, "@begun").unwrap(), format!("{begun} : s64"));
        gate.add_permits(1);
    }
    let all = "[\"A\" \"B\" \"C\" \"D\" \"E\"] : (Vec string)";
    assert_eq!(run(test, "(join t)").unwrap(), all);
}

/// A replacement lasts as long as the task that made it, whatever happens to others.
#[test]
fn tasks_replace_imports() {
    let (mut test, gate) = with_gates();
    let test = &mut test;
    let run = |test: &mut Test, text: &str| eval_with_tasks(test, text);
    let task = "(spawn (let [m (str \"<\" 1)]
        (with-redefs [source/fetch (fn [k] (str m k))] (jobs/quick \"a\") (source/fetch \"b\"))))";
    run(test, &format!("(def t {task})")).unwrap();
    assert_eq!(run(test, "(source/fetch \"k\")").unwrap(), "\"<1k\" : string");
    assert!(run(test, "(quot 1 0)").is_err());
    assert!(run(test, "(do (source/pause 1) (quot 1 0))").is_err());
    assert_eq!(run(test, "(source/fetch \"k\")").unwrap(), "\"<1k\" : string");
    gate.add_permits(1);
    assert_eq!(run(test, "(join t)").unwrap(), "\"<1b\" : string");
    assert_eq!(run(test, "(source/fetch \"k\")").unwrap(), "\"K\" : string");
    run(test, &format!("(def t {task})")).unwrap();
    test.session.cancel_tasks();
    assert_eq!(run(test, "(source/fetch \"k\")").unwrap(), "\"K\" : string");
    // Also if it traps
    run(
        test,
        "(def t (spawn (with-redefs [source/fetch (fn [k] k)] (jobs/quick \"a\") (quot 1 0))))",
    )
    .unwrap();
    assert_eq!(run(test, "(source/fetch \"k\")").unwrap(), "\"k\" : string");
    gate.add_permits(1);
    assert_eq!(run(test, "(try-join t)").unwrap(), "(none) : (Option s64)");
    assert_eq!(run(test, "(source/fetch \"k\")").unwrap(), "\"K\" : string");
    assert!(failures(test).contains("division by zero"));
}

/// A session undoes what cancelled tasks and interrupted forms did.
#[test]
fn deferred_cleanup() {
    let (mut test, gate) = with_gates();
    let test = &mut test;
    let run = |test: &mut Test, text: &str| eval_with_tasks(test, text);
    run(test, "(def active (atom 0))").unwrap();
    let define = "(defn turn [k n]
        (swap! active inc)
        (defer (swap! active dec))
        (let [a (jobs/quick k)] (str a (source/fetch k) (quot 4 n))))";
    run(test, define).unwrap();
    let active = |test: &mut Test| run(test, "@active").unwrap();
    // It ends by itself.
    run(test, "(def t (spawn (turn \"a\" 2)))").unwrap();
    assert_eq!(active(test), "1 : s64");
    gate.add_permits(1);
    assert_eq!(run(test, "(join t)").unwrap(), "\"AA2\" : string");
    assert_eq!(active(test), "0 : s64");
    // The program, or whoever is at the prompt, cancels it.
    run(test, "(def t (spawn (turn \"a\" 2)))").unwrap();
    assert_eq!(run(test, "(do (cancel t) @active)").unwrap(), "0 : s64");
    run(test, "(def t (spawn (turn \"a\" 2)))").unwrap();
    assert_eq!(active(test), "1 : s64");
    test.session.cancel_tasks();
    assert_eq!(active(test), "0 : s64");
    // A trap ends a task like that too, before or after it waits.
    run(test, "(def t (spawn (turn \"a\" 0)))").unwrap();
    gate.add_permits(1);
    assert_eq!(run(test, "(try-join t)").unwrap(), "(none) : (Option string)");
    assert_eq!(active(test), "0 : s64");
    assert!(failures(test).contains("division by zero"));
    gate.add_permits(1);
    assert!(run(test, "(turn \"a\" 0)").is_err());
    assert_eq!(active(test), "0 : s64");
    run(test, "(defn early [n] (swap! active inc) (defer (swap! active dec)) (let [x (quot 4 n)] (source/fetch \"k\") x))").unwrap();
    assert!(run(test, "(early 0)").is_err());
    assert_eq!(active(test), "0 : s64");
    // A function that can't suspend keeps no record of its cleanup.
    run(test, "(defn steady [n] (swap! active inc) (defer (swap! active dec)) (quot 4 n))")
        .unwrap();
    assert!(run(test, "(steady 0)").is_err());
    assert_eq!(active(test), "1 : s64");
    test.session.check_memory().unwrap();
}

/// What a test leaves behind doesn't go on during the next one.
#[test]
fn tests_leave_no_tasks() {
    let mut test = Test::with_app(
        "(ns app (:require [abel.test :refer [deftest is]] [\"demo:wait/source\" :as source]))
         (deftest leaves-one (spawn (do (source/pause 1) (is (= 1 2)) unit)) (is (= 1 1)))
         (deftest fails-later (let [t (spawn (do (source/pause 1) (is (= 1 3)) unit))] (join t)))",
    );
    let tests = test.session.tests();
    let failed: Vec<_> = tests.iter().map(|(id, _)| test.session.run_test(*id).len()).collect();
    assert_eq!(failed, [0, 1]);
    assert!(!test.session.has_tasks());
    assert_eq!(test.shared.active.load(SeqCst), 0);
}

/// The other side of the streams, which waits for the host now and then.
const FLOWS: &str =
    "(ns flows (:require [\"demo:wait/source\" :as source] [\"demo:wait/flows\" :as w]))

(defn write-all ^(~> unit) [^(Writer string) writer ^string text]
  (when (not= text \"\")
    (source/pause 1)
    (when (write! writer (array (subs text 0 1))) (recur writer (subs text 1 (count (bytes text)))))))

(defn ^:export feed [text]
  (match (stream)
    (tuple writer reader) (do (spawn (write-all writer text)) reader)))

(defn ^:export drain [texts]
  (loop [n 0 all \"\"]
    (if (>= n 3)
      all
      (match (read! texts 1)
        (some items) (do (source/pause 1) (recur (inc n) (reduce str all items)))
        (none) all))))

(defn ^:export later [text]
  (match (promise)
    (tuple promise future)
      (do (spawn (source/pause 1) (deliver promise text) unit) future)))

(defn ^:export reply [text] (let [text (await text)] (source/pause 1) text))";

/// The programs that `tasks.rs` tries as components, at the prompt.
#[test]
fn streams_in_any_order() {
    const EXPECTED: [&str; 15] = [
        "x3x2x1",
        "x3x2x1",
        "abcd",
        "a1b true",
        "a1bc true",
        "",
        "",
        "abc",
        "whole",
        "l1l1",
        "l1",
        "r1",
        "r1",
        "s1",
        "ignored",
    ];
    let mut test = Test::for_world("flowing");
    let provider = component("flows-provider", FLOWS);
    test.session.host().add("flows", &provider).unwrap();
    let program = include_str!("suspend/streams.abel");
    if let Err(error) = test.session.load_file("app.abel", program) {
        panic!("{}", error.render(&test.session.compiler.sources, false));
    }
    for (number, expected) in EXPECTED.iter().enumerate() {
        let text = format!("(run {number})");
        test.calls();
        if expected.is_empty() {
            // It returns a stream to the component that writes it.
            let error = eval_with_tasks(&mut test, &text).unwrap_err();
            assert!(error.contains("non-numeric payload"), "{error}");
            continue;
        }
        // What the host does depends on how many calls it had, so each turn is different.
        for interrupted in 0..12 {
            test.shared.interrupted.store(interrupted, SeqCst);
            match eval_with_tasks(&mut test, &text) {
                Ok(found) => {
                    let found = found.trim_end_matches(" : string").trim_matches('"');
                    assert_eq!(found, *expected, "{number}, {interrupted}");
                }
                Err(error) => {
                    assert!(interrupted > 0, "{number}: {error}");
                    assert_eq!(error, "error: interrupted\n", "{number}, {interrupted}");
                }
            }
            test.shared.calls.store(0, SeqCst);
        }
        test.shared.interrupted.store(0, SeqCst);
    }
    test.session.cancel_tasks();
    test.session.check_memory().unwrap();
}
