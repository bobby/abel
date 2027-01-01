//! `abel.time` and `abel.random`, in a session and in a component.

use abel_compiler::{Compiler, NoLoader};
use abel_session::{Error, MacroHost, Program, Session};
use abel_syntax::read_all;
use abel_wit::Packages;
use wasmtime::component::Val;

const REQUIRE: &str = "(ns user (:require [abel.time :as time] [abel.random :as random]))";

/// Evaluates expressions that are strings in both ways.
fn both(definitions: &str, cases: &[&str]) -> [Vec<String>; 2] {
    let mut session = Session::new(Box::new(NoLoader), Packages::wasi()).unwrap();
    let mut eval = |text: &str| {
        let file = session.compiler.sources.add("test", text);
        let mut last = String::new();
        for form in read_all(file, text).unwrap() {
            let found = session.eval(&form);
            last = found
                .unwrap_or_else(|e| panic!("{}", e.render(&session.compiler.sources, false)))
                .typed();
            session.check_memory().unwrap_or_else(|e| panic!("{text}: {e}"));
        }
        last
    };
    eval(REQUIRE);
    eval(definitions);
    let here = cases.iter().map(|case| {
        let printed = eval(case);
        let text = printed.strip_suffix("\" : string").and_then(|t| t.strip_prefix('"'));
        text.unwrap_or_else(|| panic!("{printed}")).to_owned()
    });
    let here = here.collect();

    let mut text = format!("{REQUIRE}\n{definitions}\n");
    for (i, case) in cases.iter().enumerate() {
        text += &format!("(defn ^:export case-{i} ^(~> string) [] {case})\n");
    }
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(Packages::wasi()));
    compiler.macros = Box::new(MacroHost::new().unwrap());
    if let Err(errors) = compiler.load_file("app.abel", &text) {
        let all = errors.iter().map(|e| e.render(&compiler.sources, false));
        panic!("{}", all.collect::<String>());
    }
    let built = Packages::wasi().build(&compiler).unwrap_or_else(|e| panic!("{e:?}"));
    let program = Program::new(&built.bytes).unwrap();
    let there = (0..cases.len()).map(|i| match program.invoke(&format!("case-{i}"), &[], None) {
        Ok(Some(Val::String(text))) => text,
        Ok(other) => panic!("{other:?}"),
        Err(error) => panic!("{}", error.render(&Default::default(), false)),
    });
    [here, there.collect()]
}

fn check(definitions: &str, cases: &[(&str, &str)]) {
    let sources: Vec<_> = cases.iter().map(|(source, _)| *source).collect();
    for found in both(definitions, &sources) {
        for ((source, expected), found) in cases.iter().zip(found) {
            assert_eq!(found, *expected, "{source}");
        }
    }
}

#[test]
fn calculations() {
    let at = "(defn at [^s64 s ^u32 n] (time/->Instant s n))
              (defn show [^time/Instant i] (str (:seconds i) \" \" (:nanoseconds i)))";
    check(
        at,
        &[
            (
                "(str (= (time/ms 60000) (time/seconds 60) ) (= (time/minutes 1) (time/seconds 60)))",
                "truetrue",
            ),
            ("(show (time/plus (at 1 999999999) (time/->Duration 1)))", "2 0"),
            ("(show (time/plus (at -1 500000000) (time/ms 1700)))", "1 200000000"),
            ("(show (time/minus (at 1 0) (time/->Duration 1)))", "0 999999999"),
            ("(show (time/minus (at 0 500000000) (time/ms 1500)))", "-1 0"),
            (
                "(str (time/between (at 1 900000000) (at 3 100000000)))",
                "(some (->Duration 1200000000))",
            ),
            (
                "(str (none? (time/between (at 3 1) (at 3 0))) (time/between (at 3 1) (at 3 1)))",
                "true(some (->Duration 0))",
            ),
            (
                "(str (time/before? (at 1 5) (at 2 0)) (time/before? (at 1 5) (at 1 5)) (time/after? (at 1 6) (at 1 5)))",
                "truefalsetrue",
            ),
        ],
    );
}

/// Expected values are from Python's `datetime`, and beyond its years from the calendar's
/// period of 400 years.
#[test]
fn instants_as_text() {
    check(
        "(defn text [^s64 s ^u32 n] (time/format (time/->Instant s n)))",
        &[
            ("(text 0 0)", "1970-01-01T00:00:00Z"),
            ("(text -1 999000000)", "1969-12-31T23:59:59.999Z"),
            ("(text 951782400 1000)", "2000-02-29T00:00:00.000001Z"),
            ("(text 4107542399 1)", "2100-02-28T23:59:59.000000001Z"),
            ("(text 4107542400 0)", "2100-03-01T00:00:00Z"),
            ("(text 1798650000 120000000)", "2026-12-30T17:00:00.120Z"),
            ("(text -62135596800 0)", "0001-01-01T00:00:00Z"),
            ("(text -62167219200 0)", "0000-01-01T00:00:00Z"),
            ("(text -62167219201 0)", "-0001-12-31T23:59:59Z"),
            ("(text 253402300800 0)", "+10000-01-01T00:00:00Z"),
        ],
    );
}

#[test]
fn clocks() {
    let before = std::time::SystemTime::now();
    let found = both(
        "(defn slow ^(~> s64) [] (time/sleep (time/minutes 5)) 1)
         (defn measure ^time/Duration [^time/Mark start] (time/since start))",
        &[
            "(str (:seconds (time/now)))",
            "(let [start (time/mark)]
               (time/sleep (time/ms 20))
               (let [passed (measure start)]
                 (str (>= (:nanoseconds passed) (:nanoseconds (time/ms 20)))
                      (< (:nanoseconds passed) (:nanoseconds (time/minutes 1))))))",
            // A timeout.
            "(select [x (slow)] (str x) [_ (time/sleep (time/ms 5))] \"too late\")",
            "(select [_ (time/sleep (time/ms 5000))] \"too late\" [x (+ 1 1)] (str x))",
            // They sleep at the same time.
            "(let [start (time/mark)]
               (with-scope
                 (let [all (map (fn [_] (spawn (time/sleep (time/ms 200)))) (range 20))]
                   (reduce (fn [_ task] (join task)) unit all)))
               (str (< (:nanoseconds (time/since start)) (:nanoseconds (time/ms 2000)))))",
        ],
    );
    let since =
        |time: std::time::SystemTime| time.duration_since(std::time::UNIX_EPOCH).unwrap().as_secs();
    let known = since(before)..=since(std::time::SystemTime::now());
    for found in found {
        assert!(known.contains(&found[0].parse().unwrap()), "{}", found[0]);
        assert_eq!(found[1..], ["truetrue", "too late", "2", "true"]);
    }
}

#[test]
fn random_values() {
    let definitions = "
        (defn all? ^bool [f ^s64 n] (loop [i 0] (cond (= i n) true (f) (recur (inc i)) :else false)))
        ;; How often each of some numbers comes.
        (defn counts [^s64 n ^s64 times]
          (loop [i 0 found (into [] (map (fn [_] 0) (range n)))]
            (if (= i times) found (recur (inc i) (let [at (random/rand-int n)] (assoc found at (inc (nth found at))))))))";
    check(
        definitions,
        &[
            (
                "(str (all? (fn [] (let [x (random/rand)] (and (>= x 0.0) (< x 1.0)))) 1000))",
                "true",
            ),
            // The probability that this fails is less than 1e-9.
            (
                "(let [found (counts 5 5000)] (str (reduce + 0 found) (every? (fn [n] (and (> n 800) (< n 1200))) found)))",
                "5000true",
            ),
            (
                "(str (random/rand-int 1) (random/rand-int 0) (all? (fn [] (let [x (random/rand-int -3)] (and (<= x 0) (> x -3)))) 100))",
                "00true",
            ),
            (
                "(str (all? (fn [] (contains? #{\"a\" \"b\"} (random/rand-nth [\"a\" \"b\"]))) 50) (random/rand-nth (array \"c\")))",
                "truec",
            ),
            (
                "(let [all (into [] (map (fn [n] (str n)) (range 100))) mixed (random/shuffle all)]
                (str (= all mixed) (= (into #{} all) (into #{} mixed)) (count mixed)))",
                "falsetrue100",
            ),
            (
                "(str (random/shuffle #{1}) (= (random/shuffle (slice [1] 1 1)) (slice [1] 1 1)))",
                "[1]true",
            ),
        ],
    );
}

/// A task that a failed form started goes on. It can hold values of types that the failure removed, so
/// nothing may take their place.
#[test]
fn tasks_keep_what_a_failed_form_defined() {
    let mut session = Session::new(Box::new(NoLoader), Packages::wasi()).unwrap();
    let eval = |session: &mut Session, text: &str| {
        let file = session.compiler.sources.add("test", text);
        let form = read_all(file, text).unwrap().remove(0);
        let result = session.eval(&form);
        session.check_memory().unwrap_or_else(|e| panic!("{text}: {e}"));
        result
    };
    for text in [
        "(ns user (:require [abel.time :as time]))",
        "(def ^(Atom string) kept (atom \"\"))",
        "(defmacro all [& forms] (ok `(do ~@forms)))",
    ] {
        eval(&mut session, text).unwrap();
    }
    let failing = "(all
        (defrecord Gone [^string name ^(Array string) more])
        (defn start [] (let [gone (->Gone (str \"n\" 1) (array (str \"m\" 2)))]
          (spawn (do (time/sleep (time/ms 30)) (reset! kept (str (:name gone) (count (:more gone))))))
          1))
        (let [n (start)] (time/sleep (time/ms 1)) (quot n 0)))";
    let Err(Error::Trap(_)) = eval(&mut session, failing) else { panic!("it works") };
    assert!(session.has_tasks());
    // This would get the number of the type that is gone.
    eval(&mut session, "(defrecord Other [^s64 a ^s64 b ^s64 c])").unwrap();
    eval(&mut session, "(def other (->Other 1 2 3))").unwrap();
    assert!(eval(&mut session, "(quot 1 0)").is_err());
    eval(&mut session, "(time/sleep (time/ms 60))").unwrap();
    assert!(!session.has_tasks());
    assert_eq!(eval(&mut session, "@kept").unwrap().to_string(), "\"n11\"");
}
