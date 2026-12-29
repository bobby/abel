//! Behavior that only a session has: state, redefinition and recovery.

use abel_compiler::{Loader, NoExports};
use abel_session::{Error, Evaluated, Session};
use abel_syntax::read_all;
use std::time::Duration;

struct Files(&'static [(&'static str, &'static str)]);

impl Loader for Files {
    fn load(&self, namespace: &str) -> Result<Option<(String, String)>, String> {
        let file = self.0.iter().find(|(name, _)| *name == namespace);
        Ok(file.map(|(name, text)| (format!("{name}.abel"), text.to_string())))
    }
}

fn session(files: &'static [(&'static str, &'static str)]) -> Session {
    Session::new(Box::new(Files(files)), Box::new(NoExports)).unwrap()
}

/// Evaluates forms, returning the last result.
fn try_eval(session: &mut Session, text: &str) -> Result<Evaluated, Error> {
    let file = session.compiler.sources.add("test", text);
    let mut last = None;
    for form in read_all(file, text).unwrap() {
        last = Some(session.eval(&form)?);
    }
    Ok(last.unwrap())
}

fn eval(session: &mut Session, text: &str) -> String {
    match try_eval(session, text) {
        Ok(evaluated) => evaluated.to_string(),
        Err(error) => panic!("{}", error.render(&session.compiler.sources, false)),
    }
}

fn fail(session: &mut Session, text: &str) -> String {
    try_eval(session, text).unwrap_err().render(&session.compiler.sources, false)
}

fn broken(session: &mut Session, text: &str) -> Vec<String> {
    try_eval(session, text).unwrap().broken.into_iter().map(|(name, _)| name).collect()
}

#[test]
fn definitions_persist() {
    let s = &mut session(&[]);
    assert_eq!(eval(s, "(def x 40)"), "x : s64");
    assert_eq!(eval(s, "(defn f [y] (+ x y))"), "f : (Fn [s64] s64)");
    assert_eq!(eval(s, "(f 2)"), "42 : s64");
}

#[test]
fn failures_change_nothing() {
    let s = &mut session(&[]);
    eval(s, "(def x 1) (defn f [] x)");
    fail(s, "(def x (quot 1 0))");
    fail(s, "(def x (+ 1 true))");
    fail(s, "(def y (quot 1 0))");
    fail(s, "(defn f [] (+ x true))");
    assert_eq!(eval(s, "(f)"), "1 : s64");
    assert!(fail(s, "y").contains("unknown name `y`"));
}

#[test]
fn callers_see_a_new_definition_with_the_same_type() {
    let s = &mut session(&[]);
    eval(s, "(defn f [x] (+ x 1)) (defn g [x] (* 2 (f x)))");
    assert_eq!(eval(s, "(g 1)"), "4 : s64");
    assert_eq!(eval(s, "(defn f [x] (+ x 10)) (g 1)"), "22 : s64");
    // Recursive calls go to the new definition too.
    eval(s, "(defn h [n] (if (zero? n) 1 (h (dec n))))");
    assert_eq!(eval(s, "(defn h [n] (if (zero? n) 2 (h (dec n)))) (h 3)"), "2 : s64");
    assert_eq!(eval(s, "(def v 1) (defn use-v [] v) (def v 2) (use-v)"), "2 : s64");
}

#[test]
fn dependents_follow_a_change_of_type() {
    let s = &mut session(&[]);
    eval(s, "(defn f [] 1) (defn g [] (f)) (defn h [] (g)) (def kept (f))");
    assert!(broken(s, "(defn f [] 1.5)").is_empty());
    // Both were inferred again, although only `g` calls `f`.
    assert_eq!(eval(s, "(h)"), "1.5 : f64");
    // A value keeps what it was initialized with.
    assert_eq!(eval(s, "kept"), "1 : s64");
    // A function can become a value, and the reverse.
    assert_eq!(broken(s, "(def f 2)"), ["g"]);
    assert!(broken(s, "(defn f [] true)").is_empty());
    assert_eq!(eval(s, "(h)"), "true : bool");
}

#[test]
fn broken_dependents_are_listed_and_report_why() {
    let s = &mut session(&[]);
    eval(s, "(defn f [x] (+ x 1)) (defn g [x] (+ (f x) 1)) (defn top [] (g 1))");
    assert_eq!(broken(s, "(defn f [x y] (+ x y))"), ["g"]);
    for call in ["(g 1)", "(top)"] {
        let error = fail(s, call);
        assert!(error.contains("`g` can't run because it no longer type-checks"), "{error}");
        assert!(error.contains("`f` needs 2 arguments, found 1"), "{error}");
    }
    // Fixing either side repairs it.
    assert!(broken(s, "(defn f [x] (* x 10))").is_empty());
    assert_eq!(eval(s, "(top)"), "11 : s64");
    broken(s, "(defn f [x y] (+ x y))");
    assert_eq!(eval(s, "(defn g [x] (f x x)) (top)"), "2 : s64");
}

#[test]
fn mutual_recursion_can_be_redefined() {
    let s = &mut session(&[]);
    eval(s, "(defn odd? [^s64 n] false) (defn even? [^s64 n] (if (zero? n) true (odd? (dec n))))");
    eval(s, "(defn odd? [^s64 n] (if (zero? n) false (even? (dec n))))");
    assert_eq!(eval(s, "(even? 100001)"), "false : bool");
    assert_eq!(eval(s, "(even? 100000)"), "true : bool");
}

#[test]
fn a_session_survives_traps_and_interrupts() {
    let s = &mut session(&[]);
    eval(s, "(def x 7) (defn deep ^s64 [^s64 n] (+ 1 (deep n)))");
    assert!(fail(s, "(quot x 0)").contains("division by zero"));
    assert!(fail(s, "(deep 1)").contains("stack overflow"));
    let engine = s.engine().clone();
    let interrupter = std::thread::spawn(move || {
        std::thread::sleep(Duration::from_millis(50));
        engine.increment_epoch();
    });
    assert!(
        fail(s, "(loop [i 0] (if (< i 0) i (recur (wrapping-add i 0))))").contains("interrupted")
    );
    interrupter.join().unwrap();
    assert_eq!(eval(s, "(+ x 1)"), "8 : s64");
}

#[test]
fn many_evaluations() {
    let s = &mut session(&[]);
    eval(s, "(def t0 0)");
    for i in 1..300 {
        eval(s, &format!("(defn f{i} [x] (+ x {i})) (def t{i} (f{i} t{}))", i - 1));
    }
    assert_eq!(eval(s, "t299"), format!("{} : s64", 299 * 300 / 2));
}

const SHOP: &[(&str, &str)] = &[
    ("shop.tax", "(ns shop.tax)\n(def rate 20)\n(defn tax [cents] (quot (* cents rate) 100))"),
    (
        "shop.price",
        "(ns shop.price \"Prices.\" (:require [shop.tax :as t :refer [rate]]))
         (defn total [cents] (+ cents (t/tax cents)))
         (defn percent [] rate)",
    ),
    ("a", "(ns a (:require b))\n(defn f [] (b/g))"),
    ("b", "(ns b (:require [c :as x]))\n(defn g [] 1)"),
    ("c", "(ns c (:require [a]))"),
    ("wrong", "(ns other)"),
    ("nameless", "(defn f [] 1)"),
    ("late", "(ns late)\n(defn early [] (later))\n(defn later [] 5)\n(def v (early))"),
];

#[test]
fn namespaces() {
    let s = &mut session(SHOP);
    assert_eq!(eval(s, "(ns user (:require [shop.price :as p]))"), "in user");
    assert_eq!(eval(s, "(p/total 1000)"), "1200 : s64");
    assert_eq!(eval(s, "(shop.price/percent)"), "20 : s64");
    // Only what is required can be used.
    let error = fail(s, "(shop.tax/tax 1)");
    assert!(error.contains("add `[shop.tax]` to `:require`"), "{error}");
    assert!(fail(s, "(p/totl 1)").contains("did you mean `p/total`?"));
    assert!(fail(s, "(q/total 1)").contains("unknown namespace `q`"));
    assert_eq!(eval(s, "(ns elsewhere) (def x 1) (ns user) 1"), "1 : s64");
    assert!(fail(s, "x").contains("unknown name `x`"));
    // Files can use definitions that come later.
    assert_eq!(eval(s, "(ns user (:require [late])) late/v"), "5 : s64");
}

#[test]
fn namespace_errors() {
    let s = &mut session(SHOP);
    let error = fail(s, "(ns user (:require [a]))");
    assert!(error.contains("namespaces require each other in a cycle"), "{error}");
    for file in ["b.abel:1", "c.abel:1", "a.abel:1"] {
        assert!(error.contains(file), "{file}: {error}");
    }
    assert!(fail(s, "(ns user (:require [none]))").contains("can't find the namespace `none`"));
    assert!(fail(s, "(ns user (:require [wrong]))").contains("expected the namespace `wrong`"));
    assert!(fail(s, "(ns user (:require [nameless]))").contains("must start with `(ns nameless)`"));
    let refer = "(ns user (:require [shop.tax :refer [nope]]))";
    assert!(fail(s, refer).contains("`shop.tax` has no `nope`"));
    let wit = "(ns user (:require [\"wasi:clocks/monotonic-clock\" :as clock]))";
    assert!(fail(s, wit).contains("isn't supported yet"));
    // The namespace still works afterwards.
    assert_eq!(eval(s, "(+ 1 1)"), "2 : s64");
}

/// Dependents are recompiled before the new value is known, so a trap must bring back
/// their old code as well.
#[test]
fn a_trap_restores_dependents() {
    let s = &mut session(&[("bad", "(ns bad)\n(def v (quot 1 0))")]);
    eval(s, "(def x 1.5) (defn big? [] (> x 1.0)) (defn positive? [] (pos? x))");
    assert_eq!(eval(s, "(positive?)"), "true : bool");
    // This changes the type of `x`, so `positive?` is recompiled and `big?` breaks.
    assert!(fail(s, "(def x (quot 1 0))").contains("division by zero"));
    assert_eq!(eval(s, "(positive?)"), "true : bool");
    assert_eq!(eval(s, "(big?)"), "true : bool");
    // A namespace that fails to load isn't entered.
    assert!(fail(s, "(ns other (:require [bad]))").contains("division by zero"));
    assert_eq!(s.compiler.namespace(), "user");
    assert_eq!(eval(s, "(big?)"), "true : bool");
}
