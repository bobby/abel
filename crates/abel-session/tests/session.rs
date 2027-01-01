//! Behavior that only a session has: state, redefinition and recovery.

use abel_compiler::Loader;
use abel_session::{Error, Evaluated, Session};
use abel_syntax::read_all;
use abel_wit::Packages;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

struct Files(&'static [(&'static str, &'static str)]);

impl Loader for Files {
    fn load(&self, namespace: &str) -> Result<Option<(String, String)>, String> {
        let file = self.0.iter().find(|(name, _)| *name == namespace);
        Ok(file.map(|(name, text)| (format!("{name}.abel"), text.to_string())))
    }
}

fn session(files: &'static [(&'static str, &'static str)]) -> Session {
    Session::new(Box::new(Files(files)), Packages::default()).unwrap()
}

/// Evaluates forms, returning the last result.
fn try_eval(session: &mut Session, text: &str) -> Result<Evaluated, Error> {
    let file = session.compiler.sources.add("test", text);
    let mut last = None;
    for form in read_all(file, text).unwrap() {
        let result = session.eval(&form);
        session.check_memory().unwrap_or_else(|problems| panic!("{form}: {problems}"));
        last = Some(result?);
    }
    Ok(last.unwrap())
}

fn eval(session: &mut Session, text: &str) -> String {
    match try_eval(session, text) {
        Ok(evaluated) => evaluated.typed(),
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
    let interrupter = s.interrupter();
    let stopped = Arc::new(AtomicBool::new(false));
    let is_stopped = stopped.clone();
    let thread = std::thread::spawn(move || {
        // The first may come before the evaluation has started.
        while !is_stopped.load(Ordering::Relaxed) {
            std::thread::sleep(Duration::from_millis(50));
            interrupter.interrupt();
        }
    });
    assert!(
        fail(s, "(loop [i 0] (if (< i 0) i (recur (wrapping-add i 0))))").contains("interrupted")
    );
    stopped.store(true, Ordering::Relaxed);
    thread.join().unwrap();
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
    (
        "ordered",
        "(ns ordered)
         (def all (conj names (greet \"b\")))
         (def names (array (greet \"a\")))
         (defn greet [n] (str prefix n))
         (def prefix (str \"hello\" \" \"))",
    ),
    ("cyclic", "(ns cyclic)\n(def a (f))\n(defn f [] (str b \"\"))\n(def b (str a \"\"))"),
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
    let all = eval(s, "(ns user (:require [ordered])) ordered/all");
    assert_eq!(all, "(array \"hello a\" \"hello b\") : (Array string)");
    let error = fail(s, "(ns user (:require [cyclic]))");
    assert!(error.contains("the value of `a` depends on itself"), "{error}");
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
    assert!(fail(s, wit).contains("can't find the WIT interface"));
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

#[test]
fn records_can_be_redefined() {
    let s = &mut session(&[]);
    assert_eq!(eval(s, "(defrecord Item [^string name ^s64 cents])"), "Item : type");
    eval(s, "(def pen (->Item \"pen\" 120)) (defn cents [^Item i] (:cents i))");
    eval(s, "(defrecord Cart [^(Array Item) items])");
    eval(s, "(defn total [^Cart c] (cents (nth (:items c) 0)))");
    // The same definition again changes nothing.
    assert!(broken(s, "(defrecord Item [^string name ^s64 cents])").is_empty());
    assert_eq!(eval(s, "(cents pen)"), "120 : s64");
    // Another one makes a new type, and what used the old one follows it.
    assert!(broken(s, "(defrecord Item [^string name ^s64 cents ^bool new?])").is_empty());
    assert_eq!(eval(s, "pen"), "(->Item \"pen\" 120) : old Item");
    assert_eq!(eval(s, "(cents (->Item \"ink\" 5 true))"), "5 : s64");
    assert_eq!(eval(s, "(total (->Cart (array (->Item \"ink\" 7 true))))"), "7 : s64");
    let error = fail(s, "(cents pen)");
    assert!(error.contains("expected `Item`, found `old Item`"), "{error}");
    // Removing a field breaks what reads it, and callers that would pass the new type.
    assert_eq!(broken(s, "(defrecord Item [^string name])"), ["cents", "total"]);
    assert!(broken(s, "(defrecord Item [^string name ^s64 cents])").is_empty());
    assert_eq!(eval(s, "(cents (->Item \"a\" 1))"), "1 : s64");
}

#[test]
fn variants_can_be_redefined() {
    let s = &mut session(&[]);
    eval(s, "(defvariant Shape (circle [^s64 radius]) (square [^s64 side]))");
    eval(s, "(defn size [s] (match s (circle r) r (square a) a))");
    assert_eq!(eval(s, "(size (square 3))"), "3 : s64");
    // The function doesn't cover the new case.
    let evaluated =
        try_eval(s, "(defvariant Shape (circle [^s64 radius]) (square [^s64 side]) (dot))")
            .unwrap();
    assert_eq!(evaluated.broken[0].0, "size");
    assert!(evaluated.broken[0].1[0].message.contains("doesn't cover `(dot)`"));
    eval(s, "(defn size [s] (match s (circle r) r (square a) a (dot) 0))");
    assert_eq!(eval(s, "(size (dot))"), "0 : s64");
    // A case that is gone can be used for something else.
    broken(s, "(defvariant Shape (circle [^s64 radius]) (dot))");
    assert_eq!(eval(s, "(defn square [x] (* x x)) (square 3)"), "9 : s64");
    assert!(fail(s, "(defn dot [] 1)").contains("`dot` is already a case of `Shape`"));
}

const TYPES: &[(&str, &str)] = &[
    (
        "files",
        "(ns files)
         (defn count-all ^s64 [^Folder f]
           (loop [i 0 n 0]
             (if (= i (count (:entries f)))
               n
               (recur (inc i)
                 (+ n (match (nth (:entries f) i) (file _) 1 (folder g) (count-all g)))))))
         (defrecord Folder [^string name ^(Array Entry) entries])
         (defvariant Entry (file [^string name]) (folder [^Folder folder]))",
    ),
    ("broken", "(ns broken)\n(defrecord A [^B b])\n(defrecord B [^Missing c])\n(defn f [^A a] a)"),
];

/// Types in a file can refer to each other in any order, and be used elsewhere.
#[test]
fn types_across_namespaces() {
    let s = &mut session(TYPES);
    eval(s, "(ns user (:require [files :as f :refer [Entry]]))");
    eval(
        s,
        "(def tree (f/->Folder \"a\" (array (f/file \"b\") (folder (f/->Folder \"c\"
               (array (file \"d\") (file \"e\")))))))",
    );
    assert_eq!(eval(s, "(f/count-all tree)"), "3 : s64");
    assert_eq!(eval(s, "(match (f/file \"x\") (file n) n (f/folder _) \"\")"), "\"x\" : string");
    assert_eq!(
        eval(s, "(defn g [^f/Folder x ^Entry e] (:name x)) (g tree (file \"\"))"),
        "\"a\" : string"
    );
    let error = fail(s, "(ns user (:require [broken]))");
    assert!(error.contains("unknown type `Missing`"), "{error}");
    assert_eq!(error.matches("error:").count(), 1, "{error}");
}

#[test]
fn values_with_data_can_be_replaced() {
    let s = &mut session(&[]);
    eval(s, "(def xs (array \"a\" (str \"b\" \"c\"))) (defn first-x [] (nth xs 0))");
    let evaluated = eval(s, "(def xs (array (str \"z\" \"!\"))) (first-x)");
    assert_eq!(evaluated, "\"z!\" : string");
    // The type changes, and then it is no value at all.
    broken(s, "(def xs (some (str \"y\" \"\")))");
    broken(s, "(defn xs [] 1)");
    eval(s, "(def f (let [t (str \"a\" \"b\")] (fn [^s64 n] (subs t 0 n))))");
    assert_eq!(eval(s, "(f 1)"), "\"a\" : string");
    assert_eq!(eval(s, "(def f 1) f"), "1 : s64");
}

/// What is printed evaluates to the same value, wherever syntax for it exists.
#[test]
fn printed_values_can_be_read() {
    let s = &mut session(TYPES);
    eval(s, "(ns user (:require [files :as f]))");
    eval(s, "(defrecord Item [^string name ^(Option f64) weight])");
    eval(
        s,
        "(defvariant Shape (dot) (circle [^Item item ^f32 radius]) (group [^(Array Shape) shapes]))",
    );
    for text in [
        "\"tab\\t quote\\\" slash\\\\ λ\" : string",
        "\\newline : char",
        "##-Inf : f64",
        "(tuple \\space -5 1e300 true) : (Tuple char s64 f64 bool)",
        "(->Item \"a\" (some -0.5)) : Item",
        "(group (array (dot) (circle (->Item \"\" (none)) 1.5) (group (array)))) : Shape",
        "(f/->Folder \"x\" (array (f/file \"y\"))) : Folder",
        "(some (ok (array 1 2))) : (Option (Result (Array s64) string))",
    ] {
        let (value, ty) = text.rsplit_once(" : ").unwrap();
        // Results that don't show their whole type need an annotation.
        let form = match ty.contains("Result") {
            true => format!("(let [^{ty} x {value}] x)"),
            false => value.to_owned(),
        };
        assert_eq!(eval(s, &form), text);
    }
    // Elsewhere, the same value has another name.
    assert_eq!(
        eval(s, "(def folder (f/->Folder \"x\" (array))) folder"),
        "(f/->Folder \"x\" (array)) : Folder"
    );
    assert_eq!(eval(s, "(ns files) (->Folder \"x\" (array))"), "(->Folder \"x\" (array)) : Folder");
    assert_eq!(eval(s, "inc"), "#<function> : (Fn [s64] s64)");
}

#[test]
fn large_values_are_cut_short() {
    let s = &mut session(&[]);
    eval(
        s,
        "(defn numbers [^s64 n] (loop [i 0 all (array)] (if (= i n) all (recur (inc i) (conj all i)))))",
    );
    let numbers = eval(s, "(numbers 1000)");
    assert!(numbers.starts_with("(array 0 1 2 "), "{numbers}");
    assert!(numbers.ends_with(" 98 99 #<900 more>) : (Array s64)"), "{numbers}");
    let whole = eval(s, "(numbers 100)");
    assert!(whole.ends_with(" 98 99) : (Array s64)"), "{whole}");
    // Many short arrays are too much as well.
    let rows = "(loop [i 0 all (array)] (if (= i 90) all (recur (inc i) (conj all (numbers 90)))))";
    let rows = eval(s, rows);
    assert!(rows.len() < 10_000 && rows.contains(" more>) #<"), "{}", rows.len());
    eval(s, "(defvariant List (empty) (cons [^s64 first ^List rest]))");
    eval(s, "(defn list ^List [^s64 n ^List l] (if (= n 0) l (list (dec n) (cons n l))))");
    let list = eval(s, "(list 100000 (empty))");
    assert!(list.starts_with("(cons 1 (cons 2 ") && list.contains(" (cons 50 #<...>))"), "{list}");
    let text = "(loop [i 0 s \"λ\"] (if (= i 15) s (recur (inc i) (str s s))))";
    let text = eval(s, text);
    assert!(text.ends_with("λ\" #<55536 more bytes> : string"), "{}", &text[text.len() - 60..]);
}

/// What is left out can't be mistaken for a part of the value.
#[test]
fn what_the_prompt_shows_can_be_read() {
    let s = &mut session(&[]);
    let mut show = |text: &str| try_eval(s, text).unwrap().to_string();
    assert_eq!(show("[1 2]"), "[1 2]");
    assert_eq!(show("(println \"; a\")"), "unit");
    assert_eq!(show("\"a ; b\""), "\"a ; b\"");
    assert_eq!(show("(def x (u8 1))"), "; x : u8");
    assert_eq!(show("(defrecord R [^s64 n])"), "; R : type");
    assert_eq!(show("(ns other)"), "; in other");
    for (code, end) in [
        ("(range 200)", " 99 #<100 more>]"),
        ("(into #{} (range 200))", " #<100 more>}"),
        ("(into {} (map (fn [n] (tuple n n)) (range 200)))", ", #<100 more>}"),
        ("inc", "#<function>"),
        ("(atom inc)", "(atom #<function>)"),
    ] {
        let shown = show(code);
        assert!(shown.ends_with(end), "{shown}");
        let file = abel_syntax::Sources::default().add("", &*shown);
        assert!(read_all(file, &shown).is_err(), "{shown}");
    }
}

#[test]
fn a_type_is_shown_on_request() {
    let s = &mut session(&[]);
    s.compiler.keep_last = true;
    let show = |s: &mut Session, text: &str| try_eval(s, text).unwrap().to_string();
    assert_eq!(show(s, "[(u8 1)] (type *1)"), "(Vec u8)");
    assert_eq!(show(s, "*1"), "[1]");
    assert_eq!(show(s, "(def n (atom 0)) (type (swap! n inc))"), "s64");
    assert_eq!(show(s, "@n"), "0");
    assert_eq!(
        show(s, "(defn twice [x] (+ x x)) (type twice)"),
        "(Fn [a] a) ; where a is a number"
    );
    assert_eq!(show(s, "(type (defn add [a b] (+ a b)))"), "(Fn [a a] a) ; where a is a number");
    assert!(fail(s, "(add 1 2)").contains("unknown name `add`"));
    assert!(fail(s, "(type (+ 1 true))").contains("expected a number"));
    assert!(fail(s, "(type (ns other))").contains("this has no type"));
    assert_eq!(show(s, "(defn type [x] (inc x)) (type 1)"), "2");
}

#[test]
fn generic_functions_across_forms() {
    let s = &mut session(&[]);
    assert_eq!(eval(s, "(defn add [a b] (+ a b))"), "add : (Fn [a a] a), where a is a number");
    let ty = eval(s, "(defn index-of [xs x] (loop [i 0] (if (= (nth xs i) x) i (recur (inc i)))))");
    assert_eq!(
        ty,
        "index-of : (Fn [a b] s64), where a is a `Vec` or `Array` of b and b works with `=`"
    );
    assert_eq!(eval(s, "(defrecord Pair [^a x ^b y])"), "Pair : type");
    assert_eq!(eval(s, "(defn pair [x y] (->Pair x y))"), "pair : (Fn [a b] (Pair a b))");
    assert_eq!(eval(s, "(def p (pair (add 1 2) \"three\"))"), "p : (Pair s64 string)");
    assert!(eval(s, "(pair p p)").ends_with(" : (Pair (Pair s64 string) (Pair s64 string))"));
    // Both specializations of a definition with the same type are replaced.
    eval(s, "(defn double [x] (add x x)) (def f (fn [^s64 x] (double x)))");
    assert_eq!(
        eval(s, "(tuple (double 4) (double 1.5) (f 4))").split(" : ").next(),
        Some("(tuple 8 3.0 8)")
    );
    eval(s, "(defn add [a b] (- (* 10 a) b))");
    assert_eq!(
        eval(s, "(tuple (double 4) (double 1.5) (f 4))").split(" : ").next(),
        Some("(tuple 36 13.5 36)")
    );
}

#[test]
fn a_generic_function_can_change_its_type() {
    let s = &mut session(&[]);
    eval(
        s,
        "(defn wrap [x] (some x)) (defn twice [x] (wrap (wrap x))) (defn top [] (twice \"a\"))",
    );
    assert_eq!(eval(s, "(top)"), "(some (some \"a\")) : (Option (Option string))");
    eval(s, "(defn wrap [x] (array x x))");
    assert_eq!(
        eval(s, "(top)"),
        "(array (array \"a\" \"a\") (array \"a\" \"a\")) : (Array (Array string))"
    );
    // One that only works for numbers breaks the use with a string, but not `twice`.
    assert_eq!(broken(s, "(defn wrap [x] (+ x 1))"), ["top"]);
    assert_eq!(eval(s, "(twice (u8 1))"), "3 : u8");
    assert!(fail(s, "(top)").contains("expected a number, found `string`"));
    assert_eq!(broken(s, "(defn wrap [x y] x)"), ["twice", "top"]);
    assert!(fail(s, "(twice 1)").contains("`wrap` needs 2 arguments, found 1"));
    // A type that no specialization had before can't run either.
    let error = fail(s, "(twice 1.5)");
    assert!(error.contains("`twice` can't run"), "{error}");
    assert!(broken(s, "(defn wrap [x] x)").is_empty());
    assert_eq!(eval(s, "(twice true)"), "true : bool");
    assert_eq!(eval(s, "(top)"), "\"a\" : string");
    // It can stop being generic, and become so again.
    eval(s, "(defn wrap [^string x] (byte-count x))");
    assert!(fail(s, "(top)").contains("no longer type-checks"));
    eval(s, "(defn wrap [x] x)");
    assert_eq!(eval(s, "(tuple (twice 1) (top))"), "(tuple 1 \"a\") : (Tuple s64 string)");
}

#[test]
fn a_trap_restores_specializations() {
    let s = &mut session(&[]);
    eval(s, "(defn id [x] x) (def x (id 1))");
    assert!(fail(s, "(def y (quot (id (u8 1)) (id (u8 0))))").contains("division by zero"));
    assert_eq!(eval(s, "(id (u8 7))"), "7 : u8");
    fail(s, "(id (tuple 1 (quot 1 0)))");
    assert_eq!(eval(s, "(id (tuple 1 2))"), "(tuple 1 2) : (Tuple s64 s64)");
}

#[test]
fn endless_specialization_is_reported() {
    let s = &mut session(&[]);
    eval(s, "(defn step [x] unit) (defn run [x] (step (some x)))");
    assert_eq!(eval(s, "(run 1)"), "unit : unit");
    let error = fail(s, "(defn step [x] (run x))");
    assert!(error.contains("is needed for endlessly many types"), "{error}");
    let error = fail(s, "(defn step [x] (run (tuple x x)))");
    assert!(error.contains("is needed for endlessly many types"), "{error}");
    // The old definitions still work.
    assert_eq!(eval(s, "(run \"a\")"), "unit : unit");
}

#[test]
fn generic_functions_that_call_each_other() {
    let s = &mut session(&[(
        "lists",
        "(ns lists)
         (defvariant Chain (end) (link [^a first ^Chain rest]))
         (defn evens [xs] (match xs (end) (end) (link x more) (link x (odds more))))
         (defn odds [xs] (match xs (end) (end) (link _ more) (evens more)))",
    )]);
    eval(s, "(ns user (:require [lists :refer [Chain evens odds]]))");
    eval(s, "(def xs (link 1 (link 2 (link 3 (end)))))");
    assert_eq!(eval(s, "(evens xs)"), "(link 1 (link 3 (end))) : (Chain s64)");
    assert_eq!(
        eval(s, "(odds (link \"a\" (link \"b\" (end))))"),
        "(link \"b\" (end)) : (Chain string)"
    );
}

#[test]
fn suspension_is_part_of_a_type() {
    let s = &mut session(&[]);
    assert_eq!(eval(s, "(defn fetch ^(~> s64) [^s64 x] x)"), "fetch : (Fn [s64] (~> s64))");
    assert_eq!(eval(s, "(defn twice [x] (fetch (fetch x)))"), "twice : (Fn [s64] (~> s64))");
    assert_eq!(
        eval(s, "(defn hold [^s64 x] (fn [] (fetch x)))"),
        "hold : (Fn [s64] (Fn [] (~> s64)))"
    );
    // What is only returned isn't generic for the sake of suspension alone.
    assert_eq!(
        eval(s, "(defn adder [^s64 n] (fn [^s64 x] (+ x n)))"),
        "adder : (Fn [s64] (Fn [s64] s64))"
    );
    assert_eq!(
        eval(s, "(defn apply [f x] (f x))"),
        "apply : (Fn [(Fn [a] b) a] b), which suspends if a function it is given does"
    );
    assert_eq!(eval(s, "(defn go [x] (apply fetch x))"), "go : (Fn [s64] (~> s64))");
    assert_eq!(eval(s, "(defn stay ^s64 [^s64 x] (apply inc x))"), "stay : (Fn [s64] s64)");
    eval(s, "(defn compose [f g] (fn [x] (f (g x))))");
    eval(s, "(defn first-only [^s64 x] ((compose fetch inc) x))");
    assert_eq!(eval(s, "first-only").split(" : ").nth(1), Some("(Fn [s64] (~> s64))"));
    eval(s, "(defn second-only [^s64 x] ((compose inc fetch) x))");
    assert_eq!(eval(s, "second-only").split(" : ").nth(1), Some("(Fn [s64] (~> s64))"));
    eval(s, "(defn neither [^s64 x] ((compose inc dec) x))");
    assert_eq!(eval(s, "neither").split(" : ").nth(1), Some("(Fn [s64] s64)"));
    // Through a generic function that calls another.
    eval(s, "(defn apply-both [f g x] (tuple (apply f x) (apply g x)))");
    eval(s, "(defn mixed [^s64 x] (apply-both inc fetch x))");
    assert_eq!(eval(s, "mixed").split(" : ").nth(1), Some("(Fn [s64] (~> (Tuple s64 s64)))"));
}

#[test]
fn a_chain_of_calls_explains_suspension() {
    let s = &mut session(&[]);
    eval(s, "(defn fetch ^(~> s64) [^s64 x] x) (defn apply [f x] (f x))");
    eval(s, "(defn user [id] (+ 1 (fetch id))) (defn page [id] (user id))");
    let error = fail(s, "(defn show ^s64 [id] (page id))");
    let steps = [
        "`page` may suspend",
        "`user` may suspend",
        "`fetch` may suspend",
        "declared to suspend here",
    ];
    steps.iter().for_each(|step| assert!(error.contains(step), "{step}: {error}"));
    assert!(error.contains("declared `s64` here, without `~>`"), "{error}");
    assert!(error.contains("write the result as `^(~> s64)` if it may suspend"), "{error}");
    // Through a function that is passed on.
    let error = fail(s, "(defn show ^s64 [id] (apply (fn [x] (page x)) id))");
    let steps =
        ["`apply` may suspend", "`fn` may suspend", "`page` may suspend", "`user` may suspend"];
    steps.iter().for_each(|step| assert!(error.contains(step), "{step}: {error}"));
}

#[test]
fn starting_to_suspend_breaks_promises() {
    let s = &mut session(&[]);
    eval(s, "(defn get [^s64 x] x) (defn free [x] (get x)) (defn promise ^s64 [x] (free x))");
    assert_eq!(broken(s, "(defn get ^(~> s64) [^s64 x] x)"), ["promise"]);
    assert!(fail(s, "(promise 1)").contains("`promise` can't suspend, but it calls `free`"));
    assert!(broken(s, "(defn get [^s64 x] (* 2 x))").is_empty());
    assert_eq!(eval(s, "(promise 4)"), "8 : s64");
}

const SHOW: &str = "(defprotocol Show (show ^string [self])) (defrecord Item [^string name])
    (extend Show Item (show [self] (:name self))) (extend Show s64 (show [self] \"n\"))";

#[test]
fn protocols_are_part_of_types() {
    let s = &mut session(&[]);
    assert_eq!(eval(s, "(defprotocol Show (show ^string [self]))"), "Show : protocol");
    let ty = eval(s, "(defn twice [x] (str (show x) (show x)))");
    assert_eq!(ty, "twice : (Fn [a] string), where a implements `Show`");
    let ty = eval(s, "(defn sum [x y] (do (show x) (+ x y)))");
    assert_eq!(ty, "sum : (Fn [a a] a), where a is a number and a implements `Show`");
    let ty = eval(
        s,
        "(extend Show (Option a) (show [self] (match self (some x) (show x) (none) \"\")))",
    );
    assert_eq!(ty, "Show for (Option a) : implementation");
    let ty = eval(s, "(defn wrap [x y] (str (show (some (some x))) (show y)))");
    assert_eq!(ty, "wrap : (Fn [a b] string), where a implements `Show` and b implements `Show`");
}

#[test]
fn implementations_can_change() {
    let s = &mut session(&[]);
    eval(s, SHOW);
    eval(s, "(defn twice [x] (str (show x) (show x))) (defn use [n] (twice (->Item n)))");
    assert_eq!(eval(s, "(use \"a\")"), "\"aa\" : string");
    eval(s, "(extend Show Item (show [self] (str \"<\" (:name self) \">\")))");
    assert_eq!(eval(s, "(use \"a\")"), "\"<a><a>\" : string");
    fail(s, "(extend Show Item (show [self] 1))");
    assert_eq!(eval(s, "(use \"a\")"), "\"<a><a>\" : string");
    // Redefining a type keeps its implementation, if that still fits.
    assert!(broken(s, "(defrecord Item [^string name ^s64 count])").contains(&"use".to_owned()));
    eval(s, "(defn use [n] (twice (->Item n 1)))");
    assert_eq!(eval(s, "(use \"b\")"), "\"<b><b>\" : string");
    let names = broken(s, "(defrecord Item [^string title ^s64 count])");
    assert_eq!(names, ["show for Item"]);
    let error = fail(s, "(use \"c\")");
    assert!(error.contains("`show for Item` can't run because it no longer"), "{error}");
    eval(s, "(extend Show Item (show [self] (:title self)))");
    assert_eq!(eval(s, "(use \"c\")"), "\"cc\" : string");
}

#[test]
fn values_of_a_replaced_type_implement_nothing_new() {
    let s = &mut session(&[]);
    eval(s, SHOW);
    eval(s, "(def item (->Item \"old\")) (defn use [] (show item))");
    eval(s, "(defrecord Item [^s64 number ^string name])");
    assert_eq!(eval(s, "(use)"), "\"old\" : string");
    let error = fail(s, "(show item)");
    assert!(error.contains("`old Item` doesn't implement `Show`"), "{error}");
}

#[test]
fn what_implementations_need_can_change() {
    let s = &mut session(&[]);
    eval(s, SHOW);
    eval(s, "(extend Show (Option a) (show [self] \"option\"))");
    eval(s, "(defn wrap [x] (show (some x))) (defn go [] (wrap true)) (defn fine [] (wrap 1))");
    assert_eq!(eval(s, "(go)"), "\"option\" : string");
    let text = "(extend Show (Option a) (show [self] (match self (some x) (show x) (none) \"\")))";
    assert_eq!(broken(s, text), ["go"]);
    let error = fail(s, "(go)");
    assert!(error.contains("`bool` doesn't implement `Show`"), "{error}");
    assert_eq!(eval(s, "(fine)"), "\"n\" : string");
    // Implementing it for the other type repairs what needs that.
    assert!(broken(s, "(extend Show bool (show [self] \"b\"))").is_empty());
    assert_eq!(eval(s, "(go)"), "\"b\" : string");
}

#[test]
fn protocols_can_be_redefined() {
    let s = &mut session(&[]);
    eval(s, SHOW);
    eval(s, "(defn use [] (show 1))");
    assert!(broken(s, "(defprotocol Show (show ^string [self]))").is_empty());
    let names = broken(s, "(defprotocol Show (show ^string [self]) (size ^s64 [self]))");
    assert_eq!(names, ["use"]);
    let error = fail(s, "(show 1)");
    assert!(error.contains("this implementation lacks `size`"), "{error}");
    assert!(broken(s, "(extend Show s64 (show [self] \"m\") (size [self] self))").is_empty());
    assert_eq!(eval(s, "(use)"), "\"m\" : string");
    assert_eq!(eval(s, "(size 3)"), "3 : s64");
    // Without a method, everything that uses it is broken.
    eval(s, "(defn measure [] (size 3))");
    let names = broken(s, "(defprotocol Show (show ^string [self]))");
    assert!(names.contains(&"measure".to_owned()), "{names:?}");
    assert!(names.contains(&"size for s64".to_owned()), "{names:?}");
    assert_eq!(eval(s, "(use)"), "\"m\" : string");
    // Another type for a method breaks the implementations.
    let names = broken(s, "(defprotocol Show (show ^s64 [self]))");
    assert!(names.contains(&"show for s64".to_owned()), "{names:?}");
    for text in ["(defn show [x] x)", "(def Show 1)"] {
        assert!(fail(s, text).contains("is already defined"), "{text}");
    }
    eval(s, "(defn other [] 1)");
    assert!(fail(s, "(defprotocol other (o ^s64 [self]))").contains("`other` is already defined"));
}

#[test]
fn dynamic_values_follow_their_protocol() {
    let s = &mut session(&[]);
    eval(s, SHOW);
    eval(s, "(def all [(dyn Show 1) (dyn Show (->Item \"i\"))])");
    eval(s, "(defn go [] (map show all))");
    eval(s, "(defrecord Held [^Show any])");
    eval(s, "(defn held [] (show (:any (->Held (dyn Show 1)))))");
    let before = eval(s, "(go)");
    // The same definition changes nothing, and another implementation is used at once.
    assert!(broken(s, "(defprotocol Show (show ^string [self]))").is_empty());
    assert_eq!(eval(s, "(go)"), before);
    assert!(broken(s, "(extend Show s64 (show [self] \"new\"))").is_empty());
    assert_eq!(eval(s, "[(show (nth all 0)) (held)]"), "[\"new\" \"new\"] : (Vec string)");
    // With another method, values from before no longer fit.
    let names = broken(s, "(defprotocol Show (show ^string [self]) (size ^s64 [self]))");
    assert!(names.contains(&"go".to_owned()), "{names:?}");
    eval(s, "(extend Show s64 (show [self] \"n\") (size [self] self))");
    assert_eq!(eval(s, "[(held) (str (size (dyn Show 5)))]"), "[\"n\" \"5\"] : (Vec string)");
    assert!(eval(s, "all").ends_with(": (Vec old Show)"));
    // A protocol can't lose its dynamic values while a type has them, but functions break.
    let text = "(defprotocol Show (show ^string [self ^Self other]))";
    assert!(fail(s, text).contains("`show` needs another `Self`, `other`"));
    assert_eq!(eval(s, "(held)"), "\"n\" : string");
    eval(s, "(defrecord Held [^s64 any])");
    let names = broken(s, text);
    assert!(names.contains(&"held".to_owned()), "{names:?}");
    assert!(fail(s, "(dyn Show 1)").contains("`show` needs another `Self`, `other`"));
}

#[test]
fn callers_need_not_fit_a_new_implementation() {
    let s = &mut session(&[]);
    eval(s, "(defprotocol Show (show ^string [self])) (defrecord Box [^a in])");
    eval(s, "(extend Show (Box a) (show [self] \"box\"))");
    eval(s, "(defn go [] (show (->Box (fn [] 1))))");
    assert_eq!(eval(s, "(go)"), "\"box\" : string");
    let text = "(extend Show (Box a) (show [self] (if (= self self) \"=\" \"\")))";
    assert_eq!(broken(s, text), ["go"]);
    assert!(broken(s, "(extend Show (Box a) (show [self] \"b\"))").is_empty());
    assert_eq!(eval(s, "(go)"), "\"b\" : string");
}

#[test]
fn callers_follow_generic_implementations() {
    let s = &mut session(&[]);
    eval(s, SHOW);
    eval(s, "(defn mark [x] \"1\")");
    eval(s, "(extend Show (Option a) (show [self] (match self (some x) (mark x) (none) \"\")))");
    eval(s, "(defn go [] (show (some true)))");
    assert_eq!(eval(s, "(go)"), "\"1\" : string");
    // The same type, so callers aren't compiled again.
    eval(s, "(extend Show (Option a) (show [self] (match self (some x) \"2\" (none) \"\")))");
    assert_eq!(eval(s, "(go)"), "\"2\" : string");
    eval(s, "(extend Show (Option a) (show [self] (match self (some x) (mark x) (none) \"\")))");
    // A function that an implementation uses changes what it needs, or how it works.
    assert_eq!(broken(s, "(defn mark [x] (show x))"), ["go"]);
    eval(s, "(extend Show bool (show [self] \"3\"))");
    assert_eq!(eval(s, "(go)"), "\"3\" : string");
    eval(s, "(defn mark [x] \"4\")");
    assert_eq!(eval(s, "(go)"), "\"4\" : string");
    assert_eq!(broken(s, "(defn mark [x] (+ x 1))").len(), 1);
    assert!(fail(s, "(go)").contains("`show for (Option a)` can't run"));
    eval(s, "(defn mark [x] \"5\")");
    assert_eq!(eval(s, "(go)"), "\"5\" : string");
    // Another type for the method, with callers that fit it.
    eval(s, "(defn size [x] (do (show x) 1)) (defn sized [] (size (some true)))");
    broken(s, "(defprotocol Show (show ^s64 [self]))");
    assert!(fail(s, "(sized)").contains("can't run because it no longer type-checks"));
    eval(s, "(extend Show (Option a) (show [self] 7))");
    assert_eq!(eval(s, "(sized)"), "1 : s64");
    assert_eq!(eval(s, "(go)"), "7 : s64");
}

#[test]
fn a_trap_restores_implementations() {
    let s = &mut session(&[]);
    eval(s, SHOW);
    eval(s, "(defn use [] (show 1))");
    fail(s, "(def x (do (show 2) (quot 1 0)))");
    assert_eq!(eval(s, "(use)"), "\"n\" : string");
}

#[test]
fn implementations_across_namespaces() {
    let s = &mut session(&[
        (
            "show",
            "(ns show) (defprotocol Show (show ^string [self]))
            (extend Show s64 (show [self] \"n\")) (defn twice [x] (str (show x) (show x)))",
        ),
        (
            "item",
            "(ns item (:require [show :as s :refer [Show]])) (defrecord Item [^s64 n])
            (extend Show Item (show [self] (str \"item \" (s/show (:n self)))))",
        ),
        (
            "orphan",
            "(ns orphan (:require [show :as s] [item :as i]))
            (extend s/Show i/Item (show [self] \"\"))",
        ),
        ("orphan2", "(ns orphan2 (:require [show :as s])) (extend s/Show bool (show [self] \"\"))"),
        // Values come after everything that their initializers use, through any types.
        (
            "order",
            "(ns order (:require [show :as s])) (def a (s/twice (->Name \"x\")))
            (defrecord Name [^string text])
            (extend s/Show Name (show [self] (str suffix (:text self))))
            (def suffix (str \"-\" \"-\"))",
        ),
        (
            "cycle",
            "(ns cycle (:require [show :as s])) (def a (s/twice (->Name \"x\")))
            (defrecord Name [^string text]) (extend s/Show Name (show [self] a))",
        ),
        (
            "twice",
            "(ns twice (:require [show :as s])) (defrecord T [])
            (extend s/Show T (show [self] \"\")) (extend s/Show T (show [self] \"\"))",
        ),
    ]);
    eval(s, "(ns app (:require [show :as s] [item :as i]))");
    assert_eq!(eval(s, "(s/twice (i/->Item 1))"), "\"item nitem n\" : string");
    let error = fail(s, "(ns bad (:require [orphan]))");
    assert!(error.contains("`Show` can't be implemented for `Item` here"), "{error}");
    assert!(
        error.contains("in `show`, where `Show` is, or in `item`, where the type is"),
        "{error}"
    );
    let error = fail(s, "(ns bad (:require [orphan2]))");
    assert!(error.contains("write this in `show`, where `Show` is\n"), "{error}");
    let error = fail(s, "(ns bad (:require [twice]))");
    assert!(error.contains("`T` already implements `Show`"), "{error}");
    let error = fail(s, "(ns bad (:require [cycle]))");
    assert!(error.contains("the value of `a` depends on itself"), "{error}");
    assert!(error.contains("through `show for Name`"), "{error}");
    eval(s, "(ns app (:require [order :as o]))");
    assert_eq!(eval(s, "o/a"), "\"--x--x\" : string");
}

#[test]
fn an_atom_that_was_interrupted_can_be_reset() {
    let s = &mut session(&[]);
    eval(s, "(def a (atom (array \"x\"))) (def other (atom 1))");
    eval(s, "(defn stop [xs] (do (nth xs 9) xs))");
    assert!(fail(s, "(swap! a stop)").contains("the index is out of range"));
    for text in ["@a", "(swap! a conj \"y\")", "(compare-and-set! a (array) (array))"] {
        assert!(fail(s, text).contains("the atom is being changed by `swap!`"), "{text}");
    }
    assert_eq!(eval(s, "a"), "#<interrupted atom> : (Atom (Array string))");
    // Others are as they were.
    assert_eq!(eval(s, "(swap! other inc)"), "2 : s64");
    assert_eq!(eval(s, "(do (reset! a (array \"z\")) (swap! a conj \"y\"))").len(), 32);
    assert_eq!(eval(s, "@a"), "(array \"z\" \"y\") : (Array string)");
}

#[test]
fn an_atom_outlives_the_functions_that_use_it() {
    let s = &mut session(&[]);
    eval(s, "(def a (atom 0)) (defn add [] (swap! a + 1)) (add)");
    eval(s, "(defn add [] (swap! a + 10))");
    assert_eq!(eval(s, "(add)"), "11 : s64");
    // Results are dropped once they are printed, but not what they refer to.
    assert_eq!(eval(s, "a"), "(atom 11) : (Atom s64)");
    assert_eq!(eval(s, "a"), "(atom 11) : (Atom s64)");
}

/// What a function does with a value that has one owner isn't part of its type, but its
/// callers depend on it.
#[test]
fn callers_are_checked_when_a_function_keeps_what_it_borrowed() {
    let s = &mut session(&[]);
    eval(s, "(defrecord ^:owned Token [^s64 id])");
    eval(s, "(defn look [^Token t] (:id t))");
    eval(s, "(defn pass [t] (look t))");
    eval(s, "(defn f ^s64 [] (let [t (->Token 4)] (+ (pass t) (:id t))))");
    eval(s, "(defn g ^s64 [] (pass (->Token 5)))");
    assert_eq!(eval(s, "[(f) (g)]"), "[8 5] : (Vec s64)");
    let keeps =
        "(defn look [^Token t] (let [kept (tuple t 1)] (match kept (tuple t n) (* n (:id t)))))";
    assert_eq!(broken(s, keeps), ["f"]);
    let error = fail(s, "(f)");
    assert!(error.contains("`t` is used after it was given away"), "{error}");
    assert_eq!(eval(s, "(g)"), "5 : s64");
    assert!(broken(s, "(defn look [^Token t] (* 2 (:id t)))").is_empty());
    assert_eq!(eval(s, "(f)"), "12 : s64");

    // If the type no longer has owners, nothing is wrong.
    assert_eq!(broken(s, keeps), ["f"]);
    assert!(broken(s, "(defrecord Token [^s64 id])").is_empty());
    assert_eq!(eval(s, "(f)"), "8 : s64");
    assert_eq!(broken(s, "(defrecord ^:owned Token [^s64 id])"), ["f"]);

    // The same for function values, and for what a protocol says.
    assert!(broken(s, "(defn look [^Token t] (* 2 (:id t)))").is_empty());
    eval(s, "(defn twice [f x] (+ (f x) (f x)))");
    eval(s, "(defn h ^s64 [] (twice look (->Token 3)))");
    assert_eq!(eval(s, "(h)"), "12 : s64");
    assert_eq!(broken(s, keeps), ["f", "h"]);
    let error = fail(s, "(h)");
    assert!(error.contains("`look` takes over an argument that is only lent to it"), "{error}");
    assert!(broken(s, "(defn twice [f x] (+ 1 (f x)))").is_empty());
    assert_eq!(eval(s, "(h)"), "4 : s64");
    eval(s, "(defprotocol Peek (peek ^s64 [^:borrow self]))");
    eval(s, "(extend Peek Token (peek [self] (:id self)))");
    eval(s, "(defn i ^s64 [^Token t] (+ (peek t) (peek t)))");
    assert_eq!(broken(s, "(defprotocol Peek (peek ^s64 [self]))"), ["i"]);
    assert!(broken(s, "(defprotocol Peek (peek ^s64 [^:borrow self]))").is_empty());
    assert_eq!(eval(s, "(i (->Token 4))"), "8 : s64");
    eval(s, "(defrecord Viewer [^(Fn [^:borrow Token] s64) view])");
    eval(s, "(defn j ^s64 [^Viewer v ^Token t] (+ ((:view v) t) ((:view v) t)))");
    assert_eq!(broken(s, "(defrecord Viewer [^(Fn [Token] s64) view])"), ["j"]);
    assert!(broken(s, "(defn look [^Token t] (* 2 (:id t)))").is_empty());

    // What a session holds can be looked at, but not given away.
    eval(s, "(def t (->Token 9))");
    assert_eq!(eval(s, "t"), "(->Token 9) : Token");
    assert_eq!(eval(s, "(:id t)"), "9 : s64");
    eval(s, keeps);
    let error = fail(s, "(pass t)");
    assert!(error.contains("`t` can't be given away"), "{error}");
}

/// The type of dynamic values can come from other namespaces, and from macros.
#[test]
fn a_protocol_is_a_type_elsewhere() {
    let s = &mut session(&[(
        "shapes",
        "(ns shapes) (defprotocol Shape (area ^s64 [self])) (extend Shape s64 (area [n] n)) (defmacro by-area [name] (ok `(defn ~name ^s64 [^Shape ~'s] (area ~'s))))",
    )]);
    eval(s, "(ns app (:require [shapes :as sh :refer [Shape]]))");
    assert_eq!(
        eval(s, "(defn a [^sh/Shape s ^(Option Shape) o] (sh/area s))"),
        "a : (Fn [Shape (Option Shape)] s64)"
    );
    assert_eq!(eval(s, "(a (dyn sh/Shape 5) (none))"), "5 : s64");
    assert_eq!(eval(s, "(sh/by-area b) (b (dyn Shape 6))"), "6 : s64");
    assert!(fail(s, "(defrecord Shape [^s64 x])").contains("`Shape` is already"));
}

#[test]
fn dynamic_definitions_can_be_replaced() {
    let s = &mut session(&[]);
    eval(s, "(def ^:dynamic *limit* 16)");
    eval(s, "(defn limit [] *limit*)");
    eval(s, "(defn four [f] (binding [*limit* 4] (f)))");
    assert_eq!(eval(s, "(tuple (limit) (four limit))"), "(tuple 16 4) : (Tuple s64 s64)");
    eval(s, "(def ^:dynamic *limit* 20)");
    assert_eq!(eval(s, "(tuple (limit) (four limit))"), "(tuple 20 4) : (Tuple s64 s64)");

    // It can stop being dynamic, and be so again.
    eval(s, "(def *limit* 3)");
    assert!(fail(s, "(four limit)").contains("isn't dynamic"));
    assert_eq!(eval(s, "(limit)"), "3 : s64");
    eval(s, "(def ^:dynamic *limit* 16)");
    assert_eq!(eval(s, "(tuple (limit) (four limit))"), "(tuple 16 4) : (Tuple s64 s64)");
}
