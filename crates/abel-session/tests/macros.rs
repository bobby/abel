//! Syntax values and macros, beyond what the corpus covers.

use abel_compiler::emit::Options;
use abel_compiler::{Compiler, Loader, NoWit};
use abel_session::{Error, Evaluated, MacroHost, Program, Session};
use abel_syntax::read_all;
use abel_wit::Packages;
use wasmtime::component::Val;

type Texts = &'static [(&'static str, &'static str)];

#[derive(Clone, Copy)]
struct Files(Texts);

impl Loader for Files {
    fn load(&self, namespace: &str) -> Result<Option<(String, String)>, String> {
        let file = self.0.iter().find(|(name, _)| *name == namespace);
        Ok(file.map(|(name, text)| (format!("{name}.abel"), text.to_string())))
    }
}

fn session(files: Texts) -> Session {
    let checked = Options { checked: true, fault: None, names: false, naive: false };
    Session::with_options(Box::new(Files(files)), Packages::default(), checked).unwrap()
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
    match try_eval(session, text) {
        Ok(evaluated) => panic!("{text} gives {evaluated}"),
        Err(error) => error.render(&session.compiler.sources, false),
    }
}

#[test]
fn syntax_knows_where_it_was_read() {
    let s = &mut session(&[]);
    eval(s, "(def form `(a\n  ~'bc))");
    eval(
        s,
        "(defn place [^Syntax form] (tuple (:start (:span form)) (:end (:span form))))
         (defn second ^Syntax [^Syntax form]
           (match (abel.syntax/items form) (some items) (nth items 1) (none) form))",
    );
    let place = |start, end| format!("(tuple {start} {end}) : (Tuple u32 u32)");
    assert_eq!(eval(s, "(place form)"), place(11, 21));
    assert_eq!(eval(s, "(place (second form))"), place(18, 20));
    assert_eq!(eval(s, "(place (second `(x ~(second form))))"), place(18, 20));
    // Changing a form keeps its place.
    assert_eq!(eval(s, "(place (assoc form :meta (array 'm)))"), place(11, 21));
    let file = eval(s, "(:file (:span form))");
    assert_ne!(eval(s, "(:file (:span 'x))"), file);
}

#[test]
fn short_functions_in_macros() {
    let s = &mut session(&[]);
    // What a macro is given has its own `%`.
    eval(s, "(defmacro each [body items] (ok `(map #(+ % ~body) ~items)))");
    assert_eq!(eval(s, "(#(each % [1 2]) 10)"), "[11 12] : (Vec s64)");
    eval(s, "(defmacro adder [n] (ok `(fn [x#] (#(+ %1 %2 ~n) x# 1))))");
    assert_eq!(eval(s, "((adder 5) 10)"), "16 : s64");
    eval(s, "(defmacro names [& all] (ok `(array ~@(into-array (map #(nth (array % %) 1) all)))))");
    assert_eq!(eval(s, "(names 1 2)"), "(array 1 2) : (Array s64)");
}

const SHAPES: Texts = &[
    ("shapes", "(ns shapes) (defvariant Shape (dot) (circle [^s64 r])) (defrecord Size [^s64 w])"),
    (
        "templates",
        "(ns templates (:require [shapes :as s :refer [Shape]]))
         (defn + [a] a)
         (defn all [] `[+ abel.core/+ - s/Size s/->Size Shape dot all here])",
    ),
];

#[test]
fn syntax_quote_qualifies_names_where_it_is_written() {
    let s = &mut session(SHAPES);
    eval(s, "(ns user (:require templates))");
    assert_eq!(
        eval(s, "(templates/all)"),
        "'[templates/+ abel.core/+ abel.core/- shapes/Size shapes/->Size shapes/Shape shapes/dot \
         templates/all templates/here] : Syntax"
    );
}

#[test]
fn each_syntax_quote_makes_its_own_names() {
    let s = &mut session(&[]);
    assert_eq!(eval(s, "(= `[x# x#] `[x# x#])"), "false : bool");
    let same = "(match (abel.syntax/items `[x# x# y#])
                  (some x) (tuple (= (nth x 0) (nth x 1)) (= (nth x 0) (nth x 2)))
                  (none) (tuple false false))";
    assert_eq!(eval(s, same), "(tuple true false) : (Tuple bool bool)");
}

#[test]
fn a_program_can_have_its_own_syntax_type() {
    let s = &mut session(&[]);
    eval(s, "(defrecord Syntax [^s64 x])");
    assert_eq!(eval(s, "(defn f [^Syntax a] (:x a))"), "f : (Fn [Syntax] s64)");
    assert_eq!(eval(s, "(f (->Syntax 1))"), "1 : s64");
    assert_eq!(eval(s, "'(a)"), "'(a) : Syntax");
    assert_eq!(eval(s, "`Syntax"), "'user/Syntax : Syntax");
    assert!(fail(s, "(f 'a)").contains("expected `Syntax`"));
}

#[test]
fn deep_forms_can_be_quoted() {
    let s = &mut session(&[]);
    let deep = |n: usize| format!("{}x{}", "(".repeat(n), ")".repeat(n));
    assert_eq!(eval(s, &format!("(= '{0} '{0})", deep(190))), "true : bool");
    assert_eq!(
        eval(s, &format!("`{}", deep(20))),
        format!("'{} : Syntax", deep(20).replace('x', "user/x"))
    );
}

/// Syntax that a program builds without end isn't shown, and nothing overflows.
#[test]
fn syntax_that_is_too_deep_is_not_shown() {
    let s = &mut session(&[]);
    eval(
        s,
        "(defn nest ^Syntax [^Syntax form ^s64 n]
           (if (zero? n) form (recur `(~form) (dec n))))",
    );
    assert_eq!(eval(s, "(nest 'x 2)"), "'((x)) : Syntax");
    assert_eq!(eval(s, "(nest 'x 10000)"), "#<...> : Syntax");
}

const CONTROL: &str = "
(defmacro unless [condition & body]
  (ok `(if ~condition unit (do ~@body unit))))

(defmacro either [a b]
  (ok `(let [x# ~a] (if x# x# ~b))))

(defmacro each-of [& conditions]
  (match (count conditions)
    0 (ok 'true)
    _ (ok `(if ~(nth conditions 0)
             (each-of ~@(slice conditions 1 (count conditions)))
             false))))
";

#[test]
fn a_macro_works_in_the_next_form() {
    let s = &mut session(&[]);
    eval(s, CONTROL);
    assert_eq!(eval(s, "(defmacro same [x] (ok x))"), "same : macro");
    assert_eq!(eval(s, "(same (+ 1 2))"), "3 : s64");
    assert_eq!(eval(s, "(unless true (quot 1 0))"), "unit : unit");
    assert_eq!(eval(s, "(each-of true (< 1 2) (= 1 1))"), "true : bool");
    assert_eq!(eval(s, "(each-of true (< 2 1) (= 1 (quot 1 0)))"), "false : bool");
    // The names that a macro makes hide nothing of the user's, also when it is nested.
    assert_eq!(eval(s, "(let [x false] (either x (either false (either x true))))"), "true : bool");
    // A use of a macro can have a type, and `recur` goes through one.
    assert_eq!(eval(s, "^u8 (same 7)"), "7 : u8");
    let text = "(defmacro stop-at [n i next] (ok `(if (= ~n ~i) ~i ~next)))
                (loop [i 0] (stop-at 100000 i (recur (+ i 1))))";
    assert_eq!(eval(s, text), "100000 : s64");
    // Local names hide macros.
    assert_eq!(eval(s, "(let [same (fn [x] (+ x 1))] (same 1))"), "2 : s64");
    assert!(fail(s, "same").contains("`same` is a macro, not a value"));
}

/// An expansion's own name is different each time, so that a macro can pass it to itself.
#[test]
fn a_macro_can_use_itself_with_its_own_names() {
    let s = &mut session(&[]);
    eval(
        s,
        "(defmacro sum [total & xs]
           (if (= (count xs) 0)
             (ok total)
             (ok `(let [x# ~(nth xs 0)]
                    (sum (+ x# ~total) ~@(slice xs 1 (count xs)))))))",
    );
    assert_eq!(eval(s, "(sum 0 1 20 300)"), "321 : s64");
}

/// A macro that wraps `defn` keeps the types and the export that are written with it.
#[test]
fn macros_keep_annotations() {
    let s = &mut session(&[]);
    eval(
        s,
        "(defmacro defn-twice [name params & body]
           (ok `(defn ~name ~params ~@body ~@body)))",
    );
    assert_eq!(
        eval(s, "(defn-twice ^:export f ^u8 [^u16 x ^(Array u32) y] 1)"),
        "f : (Fn [u16 (Array u32)] u8)"
    );
    let state = s.compiler.state();
    assert!(state.defs().any(|(_, def)| def.name == "f" && def.export.is_some()));
}

#[test]
fn a_macro_can_make_definitions() {
    let s = &mut session(&[]);
    eval(
        s,
        "(defprotocol Area (area ^s64 [self]))
         (defmacro defshape [name field size]
           (ok `(do (defrecord ~name [^s64 ~field])
                    (do (extend Area ~name (area [self#] (let [~field (~size self#)] (* ~field ~field))))))))",
    );
    assert_eq!(eval(s, "(defshape Square side :side)"), "Area for Square : implementation");
    assert_eq!(eval(s, "(area (->Square 3))"), "9 : s64");
    eval(s, "(defmacro both [a b] (ok `(do (defn ~a [] 1) (def ~b (+ (~a) 1)) (+ ~b 1))))");
    assert_eq!(eval(s, "(both one two)"), "3 : s64");
    assert_eq!(eval(s, "(tuple (one) two)"), "(tuple 1 2) : (Tuple s64 s64)");
    // All or nothing.
    eval(s, "(defmacro half [a b] (ok `(do (defn ~a [] 1) (defn ~b [] missing))))");
    fail(s, "(half three four)");
    assert!(fail(s, "(three)").contains("unknown name `three`"));
    // A macro can define a macro.
    eval(s, "(defmacro defconst [name value] (ok `(defmacro ~name [] (ok '~value))))");
    eval(s, "(defconst answer (+ 40 2))");
    assert_eq!(eval(s, "(answer)"), "42 : s64");
}

#[test]
fn a_macro_can_defer() {
    let s = &mut session(&[]);
    eval(s, "(defmacro bracket [before after & body] (ok `(do ~before (defer ~after) ~@body)))");
    eval(s, "(def ^(Atom (Vec s64)) log (atom []))");
    eval(
        s,
        "(defn go [] (bracket (swap! log conj 1) (swap! log conj 3) (swap! log conj 2) \"x\"))",
    );
    assert_eq!(eval(s, "(tuple (go) @log)"), "(tuple \"x\" [1 2 3]) : (Tuple string (Vec s64))");
    // A form at the prompt isn't a function.
    assert!(fail(s, "(do (defer (reset! log [])) 1)").contains("`defer` can't be used here"));
}

#[test]
fn errors_in_expanded_code_point_to_the_use() {
    let s = &mut session(&[]);
    eval(s, "(defmacro plus [a b] (ok `(+ ~a ~b)))\n\n");
    assert_eq!(
        fail(s, "(defn f []\n  (plus 1 \"x\"))"),
        "error: expected a number, found `string`
 --> test:2:11
2 |   (plus 1 \"x\"))
  |   ------------ `+` needs a number
  |           ^^^ this is `string`
"
    );
    eval(s, "(defmacro negated [a] (ok `(- (not ~a))))");
    assert_eq!(
        fail(s, "(defn f [x]\n  (negated (< x 1)))"),
        "error: expected a signed number, found `bool`
 --> test:2:3
2 |   (negated (< x 1)))
  |   ^^^^^^^^^^^^^^^^^ this is `bool`; `-` needs a signed number
  = this is in code that the macro `negated` makes
"
    );
    // The macro chooses what its own errors point to.
    eval(
        s,
        "(defmacro only-symbols [x]
           (match (:kind x)
             (abel.syntax/symbol _ _) (ok x)
             _ (err (abel.syntax/error x \"expected a name\"))))",
    );
    assert_eq!(
        fail(s, "(+ 1 (only-symbols (f x)))"),
        "error: expected a name
 --> test:1:20
1 | (+ 1 (only-symbols (f x)))
  |                    ^^^^^
"
    );
    // Places that a macro makes up are replaced by that of its use.
    eval(
        s,
        "(defmacro elsewhere [x]
           (ok (assoc 'missing :span (abel.syntax/->Span (:file (:span x)) 2 1000000))))",
    );
    assert!(fail(s, "(elsewhere 1)").contains("1 | (elsewhere 1)\n  | ^^^^^^^^^^^^^"));
    let error = fail(s, "(defmacro wrong [x] x)");
    assert!(error.contains("a macro returns `(ok form)`"), "{error}");
}

#[test]
fn definitions_of_macros_are_checked() {
    let s = &mut session(&[]);
    for (text, message) in [
        ("(defmacro m [a &] (ok a))", "`&` needs one name after it"),
        ("(defmacro m [& a b] (ok b))", "`&` needs one name after it"),
        ("(defmacro m [a a] (ok a))", "duplicate parameter `a`"),
        ("(defmacro m (ok 'a))", "a macro needs a parameter vector"),
        ("(defmacro m)", "a macro needs a parameter vector"),
        ("(defmacro)", "`defmacro` needs a name"),
        ("(defmacro ^:export m [] (ok 'a))", "a macro has no metadata"),
        ("(defmacro m ^Syntax [a] a)", "the result of a macro always has the type"),
        ("(defmacro if [a] (ok a))", "`if` is reserved"),
        ("(let [x (defmacro m [] (ok 'a))] x)", "`defmacro` is only allowed at the top level"),
    ] {
        let error = fail(s, text);
        assert!(error.contains(message), "{text}: {error}");
    }
    eval(s, "(defmacro ignore \"Documented.\" [_ _ & _] (ok '1))");
    assert_eq!(eval(s, "(ignore a b c d)"), "1 : s64");
    assert!(fail(s, "(ignore a)").contains("`ignore` needs at least 2 arguments, found 1"));
}

#[test]
fn results_that_are_not_source_are_errors() {
    let s = &mut session(&[]);
    eval(
        s,
        "(defmacro named [^Syntax s]
           (match (:kind s)
             (abel.syntax/string s) (ok (abel.syntax/named s))
             _ (ok s)))
         (defmacro float [s]
           (match (:kind s)
             (abel.syntax/string s) (ok (abel.syntax/make (abel.syntax/float s)))
             _ (ok s)))
         (defmacro odd [& forms] (ok (abel.syntax/make (abel.syntax/map forms))))
         (defmacro deep [x]
           (loop [x x n 0] (if (= n 300) (ok x) (recur `(~x) (+ n 1)))))",
    );
    for name in ["", "a b", "a(", "1a", "a/b", "#a", ":a", "a\\nb"] {
        let error = fail(s, &format!("(named \"{name}\")"));
        assert!(error.contains("isn't a valid name or number"), "{name}: {error}");
    }
    assert_eq!(eval(s, "(let [a' 1] (named \"a'\"))"), "1 : s64");
    assert_eq!(eval(s, "(float \"1.5\")"), "1.5 : f64");
    for text in ["1", "x", "1.5 2.5", "", " 1.5"] {
        let error = fail(s, &format!("(float \"{text}\")"));
        assert!(error.contains("isn't a valid name or number"), "{text}: {error}");
    }
    assert!(fail(s, "(odd a)").contains("a key that has no value"));
    assert!(fail(s, "(odd :a 1 :a 2)").contains("has `:a` twice"));
    assert!(fail(s, "(deep x)").contains("nested too deeply"));
}

/// Without optimization, deep recursion in the compiler needs the stack that a program's
/// main thread has, which is more than a test's.
#[test]
fn runaway_macros_are_stopped() {
    let thread = std::thread::Builder::new().stack_size(8 << 20).spawn(stop_runaway_macros);
    thread.unwrap().join().unwrap();
}

fn stop_runaway_macros() {
    let s = &mut session(&[]);
    eval(
        s,
        "(defmacro again [x] (ok `(again ~x)))
         (defmacro nested [x] (ok `(+ 1 (nested ~x))))
         (defmacro doubled [x] (ok `(do (doubled ~x) (doubled ~x))))
         (defmacro hungry [] (loop [a (array 1)] (recur (concat a a))))
         (defn count-down ^s64 [^s64 n] (+ 1 (count-down n)))
         (defmacro recursive [] (do (count-down 1) (ok 'a)))
         (defmacro spin [] (loop [i 0] (if (< i 0) (ok 'a) (recur (wrapping-add i 0)))))",
    );
    for (text, message) in [
        ("(again 1)", "the macro `again` expands into itself too many times"),
        ("(defn f [] (again 1))", "the macro `again` expands into itself too many times"),
        ("(nested 1)", "the macro `nested` expands into itself too many times"),
        ("(defn f [] (doubled 1))", "the macro `doubled` expands into itself too many times"),
        ("(hungry)", "the macro `hungry` failed: out of memory"),
        ("(recursive)", "the macro `recursive` failed: stack overflow"),
        ("(spin)", "the macro `spin` doesn't finish"),
    ] {
        let error = fail(s, text);
        assert!(error.contains(message), "{text}: {error}");
    }
    let interrupter = s.interrupter();
    let thread = std::thread::spawn(move || {
        std::thread::sleep(std::time::Duration::from_millis(100));
        interrupter.interrupt();
    });
    let error = fail(s, "(defn f [] (tuple (spin) (spin)))");
    thread.join().unwrap();
    assert!(error.contains("the macro `spin` failed: interrupted"), "{error}");
    assert_eq!(eval(s, "(+ 1 1)"), "2 : s64");
}

#[test]
fn uses_follow_a_macro_that_changes() {
    let s = &mut session(&[]);
    eval(s, "(defn wrap ^Syntax [^Syntax x] `(+ 1 ~x))");
    eval(s, "(defmacro inner [x] (ok (wrap x)))");
    eval(
        s,
        "(defmacro outer [x] (let [n (inner 1)] (ok `(* ~(abel.syntax/make (abel.syntax/int n)) ~x))))",
    );
    eval(s, "(defn f [x] (inner x)) (defn g [x] (outer (f x))) (def kept (g 1))");
    assert_eq!(eval(s, "(tuple (f 1) (g 1))"), "(tuple 2 4) : (Tuple s64 s64)");
    // The same type, but another result, for both macros.
    eval(s, "(defn wrap ^Syntax [^Syntax x] `(+ 10 ~x))");
    assert_eq!(eval(s, "(tuple (f 1) (g 1))"), "(tuple 11 121) : (Tuple s64 s64)");
    eval(s, "(defmacro inner [x] (ok `(- ~x 1)))");
    assert_eq!(eval(s, "(tuple (f 5) (g 5))"), "(tuple 4 0) : (Tuple s64 s64)");
    assert_eq!(eval(s, "kept"), "4 : s64");
    // Uses can break, and be repaired.
    assert_eq!(broken(s, "(defmacro inner [x y] (ok `(- ~x ~y)))"), ["f", "g", "outer"]);
    let error = fail(s, "(f 1)");
    assert!(error.contains("`inner` needs 2 arguments, found 1"), "{error}");
    let error = fail(s, "(outer 1)");
    assert!(error.contains("the macro `outer` can't run"), "{error}");
    assert!(broken(s, "(defmacro inner [x] (ok `(- ~x 1)))").is_empty());
    assert_eq!(eval(s, "(tuple (f 5) (g 5))"), "(tuple 4 0) : (Tuple s64 s64)");
    // A macro can become a function, and the reverse.
    eval(s, "(defn inner [x] (* 100 x))");
    assert_eq!(eval(s, "(f 5)"), "500 : s64");
    eval(s, "(defmacro inner [x] (ok x))");
    assert_eq!(eval(s, "(f 5)"), "5 : s64");
}

/// Redefining can make a macro depend on what it expands, which no program could.
#[test]
fn macros_in_cycles_are_errors() {
    let s = &mut session(&[]);
    eval(s, "(defn size ^s64 [] 1)");
    eval(s, "(defmacro m [] (ok (abel.syntax/make (abel.syntax/int (size)))))");
    eval(s, "(defn f ^s64 [] (m))");
    assert_eq!(broken(s, "(defn size ^s64 [] (+ 1 (f)))"), ["f"]);
    let error = fail(s, "(f)");
    assert!(error.contains("the macro `m` depends on code that uses it"), "{error}");
    assert!(broken(s, "(defn size ^s64 [] 5)").is_empty());
    assert_eq!(eval(s, "(f)"), "5 : s64");
}

fn broken(session: &mut Session, text: &str) -> Vec<String> {
    let mut names: Vec<_> =
        try_eval(session, text).unwrap().broken.into_iter().map(|(name, _)| name).collect();
    names.sort();
    names.dedup();
    names
}

const PROGRAM: Texts = &[
    ("control.base", "(ns control.base) (defn add-all [a b] (+ a b)) (defrecord Pair [^s64 a ^s64 b])"),
    (
        "control",
        "(ns control (:require [control.base :as base]))
         (def step 2)
         (defn stepped ^Syntax [^Syntax x] `(base/add-all ~x ~(abel.syntax/make (abel.syntax/int step))))
         (defmacro next [x] (ok (stepped x)))
         (defmacro either [a b] (ok `(let [x# ~a] (if x# x# ~b))))
         (defmacro pair [a] (ok `(let [a# ~a ^base/Pair p# (base/->Pair a# (next a#))]
                                   (match p# (base/->Pair a# b#) (+ (:a p#) b#)))))",
    ),
    (
        "app",
        "(ns app (:require [control :as c :refer [either]]))
         (defn + [a b] (abel.core/- a b))
         (defn ^:export run ^s64 [^s64 x]
           (if (either (< x 0) (either (= x 7) false)) (c/next x) (c/pair x)))
         (def table (c/next 40))
         (defn ^:export table-size [] table)",
    ),
];

fn build(files: Texts, name: &str) -> Result<Vec<u8>, String> {
    let mut compiler = Compiler::new(Box::new(Files(files)), Box::new(NoWit));
    compiler.macros = Box::new(MacroHost::new().unwrap());
    let result = compiler.require(name).and_then(|_| Packages::default().build(&compiler));
    result
        .map(|component| component.bytes)
        .map_err(|e| Error::Compile(e).render(&compiler.sources, false))
}

#[test]
fn macros_work_in_builds_and_builds_repeat() {
    let bytes = build(PROGRAM, "app").unwrap();
    assert_eq!(bytes, build(PROGRAM, "app").unwrap());
    let program = Program::new(&bytes).unwrap();
    let run = |name: &str, args: &[Val]| program.invoke(name, args, None).unwrap();
    assert_eq!(run("run", &[Val::S64(7)]), Some(Val::S64(9)));
    assert_eq!(run("run", &[Val::S64(1)]), Some(Val::S64(4)));
    assert_eq!(run("table-size", &[]), Some(Val::S64(42)));
    // Macros themselves aren't in the program.
    let text = wasmprinter::print_bytes(&bytes).unwrap();
    assert!(!text.contains("stepped") && !text.contains("cabi_realloc"), "{text}");
    // A session gives the same results.
    let s = &mut session(PROGRAM);
    eval(s, "(ns user (:require app))");
    assert_eq!(
        eval(s, "(tuple (app/run 7) (app/run 1) app/table)"),
        "(tuple 9 4 42) : (Tuple s64 s64 s64)"
    );
}

#[test]
fn names_in_expanded_code_are_the_macros_own() {
    let s = &mut session(PROGRAM);
    // `control.base` can be used by the macro's code, but not by the user's.
    eval(s, "(ns user (:require [control :as c]))");
    assert_eq!(eval(s, "(c/next 1)"), "3 : s64");
    let error = fail(s, "(control.base/add-all 1 2)");
    assert!(error.contains("add `[control.base]` to `:require`"), "{error}");
    // Definitions that a macro makes can use it too, also when they are checked again.
    eval(s, "(def y 1) (defn f [] (c/next y)) (def y 1.5)");
    assert!(
        fail(
            s,
            "(ns user (:require [control :as c] [app :as control.base]))
                      (c/next 1)"
        )
        .contains("`control.base` stands for two namespaces here")
    );
}

#[test]
fn a_macro_must_be_compiled_before_its_file() {
    for body in ["(defn f [] (m 1))", "(m 1)", "(defn g [] (f)) (defn f [] (m 1))"] {
        let text = format!("(ns app) (defmacro m [x] (ok x)) {body}");
        let mut compiler = Compiler::new(Box::new(Files(&[])), Box::new(NoWit));
        compiler.macros = Box::new(MacroHost::new().unwrap());
        let errors = compiler.load_file("app.abel", &text).err().expect(body);
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(errors[0].message, "the macro `m` can't be used in the file that defines it");
    }
}

#[test]
fn macros_have_no_imports() {
    let wit = "package demo:app; interface api { a: func() -> s64; } world w { import api; }";
    let packages = Packages::parse(wit, Some("w")).unwrap();
    let s = &mut Session::new(Box::new(Files(&[])), packages).unwrap();
    eval(s, "(ns user (:require [\"demo:app/api\" :as api]))");
    eval(s, "(defn fetch [] (api/a)) (defn helper [] 1)");
    let error = fail(s, "(defmacro m [x] (do (fetch) (ok x)))");
    assert!(error.contains("the macro `m` can't use an import"), "{error}");
    assert!(error.contains("through `fetch`"), "{error}");
    // It can start to use one later.
    eval(s, "(defmacro m [x] (do (helper) (ok x)))");
    assert_eq!(eval(s, "(m 1)"), "1 : s64");
    eval(s, "(defn helper [] (api/a))");
    let error = fail(s, "(m 1)");
    assert!(error.contains("the macro `m` can't use an import"), "{error}");
    // Code that a macro makes can, because it runs later.
    eval(s, "(defmacro get-a [] (ok `(api/a)))");
    assert_eq!(eval(s, "(defn later [] (get-a))"), "later : (Fn [] s64)");
}

/// After redefinitions, a session behaves like a new one with the last definitions.
#[test]
fn redefinition_agrees_with_a_new_session() {
    const NAMES: usize = 6;
    let mut seed = 7_u64;
    let mut below = |n: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed % n as u64) as usize
    };
    let (mut compared, mut failed) = (0, 0);
    for round in 0..12 {
        // Each definition uses earlier names only, so a new session can define them in order.
        let mut definition = |i: usize| {
            let (c, j) = (below(100), below(i.max(1)));
            let int = |value: &str| format!("~(abel.syntax/make (abel.syntax/int {value}))");
            match below(if i == 0 { 4 } else { 10 }) {
                0 => format!("(defn n{i} ^s64 [^s64 x ^s64 y] (+ x y))"),
                1 => format!("(defn n{i} ^s64 [^s64 x] (+ x {c}))"),
                2 | 3 => format!("(defmacro n{i} [x] (ok `(+ ~x {c})))"),
                4 | 5 => format!("(defn n{i} ^s64 [^s64 x] (* 2 (n{j} x)))"),
                6 | 7 => format!("(defmacro n{i} [x] (ok `(+ 1 (n{j} ~x))))"),
                _ => format!("(defmacro n{i} [x] (let [k (n{j} {c})] (ok `(- ~x {}))))", int("k")),
            }
        };
        let mut last: Vec<String> = (0..NAMES).map(&mut definition).collect();
        let s = &mut session(&[]);
        let mut works = [true; NAMES];
        for (i, text) in last.iter().enumerate() {
            works[i] = try_eval(s, text).is_ok();
        }
        if works.contains(&false) {
            continue;
        }
        for _ in 0..12 {
            let i = (round + last[0].len() + compared) % NAMES;
            let new = definition(i);
            // A definition that fails changes nothing.
            if try_eval(s, &new).is_ok() {
                last[i] = new.clone();
            }
            let fresh = &mut session(&[]);
            for text in &last {
                let _ = try_eval(fresh, text);
            }
            for i in 0..NAMES {
                let results = [&mut *s, &mut *fresh]
                    .map(|s| try_eval(s, &format!("(n{i} 3)")).map(|v| v.to_string()).ok());
                assert_eq!(results[0], results[1], "n{i} after {new} in {last:#?}");
                compared += 1;
                failed += results[0].is_none() as usize;
            }
        }
    }
    assert!(compared > 300 && failed > 20 && failed * 2 < compared, "{failed} of {compared}");
}

/// Macros see metadata as it was written, and can write a type and marks either way.
#[test]
fn metadata_is_kept_as_written() {
    let s = &mut session(&[]);
    eval(
        s,
        "(ns shop (:require [abel.syntax :as syntax]))
         (defmacro written [form] (ok (syntax/make (syntax/string (pr-str (:meta form))))))
         (defmacro typed [name type]
           (ok `(defn ~name ^{:tag ~type} [^{:tag ~type :borrow true} ~'x] ~'x)))",
    );
    assert_eq!(eval(s, "(written ^{:tag s64} x)"), "\"(array '{:tag s64})\" : string");
    assert_eq!(eval(s, "(written ^s64 ^:borrow x)"), "\"(array 's64 ':borrow)\" : string");
    assert_eq!(eval(s, "(typed byte u8)"), "byte : (Fn [u8] u8)");
    assert_eq!(eval(s, "(typed bytes (Array u8))"), "bytes : (Fn [(Array u8)] (Array u8))");
}
