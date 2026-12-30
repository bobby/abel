//! Syntax values and macros, beyond what the corpus covers.

use abel_compiler::Loader;
use abel_compiler::emit::Options;
use abel_session::{Error, Evaluated, Session};
use abel_syntax::read_all;
use abel_wit::Packages;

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
    let checked = Options { checked: true, fault: None };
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
        Ok(evaluated) => evaluated.to_string(),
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
    assert_eq!(eval(s, "(nest 'x 10000)"), "... : Syntax");
}
