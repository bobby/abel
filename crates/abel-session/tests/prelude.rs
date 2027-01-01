//! Sessions that start with what is compiled when Abel is built. All other tests of this crate
//! compile the library themselves.

mod cases;

use abel_compiler::NoLoader;
use abel_session::Session;
use abel_session::prelude::{self, Native};
use abel_wit::Packages;
use cases::{describe, is_definition, parse, read};
use std::path::Path;
use std::sync::{Mutex, Once};

/// What is counted is the same for all threads.
static ALONE: Mutex<()> = Mutex::new(());

fn session() -> Session {
    static PROVIDED: Once = Once::new();
    PROVIDED.call_once(|| {
        let bytes = prelude::build(Native::Here).unwrap().leak();
        // SAFETY: `build` made it.
        assert!(unsafe { prelude::provide(bytes) });
    });
    Session::new(Box::new(NoLoader), Packages::wasi()).unwrap()
}

fn eval(session: &mut Session, text: &str) -> String {
    let form = read(&mut session.compiler.sources, text);
    session.eval(&form).map_or_else(|e| describe(&e), |evaluated| evaluated.typed())
}

#[test]
fn everything_works_as_without_it() {
    let _alone = ALONE.lock();
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/corpus");
    let check_file = |path: std::path::PathBuf| {
        let mut session = session();
        let mut report = String::new();
        for case in parse(&std::fs::read_to_string(&path).unwrap()) {
            let mut result = eval(&mut session, &case.source);
            if is_definition(&case) && case.expected.is_none() && !result.starts_with("error") {
                result = "defined".to_owned();
            }
            if let Err(problems) = session.check_memory() {
                result += &format!(", but in memory: {problems}");
            }
            let expected = case.expected.as_deref().unwrap_or("defined");
            if result != expected {
                let place = format!("{}:{}", path.display(), case.line);
                report += &format!("{place}: {}\n  {expected}\n  {result}\n", case.source);
            }
        }
        report
    };
    let report: String = std::thread::scope(|scope| {
        let files = directory.read_dir().unwrap().map(|entry| entry.unwrap().path());
        let threads: Vec<_> = files.map(|path| scope.spawn(|| check_file(path))).collect();
        threads.into_iter().map(|thread| thread.join().unwrap()).collect()
    });
    assert!(report.is_empty(), "\n{report}");
}

/// Only the forms themselves are compiled.
#[test]
fn nothing_is_compiled_twice() {
    let _alone = ALONE.lock();
    let mut session = session();
    let before = prelude::counts();
    for (form, expected) in [
        ("(println (map inc [1 2]))", "unit : unit"),
        ("(-> {\"a\" 1} (assoc \"b\" 2) (get \"b\"))", "(some 2) : (Option s64)"),
        (
            "(ns a (:require [abel.time :as t] [abel.test :refer [deftest is]] [abel.fs :as f]))",
            "in a",
        ),
        ("(deftest one (is (= 1 1)))", "one : (Fn [] unit)"),
        ("(one)", "unit : unit"),
        ("(t/sleep (t/ms 1))", "unit : unit"),
        ("(ok? (f/slurp \"nothing\"))", "false : bool"),
    ] {
        assert_eq!(eval(&mut session, form), expected);
    }
    let after = prelude::counts();
    assert_eq!(after.compiled, before.compiled);
    assert!(after.loaded > before.loaded + 5, "{after:?}");
}

/// Namespaces that nobody has required are there, but can't be seen.
#[test]
fn namespaces_must_be_required() {
    let mut session = session();
    let result = eval(&mut session, "(abel.string/trim \" a \")");
    assert!(result.starts_with("error: "), "{result}");
    eval(&mut session, "(ns a (:require [abel.string :as s]))");
    assert_eq!(eval(&mut session, "(s/trim \" a \")"), "\"a\" : string");
    let result = eval(&mut session, "(abel.common/common)");
    assert!(result.starts_with("error: "), "{result}");
}

#[test]
fn traps_in_the_library_are_explained() {
    let mut session = session();
    let form = read(&mut session.compiler.sources, "(reduce + (into [] (array)))");
    let expected = "trap: the collection is empty";
    assert_eq!(eval(&mut session, "(let [^(Vec s64) v []] (reduce + v))"), expected);
    let error = session.eval(&form).unwrap_err();
    assert!(!error.render(&session.compiler.sources, false).contains("abel/core.abel"));
}
