//! Going on in a copy of a session gives the same as going on in the original.

#[path = "../../../crates/abel-session/tests/cases/mod.rs"]
mod cases;

use abel_compiler::emit::Options;
use images::{Failure, Runtime, Session};
use std::path::Path;

const CHECKED: Options = Options { checked: true, fault: None, names: false, naive: false };

/// Runs a file of the corpus. Before each form, the session is copied. The form is evaluated in the
/// copy first and then in the original. Returns how many forms worked and how many trapped.
fn run(path: &Path) -> (usize, usize) {
    let text = std::fs::read_to_string(path).unwrap();
    let mut session = Session::new(CHECKED);
    let (mut worked, mut trapped) = (0, 0);
    for case in cases::parse(&text) {
        let place = format!("{}:{}", path.display(), case.line);
        let image = session.runtime.image();
        let mut copies = [Runtime::restore(&session.engine, &image).unwrap()];
        copies[0].check().unwrap_or_else(|e| panic!("{place}: after restoring: {e}"));
        match session.eval(&case.source, &mut copies) {
            Ok(printed) => {
                worked += 1;
                assert_eq!(printed[0], printed[1], "{place}");
                if let Some((expected, _)) =
                    case.expected.as_ref().and_then(|e| e.rsplit_once(" : "))
                {
                    assert_eq!(printed[0].rsplit_once(" : ").unwrap().0, expected, "{place}");
                }
                for runtime in copies.iter_mut().chain([&mut session.runtime]) {
                    runtime.check().unwrap_or_else(|e| panic!("{place}: {e}"));
                }
                // The copy and the original didn't influence each other.
                session.runtime = copies.into_iter().next().unwrap();
            }
            Err(Failure::Compile(_)) => {}
            Err(Failure::Trap(error)) => {
                trapped += 1;
                let text = format!("{error:?}");
                let expects =
                    |start| case.expected.as_ref().is_some_and(|e: &String| e.starts_with(start));
                assert!(expects("trap"), "{place}: {text}");
            }
        }
    }
    (worked, trapped)
}

#[test]
fn copies_of_corpus_sessions_go_on() {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/corpus");
    let files: Vec<_> = directory.read_dir().unwrap().map(|e| e.unwrap().path()).collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let counts = std::sync::Mutex::new((0, 0));
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                while let Some(file) =
                    files.get(next.fetch_add(1, std::sync::atomic::Ordering::SeqCst))
                {
                    let found = run(file);
                    let mut all = counts.lock().unwrap();
                    *all = (all.0 + found.0, all.1 + found.1);
                }
            });
        }
    });
    let (worked, trapped) = counts.into_inner().unwrap();
    println!("{worked} forms worked and {trapped} trapped");
    assert!(worked > 1000 && trapped > 20, "{worked} {trapped}");
}

/// Atoms, closures, string literals and the last value are in an image, and a copy has its own.
#[test]
fn copies_are_separate() {
    let mut session = Session::new(CHECKED);
    for text in [
        "(def counter (atom 10))",
        "(defn adder [n] (fn [x] (+ x n)))",
        "(def add-two (adder 2))",
        "(defn greet [] \"hello\")",
        "(def greeting (greet))",
        "(+ 20 1)",
    ] {
        session.eval(text, &mut []).unwrap();
    }
    let image = session.runtime.image();
    let mut copy = Runtime::restore(&session.engine, &image).unwrap();
    // Only the copy changes. Both have one compiler, so this must not be what `*1` stands for.
    std::mem::swap(&mut session.runtime, &mut copy);
    session.eval("(def changed (reset! counter 99))", &mut []).unwrap();
    session.runtime.check().unwrap();
    std::mem::swap(&mut session.runtime, &mut copy);
    copy.check().unwrap();
    let mut value = |text: &str| session.eval(text, &mut []).unwrap().remove(0);
    assert_eq!(value("*1"), "21 : s64");
    assert_eq!(value("@counter"), "10 : s64");
    assert_eq!(value("(add-two 5)"), "7 : s64");
    assert_eq!(value("[(greet) greeting]"), "[\"hello\" \"hello\"] : (Vec string)");
    session.runtime.check().unwrap();

    // Each module makes its literals once. Without its private globals, every copy would add them
    // again, and nothing frees those.
    session.eval("(greet)", &mut []).unwrap();
    for _ in 0..3 {
        let image = session.runtime.image();
        session.runtime = Runtime::restore(&session.engine, &image).unwrap();
        session.eval("(greet)", &mut []).unwrap();
        assert_eq!(session.runtime.literals(), 1);
    }
}
