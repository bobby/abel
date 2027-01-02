//! Sessions go on from an image as they would have without it.

mod cases;

use abel_compiler::NoLoader;
use abel_compiler::emit::Options;
use abel_session::standard::{Input, Ready, Source, Streams};
use abel_session::{Error, Session};
use abel_wit::Packages;
use cases::{Case, describe, is_definition, parse, read};
use std::io::Write;
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

const CHECKED: Options = Options { checked: true, fault: None, names: false, naive: false };

fn session(packages: Packages) -> Session {
    let mut session = Session::with_options(Box::new(NoLoader), packages, CHECKED).unwrap();
    session.compiler.keep_last = true;
    session
}

fn eval(session: &mut Session, text: &str) -> Result<String, Error> {
    let form = read(&mut session.compiler.sources, text);
    session.eval(&form).map(|evaluated| evaluated.typed())
}

fn value(session: &mut Session, text: &str) -> String {
    eval(session, text).unwrap_or_else(|error| panic!("{text}: {}", describe(&error)))
}

fn results(cases: &[Case], restores: bool) -> Vec<String> {
    let mut session = session(Packages::default());
    let mut branches = Vec::new();
    let result = |case: &Case| {
        let result = match eval(&mut session, &case.source) {
            Ok(_) if is_definition(case) => "defined".to_owned(),
            Ok(typed) => typed,
            Err(error) => describe(&error),
        };
        if restores {
            let image = session.image();
            // Some go on for a while in parallel.
            branches.push(session.go_to(&image).unwrap());
            if branches.len() > 3 {
                branches.remove(0);
            }
        }
        match session.check_memory() {
            Ok(()) => result,
            Err(problems) => format!("{result}, but in memory: {problems}"),
        }
    };
    cases.iter().map(result).collect()
}

/// This is how a session with undo differs from one without: each form runs in another store.
#[test]
fn corpus_sessions_go_on_from_images() {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/corpus");
    let files: Vec<_> = directory.read_dir().unwrap().map(|e| e.unwrap().path()).collect();
    let (next, problems) = (AtomicUsize::new(0), Mutex::new(Vec::new()));
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                while let Some(file) = files.get(next.fetch_add(1, Ordering::SeqCst)) {
                    let cases = parse(&std::fs::read_to_string(file).unwrap());
                    let (expected, found) = (results(&cases, false), results(&cases, true));
                    for ((case, expected), found) in cases.iter().zip(expected).zip(found) {
                        if expected != found {
                            let place = format!("{}:{}", file.display(), case.line);
                            let problem = format!("{place}: {found} and not {expected}");
                            problems.lock().unwrap().push(problem);
                        }
                    }
                }
            });
        }
    });
    let problems = problems.into_inner().unwrap();
    assert!(problems.is_empty(), "{} problems\n{}", problems.len(), problems.join("\n"));
}

#[test]
fn branches_are_separate() {
    let mut session = session(Packages::default());
    for text in ["(def n (atom 1))", "(defn f [] \"old\")", "(f)"] {
        value(&mut session, text);
    }
    let image = session.image();
    assert_eq!(value(&mut session, "(do (reset! n 2) @n)"), "2 : s64");
    value(&mut session, "(defn f [] \"new\")");
    value(&mut session, "(defrecord Point [^s64 x])");
    value(&mut session, "(def p (->Point 1))");
    let revision = session.compiler.revision();

    let first = session.go_to(&image).unwrap();
    assert_eq!(value(&mut session, "*1"), "\"old\" : string");
    assert_eq!(value(&mut session, "(f)"), "\"old\" : string");
    assert_eq!(value(&mut session, "@n"), "1 : s64");
    assert!(matches!(eval(&mut session, "p"), Err(Error::Compile(_))));
    // What is new here isn't what has the same place there.
    value(&mut session, "(defrecord Other [^string name])");
    value(&mut session, "(def p (->Other \"here\"))");
    assert_eq!(value(&mut session, "(:name p)"), "\"here\" : string");
    assert!(session.compiler.revision() > revision, "no revision means two things");

    let second = session.switch(first);
    assert_eq!(value(&mut session, "(:x p)"), "1 : s64");
    assert_eq!(value(&mut session, "(do (swap! n inc) @n)"), "3 : s64");
    assert_eq!(value(&mut session, "(f)"), "\"new\" : string");
    session.check_memory().unwrap();
    session.switch(second);
    assert_eq!(value(&mut session, "(:name p)"), "\"here\" : string");
    assert_eq!(value(&mut session, "@n"), "1 : s64");
    session.check_memory().unwrap();
}

/// A form that failed left its module, whose functions must not come back with an image.
#[test]
fn failed_forms_stay_undone() {
    let mut session = session(Packages::default());
    value(&mut session, "(defn f [] 1)");
    value(&mut session, "(defmacro both [f x] (ok `(do (defn ~f [] 2) (def ~x (quot 1 0)))))");
    let error = eval(&mut session, "(both f x)").unwrap_err();
    assert!(matches!(error, Error::Trap(_)), "{}", describe(&error));
    for _ in 0..2 {
        let image = session.image();
        session.go_to(&image).unwrap();
        assert_eq!(value(&mut session, "(f)"), "1 : s64");
        session.check_memory().unwrap();
    }
}

#[test]
fn images_share_what_is_the_same() {
    let mut session = session(Packages::default());
    value(&mut session, "(def big (vec (range 200000)))");
    let first = session.image();
    let size = session.images_size();
    assert!(size > 1_000_000, "{size}");
    value(&mut session, "(def n (atom 1))");
    let second = session.image();
    let both = session.images_size();
    assert!(both < size + 100_000, "{size} and then {both}");
    session.go_to(&first).unwrap();
    let third = session.image();
    assert!(session.images_size() < both + 100_000);
    drop((first, second, third));
    assert_eq!(session.images_size(), 0);
}

#[derive(Clone, Default)]
struct Shared(Arc<Mutex<Vec<u8>>>);

impl Write for Shared {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0.lock().unwrap().extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

fn with_output() -> (Session, Shared) {
    let (mut session, shared) = (session(Packages::wasi()), Shared::default());
    *session.streams() = Streams {
        output: Box::new(shared.clone()),
        error: Box::new(shared.clone()),
        input: Input::Other(Box::new(std::io::empty())),
    };
    (session, shared)
}

/// Lets tasks go on for some time.
fn wait(session: &mut Session, time: Duration) {
    let (interrupter, is_enough) = (session.interrupter(), AtomicBool::new(false));
    let end = Instant::now() + time;
    std::thread::scope(|scope| {
        scope.spawn(|| {
            std::thread::sleep(time);
            is_enough.store(true, Ordering::SeqCst);
            interrupter.wake();
        });
        session.run_tasks(&is_enough);
        std::thread::sleep(end.saturating_duration_since(Instant::now()));
    });
}

/// Tasks of a paused branch go on once it is used again. A copy has none of them, and what they
/// would do at their end isn't seen.
#[test]
fn tasks_belong_to_one_branch() {
    let (mut session, shown) = with_output();
    let text = || String::from_utf8(shown.0.lock().unwrap().clone()).unwrap();
    value(&mut session, "(ns user (:require [abel.time :as t]))");
    value(&mut session, "(def ticks (atom 0))");
    value(
        &mut session,
        "(def ticking (spawn (loop [i 0] (if (= i -1) i (do (t/sleep (t/ms 5)) (swap! ticks inc)
           (println \"tick\") (recur (inc i)))))))",
    );
    wait(&mut session, Duration::from_millis(100));
    assert!(text().contains("tick"));
    let image = session.image();
    assert_eq!(image.open().tasks, 1);

    let first = session.go_to(&image).unwrap();
    session.check_memory().unwrap();
    assert!(!session.has_tasks());
    let (before, count) = (text(), value(&mut session, "@ticks"));
    wait(&mut session, Duration::from_millis(50));
    assert_eq!((text(), value(&mut session, "@ticks")), (before, count));
    // The value of `ticking` is there, and its task was cancelled.
    assert_eq!(value(&mut session, "(try-join ticking)").split(" : ").next(), Some("(none)"));
    value(&mut session, "(cancel ticking)");
    // This has calls of its own.
    value(&mut session, "(t/sleep (t/ms 1))");
    session.check_memory().unwrap();

    let before = text().len();
    session.switch(first);
    wait(&mut session, Duration::from_millis(100));
    assert!(text().len() > before, "the task goes on");
    assert!(session.take_task_failures().is_empty());
    value(&mut session, "(cancel ticking)");
    assert!(!session.has_tasks());
    session.check_memory().unwrap();
}

/// Input that is there once it is allowed.
#[derive(Default)]
struct Later(AtomicBool);

impl Source for Later {
    fn read(&self, _: usize) -> Option<std::io::Result<Vec<u8>>> {
        self.0.swap(false, Ordering::SeqCst).then(|| Ok(b"line\n".to_vec()))
    }
}

/// Values can have the numbers of tasks that wait. In a copy, they must not wait for these.
#[test]
fn values_forget_tasks_that_are_gone() {
    let (mut session, _) = with_output();
    let input = Arc::new(Later::default());
    session.streams().input = Input::Process(Ready::new(input.clone()));
    value(&mut session, "(ns user (:require [abel.time :as t]))");
    value(&mut session, "(deflazy slow (do (t/sleep (t/ms 20)) 5))");
    value(&mut session, "(def first-user (spawn slow))");
    value(&mut session, "(def second-user (spawn slow))");
    value(&mut session, "(def reader (spawn (read-line)))");
    let image = session.image();
    assert_eq!(image.open().tasks, 3);

    let first = session.go_to(&image).unwrap();
    session.check_memory().unwrap();
    assert_eq!(value(&mut session, "slow"), "5 : s64");
    input.0.store(true, Ordering::SeqCst);
    assert_eq!(value(&mut session, "(read-line)"), "(some \"line\") : (Option string)");
    assert_eq!(value(&mut session, "(try-join second-user)"), "(none) : (Option s64)");
    session.check_memory().unwrap();

    session.switch(first);
    assert_eq!(value(&mut session, "(join second-user)"), "5 : s64");
    input.0.store(true, Ordering::SeqCst);
    assert_eq!(value(&mut session, "(join reader)"), "(some \"line\") : (Option string)");
    session.check_memory().unwrap();
}
