//! Sessions that write what they get from outside to a log, and do the same again from that.

use abel_compiler::NoLoader;
use abel_repl::{
    Action, Answer, Client, Code, Door, Engine, Event, Events, LIMIT, Listener, Moved, Outcome,
    Recording, Replayed, Request, Role, What, last_log, queue, read_log,
};
use abel_session::Session;
use abel_session::packed::Packed;
use abel_wit::Packages;
use std::path::{Path, PathBuf};
use std::sync::mpsc::RecvTimeoutError;
use std::time::Duration;
use tempfile::TempDir;

/// Hears everything, and types two lines and a bit.
struct Person(Box<dyn Listener>, Vec<u8>);

impl Listener for Person {
    fn hear(&mut self, event: Event) -> bool {
        self.0.hear(event)
    }

    fn input(&mut self, count: usize) -> Option<std::io::Result<Vec<u8>>> {
        let count = count.min(self.1.len()).min(5);
        Some(Ok(self.1.drain(..count).collect()))
    }
}

struct Member {
    client: Client,
    events: Events,
}

impl Member {
    fn join(door: &Door, role: Role) -> Self {
        let (ear, events) = queue(LIMIT);
        let person = Person(Box::new(ear), b"one\ntwo\nrest".to_vec());
        Self { client: door.join(role, person), events }
    }

    fn ask(&mut self, action: Action) -> (Vec<What>, Result<Answer, String>) {
        self.client.send(Request::new("1", action));
        let mut all = Vec::new();
        loop {
            match self.events.next().unwrap().what {
                What::Done(result) => return (all, result),
                what => all.push(what),
            }
        }
    }

    fn eval(&mut self, text: &str) -> String {
        let code = Code::new("repl", text);
        let (all, _) = self.ask(Action::Eval { code, goes_on: true, has_commands: false });
        let mut shown = all.iter().filter_map(show);
        shown.next_back().expect("it has a form").1
    }

    /// Interrupts a form after a while.
    fn stop(&mut self, text: &str) {
        std::thread::scope(|scope| {
            let client = &self.client;
            let (done, is_done) = std::sync::mpsc::channel::<()>();
            scope.spawn(move || {
                let mut wait = Duration::from_millis(100);
                while is_done.recv_timeout(wait) == Err(RecvTimeoutError::Timeout) {
                    client.interrupt();
                    wait = Duration::from_millis(10);
                }
            });
            client.send(Request::new(
                "stop",
                Action::Eval { code: Code::new("repl", text), goes_on: false, has_commands: false },
            ));
            let mut last = None;
            loop {
                match self.events.next().unwrap().what {
                    What::Done(_) => break,
                    what => last = show(&what).or(last),
                }
            }
            drop(done);
            assert!(
                last.as_ref().is_some_and(|(_, text)| text.contains("interrupted")),
                "{last:?}"
            );
        });
    }

    fn go(&mut self, action: Action) -> Moved {
        match self.ask(action).1 {
            Ok(Answer::Moved(moved)) => moved,
            other => panic!("{other:?}"),
        }
    }
}

/// What there is to see of an event, and its kind.
fn show(what: &What) -> Option<(&'static str, String)> {
    Some(match what {
        What::Evaluated { outcome: Outcome::Value { text, ty }, .. } => {
            ("value", format!("{text} : {ty}"))
        }
        What::Evaluated { outcome, .. } => ("outcome", format!("{outcome:?}")),
        What::Rejected(all) => ("rejected", all[0].message.clone()),
        What::Failed(all) => ("failed", all[0].message.clone()),
        What::Output(_, text) => ("output", text.clone()),
        _ => return None,
    })
}

/// Records what `action` does, in a new directory.
fn record(action: impl FnOnce(Member, &Door) + Send) -> (TempDir, PathBuf) {
    let project = tempfile::tempdir().unwrap();
    let mut session = Session::new(Box::new(NoLoader), Packages::wasi()).unwrap();
    session.record();
    let mut engine = Engine::new(session);
    let directory = engine.record_effects(project.path(), &Packed::default()).unwrap();
    let door = engine.door();
    std::thread::scope(|scope| {
        scope.spawn(move || action(Member::join(&door, Role::Owner), &door));
        engine.run();
    });
    assert_eq!(last_log(project.path()).unwrap(), Some(directory.clone()));
    (project, directory)
}

/// Replays a log, and goes on with `action` after that.
fn replay(log: &Path, action: impl FnOnce(Member, &Door) + Send) -> Replayed {
    let mut recording = Recording::read(log).unwrap();
    assert!(recording.is_of_this_version());
    let session = recording.session().unwrap();
    let mut engine = Engine::new(session);
    let replayed = engine.replay(&recording);
    let door = engine.door();
    std::thread::scope(|scope| {
        scope.spawn(move || action(Member::join(&door, Role::Owner), &door));
        engine.run();
    });
    replayed
}

/// All that people saw, with the positions. Output can be in other parts.
fn seen(events: &[Event]) -> Vec<(Option<u64>, (&'static str, String))> {
    let mut all: Vec<(Option<u64>, (&'static str, String))> = Vec::new();
    for event in events {
        match (show(&event.what), all.last_mut()) {
            (None, _) => {}
            (Some(("output", text)), Some((_, ("output", before)))) => *before += &text,
            (Some(one @ ("output", _)), _) => all.push((None, one)),
            (Some(one), _) => all.push((event.position, one)),
        }
    }
    all
}

/// What a log says now, as if it was written by the replay.
fn all_events(door: &Door) -> Vec<Event> {
    let (ear, mut events) = queue(LIMIT);
    let client = door.join(Role::Guest, ear);
    client.subscribe("all", Some(0));
    client.send(Request::new("end", Action::Describe("x".into())));
    let mut all = Vec::new();
    loop {
        let event = events.next().unwrap();
        if event.request.as_deref() == Some("end") {
            return all;
        }
        all.push(event);
    }
}

const REQUIRE: &str = "(ns user (:require [abel.time :as t] [abel.random :as r]))";
const TICKS: &str = "(def ticks (spawn (loop [i 0]
    (if (= i 30) i (do (t/sleep (t/ms 3)) (swap! n inc) (println i) (recur (inc i)))))))";

#[test]
fn everything_from_outside_comes_again() {
    let (_project, log) = record(|mut owner, _| {
        owner.eval(REQUIRE);
        owner.eval("(def n (atom 0))");
        owner.eval("(def started (t/now))");
        owner.eval("(def luck [(r/rand-int 1000000) (r/rand-int 1000000)])");
        owner.eval(TICKS);
        // What tasks do meanwhile isn't always the same.
        std::thread::sleep(Duration::from_millis(20));
        owner.eval("[@n (r/rand-int 1000000)]");
        owner.eval("(read-line)");
        owner.eval("(par [a (do (t/sleep (t/ms 5)) @n) b (read-line)] (str a b))");
        owner.eval("(do (swap! n + 100) (t/sleep (t/ms 4)) (nth [1] @n))");
        owner.eval("(unknown 1)");
        owner.eval("(select [a (do (t/sleep (t/ms 1)) 1)] a [b (do (t/sleep (t/ms 900)) 2)] b)");
        owner.eval("(def lost (spawn (do (t/sleep (t/ms 2)) (quot 1 0))))");
        let loaded = owner.ask(Action::Load {
            file: "app.abel".into(),
            text: "(ns app) (def made (str \"m\" 1)) (defn twice [x] (* 2 x))".into(),
        });
        loaded.1.unwrap();
        owner.eval("(ns user (:require [app :as app] [abel.time :as t]))");
        owner.eval("(str app/made (app/twice @n))");
        owner.eval("(join ticks)");
        owner.eval("(tuple @n started luck)");
    });
    let recorded = read_log(&log).unwrap();
    let replayed = replay(&log, |mut owner, door| {
        // Everybody would have seen the same.
        assert_eq!(seen(&all_events(door)), seen(&recorded));
        assert_eq!(owner.eval("(= (count luck) 2)"), "true : bool");
        // It goes on from there, but what is outside is gone.
        assert!(owner.eval("(t/now)").contains("this is a replay"));
        assert!(owner.eval("(t/sleep (t/ms 1))").contains("this is a replay"));
        assert_eq!(owner.eval("(read-line)"), "(none) : (Option string)");
        assert_eq!(owner.eval("(do (reset! n 1) (app/twice @n))"), "2 : s64");
    });
    assert_eq!(replayed, Replayed { forms: 17, ..Replayed::default() });
}

/// An interrupt stops code anywhere. A replay goes on with the memory of then.
#[test]
fn interrupts_come_at_the_same_place() {
    let (_project, log) = record(|mut owner, _| {
        owner.eval(REQUIRE);
        owner.eval("(def n (atom 0))");
        owner.eval("(def words (atom [\"a\"]))");
        owner.eval(TICKS);
        owner.stop(
            "(loop [i 0]
               (swap! n inc)
               (swap! words conj (str @n))
               (when (> (count @words) 50) (reset! words []))
               (if (< i 0) i (recur (rem (inc i) 7))))",
        );
        owner.eval("[@n (count @words)]");
        // What it printed before is seen again.
        owner.stop("(do (println \"first\") (loop [i 0] (if (< i 0) i (recur (rem (inc i) 7)))))");
        owner.stop("(do (swap! n inc) (t/sleep (t/ms 100000)))");
        owner.stop(
            "(loop [i 0] (if (< i 0) i (do (t/sleep (t/ms 1)) (swap! n inc) (recur (inc i)))))",
        );
        owner.eval("(join ticks)");
        owner.eval("(tuple @n @words)");
        // This one isn't done again, since it never ran.
        owner.eval(
            "(defmacro forever [] (loop [i 0] (if (< i 0) (ok `1) (recur (rem (inc i) 7)))))",
        );
        owner.stop("(forever)");
        owner.eval("@n");
    });
    let recorded = read_log(&log).unwrap();
    let replayed = replay(&log, |mut owner, door| {
        let found = seen(&all_events(door));
        let is_macro = |text: &str| text.ends_with("failed: interrupted");
        let known: Vec<_> =
            seen(&recorded).into_iter().filter(|(_, (_, t))| !is_macro(t)).collect();
        assert_eq!(found, known);
        assert!(owner.eval("@n").ends_with(" : s64"));
    });
    assert_eq!(replayed, Replayed { forms: 13, skipped: 1, ..Replayed::default() });
}

#[test]
fn branches_are_the_same() {
    let (_project, log) = record(|mut owner, door| {
        owner.eval(REQUIRE);
        owner.eval("(def n (atom 1))");
        owner.eval("(def t (spawn (do (t/sleep (t/ms 20)) (swap! n + 10))))");
        owner.eval("(reset! n 2)");
        let undone = owner.go(Action::Undo { nearest: false });
        owner.eval("(do (t/sleep (t/ms 30)) @n)");
        // Somebody else works in a fork meanwhile.
        let mut guest = Member::join(door, Role::Guest);
        let forked = guest.go(Action::Fork { at: None });
        guest.eval("(defn f [] (t/now))");
        owner.eval("(defn f [] 5)");
        guest.eval("(str (f) (reset! n 50))");
        owner.eval("[(f) @n]");
        owner.go(Action::Switch(undone.back.unwrap()));
        owner.eval("(do (join t) @n)");
        guest.eval("@n");
        drop(guest);
        owner.ask(Action::Close(forked.branch)).1.unwrap();
        owner.go(Action::Fork { at: Some(8) });
        owner.eval("@n");
    });
    let recorded = read_log(&log).unwrap();
    let replayed = replay(&log, |mut owner, door| {
        assert_eq!(seen(&all_events(door)), seen(&recorded));
        let Ok(Answer::Branches(all)) = owner.ask(Action::Branches).1 else { panic!() };
        assert!(all.len() >= 2, "{all:?}");
    });
    assert_eq!((replayed.problem, replayed.forms), (None, 12));
}

/// Changes lines of a log, and replays it.
fn changed(log: &Path, change: impl Fn(&str) -> String) -> Replayed {
    let text = std::fs::read_to_string(log.join("log.jsonl")).unwrap();
    let new = tempfile::tempdir().unwrap();
    std::fs::create_dir(new.path().join("blobs")).unwrap();
    for blob in std::fs::read_dir(log.join("blobs")).unwrap() {
        let blob = blob.unwrap();
        std::fs::copy(blob.path(), new.path().join("blobs").join(blob.file_name())).unwrap();
    }
    let lines: String = text.lines().map(|line| change(line) + "\n").collect();
    assert_ne!(lines, text, "nothing was changed");
    std::fs::write(new.path().join("log.jsonl"), lines).unwrap();
    replay(new.path(), |mut owner, _| {
        // It can still be used.
        assert_eq!(owner.eval("(+ 1 2)"), "3 : s64");
    })
}

#[test]
fn a_changed_log_is_noticed() {
    let (_project, log) = record(|mut owner, _| {
        owner.eval(REQUIRE);
        owner.eval("(t/sleep (t/ms 2))");
        owner.eval("(str \"a\" (t/now))");
        owner.eval("(+ 1 1)");
    });
    let problem = |replayed: Replayed| replayed.problem.expect("it isn't the same");
    let of = |form: Option<String>| form.unwrap_or_default();

    let (form, text) = problem(changed(&log, |line| line.replace("2000000", "3000000")));
    assert_eq!(of(form), "(t/sleep (t/ms 2))");
    assert!(text.contains("wait-for` with other arguments than in the journal"), "{text}");

    let (form, text) =
        problem(changed(&log, |line| line.replace("clock@0.3.0.now", "clock@0.3.0.get")));
    assert_eq!(of(form), "(str \"a\" (t/now))");
    assert!(text.contains("system-clock@0.3.0.now`, but the journal has a call of"), "{text}");

    let (form, text) = problem(changed(&log, |line| match line.contains("\"Evaluated\"") {
        true => line.replace("\"text\":\"2\"", "\"text\":\"3\""),
        false => line.to_owned(),
    }));
    assert_eq!(of(form), "(+ 1 1)");
    assert_eq!(text, "the result was `3 : s64`, and now it is `2 : s64`");

    // Something that the session doesn't do.
    let (_, text) = problem(changed(&log, |line| match line.contains("system-clock") {
        true => format!("{line}\n{line}"),
        false => line.to_owned(),
    }));
    assert!(text.contains("but the session doesn't get there") || text.contains("next"), "{text}");
}

/// A log ends anywhere if its process is killed.
#[test]
fn a_log_can_end_early() {
    let (_project, log) = record(|mut owner, _| {
        owner.eval(REQUIRE);
        owner.eval("(def n (atom 0))");
        owner.eval("(def t (spawn (loop [i 0] (if (< i 0) i (do (t/sleep (t/ms 1)) (swap! n inc) (recur (inc i)))))))");
        owner.eval("(do (t/sleep (t/ms 20)) (+ 0 @n))");
        owner.eval("(do (t/sleep (t/ms 5)) @n)");
    });
    let text = std::fs::read_to_string(log.join("log.jsonl")).unwrap();
    let count = text.lines().count();
    assert!(count > 30, "{count}");
    let mut kinds = [0; 3];
    for end in (8..count).step_by(3) {
        let lines: String = text.lines().take(end).map(|line| format!("{line}\n")).collect();
        // The last line can be incomplete.
        std::fs::write(log.join("log.jsonl"), lines + "{\"Effect\":{\"Cal").unwrap();
        let replayed = replay(&log, |mut owner, _| {
            assert_eq!(owner.eval("(+ 1 2)"), "3 : s64");
        });
        assert_eq!(replayed.problem, None, "after {end} lines");
        kinds[usize::from(replayed.is_cut_off) + 2 * usize::from(replayed.unfinished.is_some())] +=
            1;
    }
    assert!(kinds[0] > 0 && kinds[2] > 0, "{kinds:?}");
}

#[test]
fn an_ordinary_log_has_no_effects() {
    let project = tempfile::tempdir().unwrap();
    let mut engine = Engine::new(Session::new(Box::new(NoLoader), Packages::wasi()).unwrap());
    let log = engine.record(project.path()).unwrap();
    let problem = Recording::read(&log).err().unwrap();
    assert!(problem.contains("`abel repl --log=effects`"), "{problem}");
    assert!(Recording::read(project.path()).is_err());
}
