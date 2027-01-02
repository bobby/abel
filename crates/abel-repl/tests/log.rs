//! What clients learn from the log of a session.

use abel_compiler::NoLoader;
use abel_repl::{
    Action, Answer, Client, Code, Door, Engine, Event, Events, LIMIT, Listener, Outcome, Position,
    Request, Role, Stream, What, last_log, queue, read_log, unfinished,
};
use abel_session::Session;
use abel_wit::Packages;
use std::sync::mpsc::{Sender, channel};
use std::time::Duration;

fn engine() -> Engine {
    Engine::new(Session::new(Box::new(NoLoader), Packages::wasi()).unwrap())
}

/// Runs an engine until `clients` is done.
fn run(mut engine: Engine, clients: impl FnOnce(&Door) + Send) {
    let door = engine.door();
    let owner = door.join(Role::Owner, queue(LIMIT).0);
    std::thread::scope(|scope| {
        scope.spawn(move || {
            let _owner = owner;
            clients(&door);
        });
        engine.run();
    });
}

fn join(door: &Door) -> (Client, Events) {
    let (ear, events) = queue(LIMIT);
    (door.join(Role::Guest, ear), events)
}

fn eval(text: &str) -> Action {
    Action::Eval { code: Code::new("test", text), goes_on: false, has_commands: false }
}

/// Everything up to the end of a request of the client.
fn until_done(events: &mut Events, id: &str) -> Vec<Event> {
    let mut all = Vec::new();
    loop {
        let event = events.next().expect("it is connected");
        let is_last = event.request.as_deref() == Some(id) && matches!(event.what, What::Done(_));
        all.push(event);
        if is_last {
            return all;
        }
    }
}

fn kinds(events: &[Event]) -> Vec<String> {
    let kind = |event: &Event| {
        let text = format!("{:?}", event.what);
        text.split(|c: char| !c.is_alphanumeric()).next().unwrap().to_owned()
    };
    events.iter().map(kind).collect()
}

const FOREVER: &str = "(loop [i 0] (if (< i 0) i (recur (inc i))))";

#[test]
fn each_form_is_logged_before_it_runs() {
    run(engine(), |door| {
        let (client, mut events) = join(door);
        client.subscribe("all", Some(0));
        let Some(What::Done(Ok(Answer::Subscribed { client: own, is_complete, .. }))) =
            events.next().map(|event| event.what)
        else {
            panic!("it is answered first")
        };
        assert!(own == client.id() && is_complete);
        assert_eq!(kinds(&[events.next().unwrap()]), ["Started"]);

        client.send(Request::new("1", eval("(println 1) (def x 2) (+ x \"a\")")));
        let all = until_done(&mut events, "1");
        let expected = [
            ["Submitted", "Prepared", "Output", "Evaluated"].as_slice(),
            &["Submitted", "Prepared", "Evaluated"],
            &["Submitted", "Rejected", "Done"],
        ];
        assert_eq!(kinds(&all), expected.concat());
        let What::Submitted(form) = &all[4].what else { panic!("{all:?}") };
        assert_eq!((&*form.text, form.line, form.column), ("(def x 2)", 1, 13));
        assert!(all.windows(2).all(|two| two[0].position < two[1].position));
        assert!(all.iter().all(|event| event.client == Some(own) && event.time > 0));

        client.send(Request::new("2", eval("(quot 1 0)")));
        let all = kinds(&until_done(&mut events, "2"));
        assert_eq!(all, ["Submitted", "Prepared", "Failed", "Done"]);
        client.send(Request::new("3", eval("(def y")));
        assert_eq!(kinds(&until_done(&mut events, "3")), ["Submitted", "Rejected", "Done"]);
        // A question isn't in the log.
        client.send(Request::new("4", Action::Describe("x".into())));
        let all = until_done(&mut events, "4");
        assert_eq!((all.len(), all[0].position), (1, None));
    });
}

/// Someone who changes code can be sure that nobody else has changed it.
#[test]
fn changes_can_expect_a_revision() {
    run(engine(), |door| {
        let ((a, mut of_a), (b, mut of_b)) = (join(door), join(door));
        let mut ask = |expected, text: &str| {
            a.send(Request { expected, ..Request::new("1", eval(text)) });
            until_done(&mut of_a, "1").pop().unwrap().what
        };
        let revision = |what: What| match what {
            What::Done(Ok(Answer::Evaluated { ok: true, revision, .. })) => revision,
            other => panic!("{other:?}"),
        };
        let first = revision(ask(None, "(def x 1)"));
        // A value changes no definition.
        assert_eq!(revision(ask(Some(first), "(+ x 1)")), first);
        b.send(Request::new("1", eval("(+ x 2) (def x 3)")));
        let second = revision(until_done(&mut of_b, "1").pop().unwrap().what);
        assert!(second > first);
        assert_eq!(ask(Some(first), "(def x 4)"), What::Done(Ok(Answer::Stale(second))));
        assert!(revision(ask(Some(second), "(assert (= x 3)) (def x 5)")) > second);
    });
}

#[test]
fn output_of_tasks_has_no_request() {
    run(engine(), |door| {
        let (client, mut events) = join(door);
        client.send(Request::new(
            "1",
            eval(
                "(ns user (:require [abel.time :as t]))
(spawn (t/sleep (t/ms 50)) (println \"late\"))",
            ),
        ));
        until_done(&mut events, "1");
        let event = events.next().unwrap();
        assert_eq!((event.client, event.request), (None, None));
        assert_eq!(event.what, What::Output(Stream::Output, "late\n".into()));
        assert!(event.position.is_some());
    });
}

/// Supplies lines, one at a time and not at once.
struct Typing(Vec<&'static str>, bool, Sender<Event>);

impl Listener for Typing {
    fn hear(&mut self, event: Event) -> bool {
        self.2.send(event).is_ok()
    }

    fn input(&mut self, _: usize) -> Option<std::io::Result<Vec<u8>>> {
        self.1 = !self.1;
        if self.1 {
            return None;
        }
        Some(Ok(self.0.pop().map(|line| line.as_bytes().to_vec()).unwrap_or_default()))
    }
}

#[test]
fn only_the_owner_supplies_input() {
    let mut engine = engine();
    let door = engine.door();
    std::thread::scope(|scope| {
        scope.spawn(move || {
            let (sender, heard) = channel();
            let owner =
                door.join(Role::Owner, Typing(vec!["three\n", "one\ntwo\n"], false, sender));
            let (guest, mut events) = join(&door);
            let value = |event: &Event| match &event.what {
                What::Evaluated { outcome: Outcome::Value { text, .. }, .. } => Some(text.clone()),
                _ => None,
            };
            let mut of_guest = || {
                guest.send(Request::new("1", eval("(read-line)")));
                let all = until_done(&mut events, "1");
                all.iter().filter_map(value).collect::<Vec<_>>()
            };
            let of_owner = |text: &str| {
                owner.send(Request::new("2", eval(text)));
                let is_done = |event: &Event| matches!(event.what, What::Done(_));
                let all: Vec<_> = heard.iter().take_while(|event| !is_done(event)).collect();
                all.iter().filter_map(value).collect::<Vec<_>>()
            };
            // Neither the end for the guest nor what it could take changes anything for the owner.
            assert_eq!(of_guest(), ["(none)"]);
            assert_eq!(of_owner("(read-line)"), ["(some \"one\")"]);
            assert_eq!(of_guest(), ["(none)"]);
            let rest = ["(some \"two\")", "(some \"three\")", "(none)", "(none)"];
            assert_eq!(of_owner("(read-line) (read-line) (read-line) (read-line)"), rest);
        });
        engine.run();
    });
}

/// Input that never comes.
struct Silent(Sender<Event>);

impl Listener for Silent {
    fn hear(&mut self, event: Event) -> bool {
        self.0.send(event).is_ok()
    }

    fn input(&mut self, _: usize) -> Option<std::io::Result<Vec<u8>>> {
        None
    }
}

/// Stopping `read-line` stops nothing that comes later.
#[test]
fn waiting_for_input_can_be_interrupted() {
    let mut engine = engine();
    let door = engine.door();
    std::thread::scope(|scope| {
        scope.spawn(move || {
            let (sender, heard) = channel();
            let owner = door.join(Role::Owner, Silent(sender));
            let eval = |text: &str, interrupts| {
                owner.send(Request::new("1", eval(text)));
                if interrupts {
                    std::thread::sleep(Duration::from_millis(100));
                    owner.interrupt();
                }
                loop {
                    let event = heard.recv_timeout(Duration::from_secs(20)).unwrap();
                    if let What::Done(Ok(Answer::Evaluated { ok, .. })) = event.what {
                        return ok;
                    }
                }
            };
            assert!(eval("(ns user (:require [abel.time :as t]))", false));
            for later in ["(t/sleep (t/ms 1))", "(spawn (t/sleep (t/ms 1)) 1)", "(read-line)"] {
                let waits = later == "(read-line)";
                assert!(!eval("(read-line)", true));
                assert_eq!(eval(later, waits), !waits, "{later}");
                assert!(eval("(t/sleep (t/ms 1))", false), "after {later}");
            }
        });
        engine.run();
    });
}

/// An interrupt can come between any two steps of printing, and the next text is printed anyway.
#[test]
fn printing_goes_on_after_interrupts() {
    run(engine(), |door| {
        let (client, mut events) = join(door);
        for i in 0..300 {
            client.send(Request::new(
                "1",
                eval("(loop [i 0] (println i) (if (< i 0) i (recur (inc i))))"),
            ));
            while !matches!(events.next().unwrap().what, What::Output(..)) {}
            std::thread::sleep(Duration::from_micros(i % 50 * 37));
            client.interrupt();
            until_done(&mut events, "1");
            client.send(Request::new("2", eval("(println \"next\")")));
            let all = until_done(&mut events, "2");
            // Text that waited for its turn can come first.
            let is_next =
                |what: &What| matches!(what, What::Output(_, text) if text.ends_with("next\n"));
            assert!(all.iter().any(|event| is_next(&event.what)), "{all:?}");
        }
    });
}

struct Random(u64);

impl Random {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
}

/// Output can be split differently for each client.
fn joined(events: Vec<Event>) -> Vec<(Option<u64>, Option<String>, What)> {
    let mut all: Vec<(Option<u64>, Option<String>, What)> = Vec::new();
    for Event { client, request, what, .. } in events {
        if let What::Output(stream, text) = &what
            && let Some((before, of, What::Output(last, whole))) = all.last_mut()
            && (&*before, &*of, &*last) == (&client, &request, stream)
        {
            whole.push_str(text);
        } else {
            all.push((client, request, what));
        }
    }
    all
}

/// Clients that send anything, interrupt, leave and come back all see one order, each event once.
#[test]
fn reconnected_clients_miss_nothing() {
    run(engine(), |door| {
        let watch = |random: &mut Random, own: usize| {
            let (mut client, mut events) = join(door);
            client.subscribe("s", Some(0));
            let (mut seen, mut last) = (Vec::<Event>::new(), 0 as Position);
            let mut take = |events: &mut Events, last: &mut Position, until: &str| loop {
                let event = events.next().expect("it is connected");
                let is_end =
                    event.request.as_deref() == Some(until) && matches!(event.what, What::Done(_));
                if let Some(position) = event.position {
                    assert!(position > *last, "{position} comes after {last}");
                    *last = position;
                    seen.push(event);
                } else {
                    assert!(matches!(
                        event.what,
                        What::Done(Ok(Answer::Subscribed { is_complete: true, .. }))
                    ));
                }
                if is_end {
                    return;
                }
            };
            for i in 0..60 {
                let id = format!("{own}-{i}");
                let text = match random.below(6) {
                    0 => format!("(def x{own} {i})"),
                    1 => "(dotimes [i 20] (println i))".into(),
                    2 => "(quot 1 0)".into(),
                    3 => "(+ 1".into(),
                    4 => format!("(println \"on\") {FOREVER}"),
                    _ => format!("{i} {own}"),
                };
                client.send(Request::new(&id, eval(&text)));
                if text.contains("loop") {
                    // It may not have started yet, so once isn't enough.
                    std::thread::scope(|scope| {
                        let (client, (done, is_done)) = (&client, channel::<()>());
                        scope.spawn(move || {
                            while is_done.recv_timeout(Duration::from_millis(5)).is_err() {
                                client.interrupt();
                            }
                        });
                        take(&mut events, &mut last, &id);
                        done.send(()).unwrap();
                    });
                } else if random.below(3) == 0 {
                    // What it asked for goes on without it.
                    drop((client, events));
                    (client, events) = join(door);
                    client.subscribe("s", Some(last));
                } else if random.below(2) == 0 {
                    take(&mut events, &mut last, &id);
                }
            }
            let end = format!("end-{own}");
            client.send(Request::new(&end, eval("nil-or-not")));
            take(&mut events, &mut last, &end);
            (client, events, seen, last)
        };
        let all: Vec<_> = std::thread::scope(|scope| {
            let start = |own| scope.spawn(move || watch(&mut Random(77 + own as u64), own));
            let all: Vec<_> = (0..3).map(start).collect();
            all.into_iter().map(|one| one.join().unwrap()).collect()
        });
        // Everyone reads up to the same last event.
        let end = all.iter().map(|one| one.3).max().unwrap();
        let all = all.into_iter().map(|(client, mut events, mut seen, mut last)| {
            while last < end {
                let event = events.next().unwrap();
                last = event.position.unwrap();
                seen.push(event);
            }
            drop(client);
            joined(seen)
        });
        let all: Vec<_> = all.collect();
        assert!(all[0].len() > 400, "{}", all[0].len());
        assert!(all[0] == all[1] && all[1] == all[2]);
    });
}

#[test]
fn logs_can_be_read_again() {
    let project = tempfile::tempdir().unwrap();
    assert_eq!(last_log(project.path()).unwrap(), None);
    let mut engine = engine();
    let directory = engine.record(project.path()).unwrap();
    let mut heard = Vec::new();
    run(engine, |door| {
        let (client, mut events) = join(door);
        client.subscribe("s", Some(0));
        client.send(Request::new(
            "1",
            eval("(defn f [^s64 n] (println n) (inc n)) (f 1) (quot 1 0)"),
        ));
        heard = until_done(&mut events, "1");
        heard.remove(0);
    });
    assert_eq!(last_log(project.path()).unwrap().as_deref(), Some(&*directory));
    let events = read_log(&directory).unwrap();
    assert_eq!(events, heard);
    assert_eq!(unfinished(&events), None);
    let patches = events.iter().filter_map(|event| match &event.what {
        What::Prepared { revision, patch } => Some((*revision, patch.clone().unwrap())),
        _ => None,
    });
    for (revision, hash) in patches {
        let bytes = std::fs::read(directory.join("blobs").join(hash)).unwrap();
        assert_eq!(abel_compiler::Patch::from_bytes(&bytes).unwrap().revision, revision);
    }

    // If the process is killed, the last line can be cut anywhere.
    let path = directory.join("log.jsonl");
    let text = std::fs::read(&path).unwrap();
    let start = text[..text.len() - 1].iter().rposition(|byte| *byte == b'\n').unwrap() + 1;
    for end in [start, start + 1, text.len() - 1] {
        std::fs::write(&path, &text[..end]).unwrap();
        assert_eq!(read_log(&directory).unwrap(), events[..events.len() - 1]);
    }
    let cut = events.iter().rposition(|event| matches!(event.what, What::Failed(_))).unwrap();
    let Some(Event { what: What::Submitted(form), .. }) = unfinished(&events[..cut]) else {
        panic!("its end isn't there")
    };
    assert_eq!(form.text, "(quot 1 0)");

    #[cfg(unix)]
    for path in [&path, &directory, &project.path().join(".abel")] {
        let mode = std::os::unix::fs::PermissionsExt::mode(&path.metadata().unwrap().permissions());
        assert_eq!(mode & 0o077, 0, "{}", path.display());
    }
}
