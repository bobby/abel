//! Clients of one session, without a terminal or a connection.

use abel_compiler::NoLoader;
use abel_repl::{
    Action, Answer, Client, Code, Command, Door, Engine, Event, Events, LIMIT, Outcome, Request,
    Role, Stream, What, queue,
};
use abel_session::Session;
use abel_wit::Packages;
use std::time::{Duration, Instant};
use wasmtime::component::StreamReader;

/// A client with what it hears.
struct Guest {
    client: Client,
    events: Events,
    count: usize,
}

impl Guest {
    fn new(door: &Door, role: Role, limit: usize) -> Self {
        let (ear, events) = queue(limit);
        Self { client: door.join(role, ear), events, count: 0 }
    }

    fn send(&mut self, action: Action) -> String {
        self.count += 1;
        let id = self.count.to_string();
        self.client.send(Request::new(&id, action));
        id
    }

    fn eval(&mut self, text: &str) -> String {
        let code = Code::new("test", text);
        self.send(Action::Eval { code, goes_on: false, has_commands: false })
    }

    /// The next event. All of them can be stored.
    fn next(&mut self) -> Event {
        let event = self.events.next().expect("it is connected");
        let bytes = postcard::to_allocvec(&event).unwrap();
        assert_eq!(postcard::from_bytes::<Event>(&bytes).unwrap(), event);
        event
    }

    /// What answers a request, with the last answer.
    fn wait(&mut self, id: &str) -> (Vec<What>, Result<Answer, String>) {
        let mut all = Vec::new();
        loop {
            let event = self.next();
            assert_eq!(event.request.as_deref(), Some(id), "{event:?}");
            match event.what {
                What::Done(result) => return (all, result),
                what => all.push(what),
            }
        }
    }

    /// Evaluates something that works, and returns the last value.
    fn value(&mut self, text: &str) -> String {
        let id = self.eval(text);
        let (mut all, result) = self.wait(&id);
        assert!(matches!(result, Ok(Answer::Evaluated { ok: true, .. })), "{text}: {all:?}");
        match all.pop() {
            Some(What::Evaluated { outcome: Outcome::Value { text, .. }, .. }) => text,
            _ => String::new(),
        }
    }
}

/// Runs an engine while its clients do something.
fn with_engine(clients: impl FnOnce(&Door, Guest) + Send) {
    let mut engine = Engine::new(Session::new(Box::new(NoLoader), Packages::wasi()).unwrap());
    let door = engine.door();
    std::thread::scope(|scope| {
        scope.spawn(move || clients(&door, Guest::new(&door, Role::Owner, LIMIT)));
        // This ends when the owner is dropped.
        engine.run();
    });
}

fn guest(door: &Door) -> Guest {
    Guest::new(door, Role::Guest, LIMIT)
}

#[test]
fn clients_have_their_own_namespaces() {
    with_engine(|door, mut owner| {
        owner.value("(ns shop) (def price 3)");
        // A new one starts where the owner is.
        let (mut a, mut b) = (guest(door), guest(door));
        assert_eq!(a.value("price"), "3");
        a.value("(ns other) (def price 4)");
        assert_eq!((a.value("price"), b.value("price")), ("4".into(), "3".into()));
        assert_eq!(owner.value("price"), "3");
        assert_eq!(guest(door).value("price"), "3");

        // One request can be elsewhere.
        let mut request = Request::new("x", Action::Describe("price".into()));
        request.namespace = Some("other".into());
        b.client.send(request.clone());
        let Ok(Answer::Found(Some(found))) = b.wait("x").1 else { panic!("it isn't found") };
        assert_eq!((&*found.namespace, found.place.unwrap().line), ("other", 1));
        request.namespace = Some("nowhere".into());
        b.client.send(request);
        assert!(b.wait("x").1.unwrap_err().contains("isn't loaded"));
        // The last value is the same for all.
        b.value("(+ 1 1)");
        assert_eq!(owner.value("*1"), "2");
    });
}

#[test]
fn interrupts_stop_only_what_the_client_started() {
    with_engine(|door, _owner| {
        let (mut a, mut b) = (guest(door), guest(door));
        let id = a.eval("(println \"on\") (loop [i 0] (if (< i 0) i (recur (inc i)))) 1");
        assert_eq!(a.next().what, What::Output(Stream::Output, "on\n".into()));
        let waits = b.eval("2");
        b.client.interrupt();
        std::thread::sleep(Duration::from_millis(200));
        // It still runs.
        a.client.interrupt();
        let (all, result) = a.wait(&id);
        assert!(matches!(result, Ok(Answer::Evaluated { ok: false, .. })));
        let interrupted =
            |what: &What| matches!(what, What::Failed(all) if all[0].message == "interrupted");
        assert!(all.iter().any(interrupted), "{all:?}");
        assert!(matches!(b.wait(&waits).1, Ok(Answer::Evaluated { ok: true, .. })));
    });
}

#[test]
fn tasks_go_on_between_requests() {
    with_engine(|door, mut owner| {
        let mut a = guest(door);
        owner.value("(ns user (:require [abel.time :as t])) (def n (atom 0))");
        a.value("(ns user (:require [abel.time :as t]))");
        a.value("(spawn (dotimes [_ 5] (t/sleep (t/ms 1)) (swap! n inc)))");
        std::thread::sleep(Duration::from_millis(200));
        assert_eq!(a.value("@n"), "5");
        // Everyone hears of a failure that nobody waits for.
        a.value("(spawn (do (t/sleep (t/ms 1)) (assert false)))");
        for client in [&mut a, &mut owner] {
            let event = client.next();
            let What::Diagnostic(found) = event.what else { panic!("{event:?}") };
            assert_eq!((event.request, &*found.message), (None, "the assertion failed"));
            assert!(found.render(false).contains("(assert false)"));
        }
        let id = a.send(Action::Cancel);
        assert_eq!(a.wait(&id).1, Ok(Answer::Cancelled(false)));
        a.value("(spawn (t/sleep (t/ms 20)) (reset! n 9))");
        let id = a.send(Action::Finish);
        assert_eq!(a.wait(&id).1, Ok(Answer::Finished(true)));
        assert_eq!(a.value("@n"), "9");
    });
}

/// A client that doesn't read what its program writes is disconnected, and its program stops.
#[test]
fn slow_clients_hold_nobody_up() {
    with_engine(|door, mut owner| {
        let mut slow = Guest::new(door, Role::Guest, 100_000);
        let start = Instant::now();
        slow.eval("(loop [i 0] (println \"again and again\") (if (< i 0) i (recur (inc i))))");
        assert_eq!(owner.value("(+ 1 2)"), "3");
        assert!(start.elapsed() < Duration::from_secs(30));
        assert_eq!(slow.events.next(), None);
        // Its later requests change nothing for others.
        slow.eval("(def x 1)");
        assert_eq!(owner.value("x"), "1");
    });
}

#[test]
fn clients_choose_what_follows_a_failure() {
    with_engine(|_, mut owner| {
        let text = "1 (quot 1 0) 2 :repl/help 3";
        let mut eval = |goes_on, has_commands, start| {
            let code = Code { start, ..Code::new("test", text) };
            let id = owner.send(Action::Eval { code, goes_on, has_commands });
            let (all, result) = owner.wait(&id);
            let Ok(Answer::Evaluated { ok, command, .. }) = result else { panic!("{result:?}") };
            let values = all.into_iter().filter_map(|what| match what {
                What::Evaluated { outcome: Outcome::Value { text, .. }, .. } => Some(text),
                _ => None,
            });
            (values.collect::<Vec<_>>().join(" "), ok, command)
        };
        assert_eq!(eval(false, true, 0), ("1".into(), false, None));
        assert_eq!(eval(true, false, 0), ("1 2 :repl/help 3".into(), false, None));
        let end = text.len() - 2;
        let command = Some(Command { name: "help".into(), end });
        assert_eq!(eval(true, true, 0), ("1 2".into(), false, command));
        assert_eq!(eval(true, true, end), ("3".into(), true, None));
    });
}

/// Places stay right when an evaluation starts within its text, and in a part of a file.
#[test]
fn places_are_those_of_the_file() {
    with_engine(|_, mut owner| {
        let code =
            Code { line: 7, column: 3, start: 4, ..Code::new("a.abel", "(f)\n  (quot 1 0)") };
        let id = owner.send(Action::Eval { code, goes_on: false, has_commands: false });
        let (all, _) = owner.wait(&id);
        let [What::Failed(found)] = &all[..] else { panic!("{all:?}") };
        let place = &found[0].places[0];
        assert_eq!((&*place.file, place.line, place.column), ("a.abel", 8, 3));
        assert_eq!(place.excerpt, "  (quot 1 0)");
    });
}

/// Whoever evaluates hears what was lost with the components, and with a task all hear it.
#[test]
fn lost_handles_are_told() {
    let wit = "package demo:disk;
interface disk { blocks: func() -> stream<u8>; crash: func(); crash-later: async func(); }";
    let packages = Packages::parse(wit, None).unwrap();
    let mut session = Session::new(Box::new(NoLoader), packages).unwrap();
    let mut disk = session.host().linker.instance("demo:disk/disk").unwrap();
    disk.func_wrap("blocks", |store, (): ()| Ok((StreamReader::new(store, vec![1u8])?,))).unwrap();
    let fail = || -> wasmtime::Result<()> { Err(wasmtime::format_err!("it is full")) };
    disk.func_wrap("crash", move |_, (): ()| fail()).unwrap();
    disk.func_wrap_concurrent("crash-later", move |_, (): ()| Box::pin(async move { fail() }))
        .unwrap();
    let mut engine = Engine::new(session);
    let door = engine.door();
    std::thread::scope(|scope| {
        scope.spawn(move || {
            let mut owner = Guest::new(&door, Role::Owner, LIMIT);
            owner.value("(ns user (:require [\"demo:disk/disk\" :as disk]))");
            let note = |what: &What| match what {
                What::Restarted(all) => all.to_string(),
                _ => panic!("{what:?}"),
            };
            let expected = "components were started again for `demo:disk/disk`; 1 stream is lost";
            owner.value("(def blocks (disk/blocks))");
            let id = owner.eval("(disk/crash)");
            let (all, _) = owner.wait(&id);
            assert!(matches!(all[0], What::Failed(_)), "{all:?}");
            assert_eq!(all[1..].iter().map(note).collect::<Vec<_>>(), [expected]);
            // An undo closes nothing, but what goes along isn't in the old branch any more.
            owner.value("(def blocks (disk/blocks))");
            owner.value("(def other 1)");
            let id = owner.send(Action::Undo { nearest: false });
            let (all, result) = owner.wait(&id);
            let Ok(Answer::Moved(moved)) = result else { panic!("{result:?}") };
            assert!(matches!(all[..], [What::Undone { .. }]), "{all:?}");
            assert_eq!(moved.handles, 0);
            assert_eq!(owner.value("(match (read! blocks) (some all) (count all) (none) 0)"), "1");
            let id = owner.send(Action::Switch(moved.back.unwrap()));
            assert!(owner.wait(&id).1.is_ok());
            let note_of_switch = note(&owner.next().what);
            assert_eq!(note_of_switch, "components were started again; 1 stream is lost");
            owner.value("(def blocks 1)");
            // Nothing is lost that was open.
            let id = owner.eval("(disk/crash)");
            assert_eq!(owner.wait(&id).0.len(), 1);

            owner.value("(def blocks (disk/blocks))");
            let mut other = guest(&door);
            owner.value("(def t (spawn (disk/crash-later)))");
            for client in [&mut owner, &mut other] {
                let event = client.next();
                assert!(matches!(event.what, What::Diagnostic(_)), "{event:?}");
                let event = client.next();
                assert_eq!((event.request.as_deref(), note(&event.what)), (None, expected.into()));
            }
        });
        engine.run();
    });
}
