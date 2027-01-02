//! Forks of a session, and going back to before a form.

use abel_compiler::NoLoader;
use abel_repl::{
    Action, Answer, BranchInfo, Client, Code, Door, Engine, Events, LIMIT, Moved, Outcome, Request,
    Role, Stream, What, queue,
};
use abel_session::Session;
use abel_wit::Packages;
use std::time::{Duration, Instant};

struct Person {
    client: Client,
    events: Events,
}

impl Person {
    fn join(door: &Door, role: Role) -> Self {
        let (ear, events) = queue(LIMIT);
        Self { client: door.join(role, ear), events }
    }

    /// Returns what was heard before the answer, too.
    fn ask(&mut self, action: Action) -> (Vec<What>, Result<Answer, String>) {
        self.client.send(Request::new("1", action));
        self.answer()
    }

    fn answer(&mut self) -> (Vec<What>, Result<Answer, String>) {
        let mut all = Vec::new();
        loop {
            match self.events.next().unwrap().what {
                What::Done(result) => return (all, result),
                what => all.push(what),
            }
        }
    }

    /// The value of the last form, or why there is none.
    fn eval(&mut self, text: &str) -> String {
        let code = Code::new("repl", text);
        let (all, _) = self.ask(Action::Eval { code, goes_on: false, has_commands: false });
        let mut shown = all.into_iter().filter_map(|what| match what {
            What::Evaluated { outcome: Outcome::Value { text, .. }, .. } => Some(text),
            What::Evaluated { outcome: Outcome::Defined { name, .. }, .. } => Some(name),
            What::Evaluated { .. } => Some(String::new()),
            What::Rejected(all) | What::Failed(all) => Some(all[0].message.clone()),
            _ => None,
        });
        shown.next_back().unwrap()
    }

    fn go(&mut self, action: Action) -> Moved {
        match self.ask(action).1 {
            Ok(Answer::Moved(moved)) => moved,
            other => panic!("{other:?}"),
        }
    }

    fn undo(&mut self) -> Moved {
        self.go(Action::Undo { nearest: false })
    }

    fn branches(&mut self) -> Vec<BranchInfo> {
        match self.ask(Action::Branches).1 {
            Ok(Answer::Branches(all)) => all,
            other => panic!("{other:?}"),
        }
    }

    fn built(&mut self) -> Vec<String> {
        match self.ask(Action::Build { path: None }).1 {
            Ok(Answer::Built(built)) => built.only_here,
            other => panic!("{other:?}"),
        }
    }
}

fn with(action: impl FnOnce(Person, &Door) + Send) {
    let mut engine = Engine::new(Session::new(Box::new(NoLoader), Packages::wasi()).unwrap());
    engine.shadow(None, false);
    let door = engine.door();
    std::thread::scope(|scope| {
        scope.spawn(move || action(Person::join(&door, Role::Owner), &door));
        engine.run();
    });
}

#[test]
fn undo_takes_back_memory_and_definitions() {
    with(|mut owner, _| {
        assert!(owner.ask(Action::Undo { nearest: false }).1.is_err());
        owner.eval("(def n (atom 1))");
        owner.eval("(defn f [] \"old\")");
        owner.eval("(reset! n 2)");
        owner.eval("(defn f [] \"new\")");
        // What doesn't compile did nothing, so it isn't undone. One that fails can have effects.
        assert!(owner.eval("(g)").contains("unknown"));
        let text = "(do (reset! n 3) (quot 1 0))";
        owner.eval(text);
        assert_eq!(owner.eval("(type 1)"), "");

        let moved = owner.undo();
        assert_eq!((&*moved.undone, moved.back), (&[text.to_owned()][..], Some(1)));
        assert_eq!(owner.eval("[@n]"), "[2]");
        owner.undo();
        assert_eq!(owner.built(), ["user/f", "user/n"]);
        let moved = owner.undo();
        assert_eq!(moved.undone, ["(defn f [] \"new\")"]);
        assert_eq!(owner.eval("(f)"), "\"old\"");
        owner.undo();
        owner.undo();
        assert_eq!(owner.eval("[@n]"), "[1]");
        owner.undo();
        owner.undo();
        assert_eq!(owner.built(), ["user/n"]);

        // Going back to the first one undoes all of that.
        let moved = owner.go(Action::Switch(1));
        assert_eq!(moved.branch, 1);
        assert_eq!(owner.eval("[@n]"), "[3]");
        assert_eq!(owner.eval("(f)"), "\"new\"");
        assert_eq!(owner.built(), ["user/f", "user/n"]);
    });
}

#[test]
fn nothing_is_overwritten_in_another_branch() {
    with(|mut owner, _| {
        owner.eval("(def n 1)");
        let first = owner.go(Action::Switch(1)).revision;
        owner.eval("(def n 2)");
        let second = owner.undo();
        assert_eq!(second.revision, first);
        owner.eval("(def n 3)");
        // This was the revision after `2`. Nothing else ever is.
        let code = Code::new("repl", "(def n 4)");
        let action = Action::Eval { code, goes_on: false, has_commands: false };
        owner.client.send(Request { expected: Some(first + 1), ..Request::new("1", action) });
        assert!(matches!(owner.answer().1, Ok(Answer::Stale(_))));
        assert_eq!(owner.eval("n"), "3");
    });
}

#[test]
fn clients_move_together_or_alone() {
    with(|mut owner, door| {
        owner.eval("(def n (atom 1))");
        let mut editor = Person::join(door, Role::Guest);
        let mut other = Person::join(door, Role::Guest);
        assert_eq!(editor.eval("@n"), "1");
        other.eval("1");

        // A fork is only for the one who asks.
        let fork = other.go(Action::Fork { at: None });
        other.eval("(reset! n 10)");
        editor.eval("(reset! n 2)");
        assert_eq!((&*owner.eval("@n"), &*other.eval("@n")), ("2", "10"));
        let clients = |all: &[BranchInfo]| all.iter().map(|one| one.clients).collect::<Vec<_>>();
        assert_eq!(clients(&owner.branches()), [2, 1]);
        assert!(owner.ask(Action::Close(fork.branch)).1.is_err(), "it is in use");

        // An undo moves all that see the same.
        owner.eval("(ns later)");
        assert!(editor.eval("(in-later)").contains("unknown"));
        owner.undo();
        owner.undo();
        let moved = owner.undo();
        assert_eq!(moved.undone, ["(reset! n 2)"]);
        assert_eq!(moved.namespace, "user");
        let (heard, _) = editor.ask(Action::Branches);
        let undone = heard.iter().filter(|what| matches!(what, What::Undone { .. }));
        assert_eq!(undone.count(), 3, "{heard:?}");
        assert_eq!((&*editor.eval("@n"), &*other.eval("@n")), ("1", "10"));

        // Both can go on in the fork.
        owner.go(Action::Switch(fork.branch));
        assert_eq!((&*owner.eval("@n"), &*editor.eval("(swap! n inc)")), ("10", "11"));
        assert_eq!(other.eval("@n"), "11");
        let others = owner.branches().into_iter().filter(|one| !one.is_current);
        for one in others.collect::<Vec<_>>() {
            assert_eq!(owner.ask(Action::Close(one.branch)).1, Ok(Answer::Nothing));
        }
        assert_eq!(owner.branches().len(), 1);
        assert_eq!(owner.eval("@n"), "11");
    });
}

/// The tasks of the owner's branch go on while others evaluate in theirs. Those of a branch that was
/// left pause.
#[test]
fn only_used_tasks_go_on() {
    let ticks = |person: &mut Person, time: u64| {
        let (end, mut count) = (Instant::now() + Duration::from_millis(time), 0);
        while let Some(left) = end.checked_duration_since(Instant::now()) {
            std::thread::sleep(left.min(Duration::from_millis(20)));
            let (heard, _) = person.ask(Action::Describe("x".into()));
            count +=
                heard.iter().filter(|one| matches!(one, What::Output(Stream::Output, _))).count();
        }
        count
    };
    with(|mut owner, door| {
        owner.eval("(ns user (:require [abel.time :as t]))");
        owner.eval(
            "(def ticking (spawn (loop [i 0] (if (= i -1) i
               (do (t/sleep (t/ms 5)) (println i) (recur (inc i)))))))",
        );
        assert!(ticks(&mut owner, 300) > 2);
        let mut agent = Person::join(door, Role::Guest);
        let fork = agent.go(Action::Fork { at: None });
        assert_eq!((fork.tasks, fork.branch), (1, 2));
        agent.eval("(+ 1 2)");
        assert!(ticks(&mut owner, 300) > 2);

        assert_eq!(owner.undo().undone.len(), 1);
        ticks(&mut owner, 50);
        assert_eq!(ticks(&mut owner, 200), 0);
        assert!(owner.branches()[0].has_tasks);
        owner.go(Action::Switch(1));
        assert!(ticks(&mut owner, 300) > 2);
    });
}

/// If memory is large, not every form has an image.
#[test]
fn undo_says_if_it_must_go_further() {
    with(|mut owner, _| {
        owner.eval("(def n (atom 0))");
        owner.eval("(def big (vec (range 3000000)))");
        for _ in 0..200 {
            owner.eval("(swap! n inc) (swap! n inc) (swap! n inc)");
            let Err(problem) = owner.ask(Action::Undo { nearest: false }).1 else { continue };
            assert!(problem.contains("there is no image from just before"), "{problem}");
            let moved = owner.go(Action::Undo { nearest: true });
            assert!(moved.undone.len() > 1);
            owner.go(Action::Switch(moved.back.unwrap()));
            return;
        }
        panic!("each form had an image");
    });
}

#[test]
fn forks_can_start_earlier() {
    with(|mut owner, _| {
        owner.client.subscribe("0", None);
        owner.answer().1.unwrap();
        owner.eval("(def n 1)");
        owner.client.send(Request::new(
            "1",
            Action::Eval {
                code: Code::new("repl", "(def n 2)"),
                goes_on: false,
                has_commands: false,
            },
        ));
        let mut position = None;
        loop {
            let event = owner.events.next().unwrap();
            match event.what {
                What::Submitted(_) => position = event.position,
                What::Done(_) => break,
                _ => assert_eq!(event.branch, 1),
            }
        }
        owner.eval("(def n 3)");
        owner.go(Action::Fork { at: position });
        assert_eq!(owner.eval("n"), "1");
        assert!(owner.ask(Action::Fork { at: Some(0) }).1.is_err());
    });
}

/// Another store runs after an undo, and after going back.
#[test]
fn interrupts_reach_every_branch() {
    with(|mut owner, _| {
        owner.eval("(def n (atom 0))");
        owner.eval("(reset! n 1)");
        for action in
            [Action::Undo { nearest: false }, Action::Switch(1), Action::Fork { at: None }]
        {
            owner.go(action);
            let text = "(loop [i 0] (if (= i -1) i (recur (bit-and (inc i) 1023))))";
            let code = Code::new("repl", text);
            let action = Action::Eval { code, goes_on: false, has_commands: false };
            owner.client.send(Request::new("1", action));
            std::thread::sleep(Duration::from_millis(200));
            owner.client.interrupt();
            let (heard, _) = owner.answer();
            let is_interrupt =
                |what: &What| matches!(what, What::Failed(all) if all[0].message == "interrupted");
            assert!(heard.iter().any(is_interrupt), "{heard:?}");
            assert_eq!(owner.eval("(+ 1 2)"), "3");
        }
    });
}

/// A client can name the branch of a request, and goes there alone. Nobody who is there hears of it.
#[test]
fn requests_name_their_branch() {
    with(|mut owner, door| {
        owner.eval("(def n (atom 1))");
        let mut agent = Person::join(door, Role::Guest);
        let fork = agent.go(Action::Fork { at: None }).branch;
        agent.eval("(ns later)");
        agent.eval("(def here 2)");
        agent.client.send(Request { branch: Some(1), ..Request::new("1", Action::Branches) });
        let (_, answer) = agent.answer();
        let Ok(Answer::Branches(all)) = answer else { panic!("{answer:?}") };
        assert!(all[0].is_current && all[0].is_home && !all[1].is_home);
        assert_eq!((all[0].clients, all[1].clients), (2, 0));
        // Its namespace isn't there.
        assert_eq!(agent.eval("(swap! n inc)"), "2");
        agent.client.send(Request { branch: Some(9), ..Request::new("1", Action::Branches) });
        assert_eq!(agent.answer().1, Err("there is no branch 9".into()));
        agent.go(Action::Fork { at: None });
        agent.go(Action::Switch(1));
        let (heard, _) = owner.ask(Action::Branches);
        assert!(!heard.iter().any(|one| matches!(one, What::Switched { .. })), "{heard:?}");
        assert!(owner.ask(Action::Close(fork)).1.is_ok());
    });
}
