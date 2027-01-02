//! What a session says about the component that its definitions would make.

use abel_compiler::{Compiler, NoLoader};
use abel_repl::{
    Action, Answer, Built, Client, Code, Engine, Events, LIMIT, Outcome, Request, Role, What, queue,
};
use abel_session::{MacroHost, Project, Session};
use abel_syntax::{Kind, Sources, read_all};
use abel_wit::Packages;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};

struct Terminal {
    client: Client,
    events: Events,
    notes: Vec<String>,
}

impl Terminal {
    fn ask(&mut self, action: Action) -> (Vec<What>, Result<Answer, String>) {
        self.client.send(Request::new("1", action));
        let mut all = Vec::new();
        loop {
            match self.events.next().unwrap().what {
                What::Done(result) => return (all, result),
                What::Unbuildable(one) => self.notes.push(one.render(false)),
                what => all.push(what),
            }
        }
    }

    /// Returns whether it worked.
    fn eval(&mut self, text: &str) -> bool {
        let action =
            Action::Eval { code: Code::new("repl", text), goes_on: false, has_commands: false };
        matches!(self.ask(action).1, Ok(Answer::Evaluated { ok: true, .. }))
    }

    /// Returns whether the last form defined something.
    fn defines(&mut self, text: &str) -> bool {
        let code = Code::new("repl", text);
        let (all, _) = self.ask(Action::Eval { code, goes_on: false, has_commands: false });
        let is_definition =
            |what: &What| matches!(what, What::Evaluated { outcome: Outcome::Defined { .. }, .. });
        all.last().is_some_and(is_definition)
    }

    fn build(&mut self, path: Option<&Path>) -> Built {
        match self.ask(Action::Build { path: path.map(Into::into) }).1 {
            Ok(Answer::Built(built)) => *built,
            other => panic!("{other:?}"),
        }
    }

    /// The next note.
    fn note(&mut self) -> String {
        while self.notes.is_empty() {
            if let What::Unbuildable(one) = self.events.next().unwrap().what {
                self.notes.push(one.render(false));
            }
        }
        self.notes.remove(0)
    }
}

fn with(project: Option<Project>, notes: bool, action: impl FnOnce(Terminal) + Send) {
    let session = match &project {
        Some(project) => {
            let mut session = project.session().unwrap();
            for namespace in project.namespaces().unwrap() {
                session.require(&namespace).map_err(|_| "it has an error").unwrap();
            }
            session
        }
        None => Session::new(Box::new(NoLoader), Packages::wasi()).unwrap(),
    };
    let mut engine = Engine::new(session);
    engine.shadow(project, notes);
    let door = engine.door();
    std::thread::scope(|scope| {
        scope.spawn(move || {
            let (ear, events) = queue(LIMIT);
            let client = door.join(Role::Owner, ear);
            action(Terminal { client, events, notes: Vec::new() });
        });
        engine.run();
    });
}

fn project(files: &[(&str, &str)]) -> (tempfile::TempDir, Project) {
    let directory = tempfile::tempdir().unwrap();
    for (path, text) in files {
        let path = directory.path().join(path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    let project = Project::open(directory.path(), false).unwrap();
    (directory, project)
}

const SHOP: &str = "(ns shop)\n\n(defn ^:export price ^s64 [^s64 n] (* 3 n))\n\n(def rate 2)\n";

#[test]
fn problems_are_told_once() {
    with(None, true, |mut terminal| {
        assert!(terminal.eval("(ns user (:require [abel.time :as t]))"));
        assert!(terminal.eval("(defn ^:export f ^s64 [] 1)"));
        assert!(terminal.eval("1\n  (def started (t/now))"));
        let note = terminal.note();
        assert!(note.contains("the value of `started` can't use an import"), "{note}");
        assert!(note.contains("--> repl:2:8\n2 |   (def started (t/now))"), "{note}");

        // It is still there, and nothing else is new.
        assert!(terminal.eval("(defn g [x] x)"));
        assert!(terminal.eval("(def last *1)"));
        let note = terminal.note();
        assert!(note.contains("Abel has no `*1`") || note.contains("unknown name `*1`"), "{note}");

        assert!(terminal.eval("(def last 1) (def started 1)"));
        assert_eq!(terminal.build(None).problems, []);
        assert_eq!(terminal.notes, [""; 0]);

        // The session itself said that this is broken, and someone can choose to hear nothing.
        assert!(terminal.eval("(defn h ^s64 [] last) (def last \"a\")"));
        assert_eq!(terminal.build(None).problems.len(), 1);
        assert_eq!(terminal.ask(Action::Notes(false)).1, Ok(Answer::Nothing));
        assert!(terminal.eval("(def last 1) (def started (t/now))"));
        assert_eq!(terminal.build(None).problems.len(), 1);
        assert_eq!(terminal.notes, [""; 0]);
    });
}

#[test]
fn builds_say_what_differs() {
    let test = "(ns shop-test (:require [shop :as s]))\n(defn helper [] (s/price 1))";
    let (directory, project) =
        project(&[("abel.edn", "{}"), ("src/shop.abel", SHOP), ("test/shop-test.abel", test)]);
    let file = directory.path().join("out.wasm");
    with(Some(project.clone()), false, |mut terminal| {
        let first = terminal.build(None);
        let size = first.size.unwrap();
        assert!(first.problems.is_empty() && size.before.is_none());
        assert_eq!((&*first.only_here, &*first.changed), (&[][..], &[][..]));

        assert!(terminal.eval("(ns shop) (defn ^:export price ^s64 [^s64 n] (* rate n))"));
        assert!(terminal.eval("(defn ^:export twice ^s64 [^s64 n] (price (price n)))"));
        let built = terminal.build(Some(&file));
        assert_eq!(built.only_here, ["shop/twice"]);
        assert_eq!(built.changed, ["shop/price"]);
        assert_eq!(built.size.unwrap().before, Some(size.component));
        assert!(built.revision > first.revision);

        // Someone who edits files sees what the session doesn't have yet.
        let path = directory.path().join("src/shop.abel");
        std::fs::write(&path, format!("{SHOP}(def more 1)")).unwrap();
        assert_eq!(terminal.build(None).only_in_files, ["shop/more"]);

        // With the definitions in the file, both make the same.
        let text = SHOP.replace("(* 3 n)", "(* rate n)")
            + "\n(defn ^:export twice ^s64 [^s64 n] (price (price n)))";
        std::fs::write(&path, text).unwrap();
        let built = terminal.build(None);
        assert!(built.only_here.is_empty() && built.changed.is_empty(), "{built:?}");
        let mut compiler = project.compiler().unwrap();
        compiler.require("shop").map_err(|_| "it has an error").unwrap();
        let expected = project.packages.build(&compiler).map_err(|_| "it has an error").unwrap();
        assert!(std::fs::read(&file).unwrap() == expected.bytes);
    });
}

/// Many changes at once lead to one answer for the last.
#[test]
fn builds_skip_to_the_last_change() {
    with(None, true, |mut terminal| {
        for i in 0..200 {
            assert!(terminal.eval(&format!("(defn ^:export f ^s64 [] {i})")));
        }
        let built = terminal.build(None);
        assert_eq!(built.revision, 200);
        assert_eq!(built.only_here, ["user/f"]);
    });
}

/// What the corpus defines, form by form, makes the same component as in a file. If it makes none,
/// the reasons are the same.
#[test]
fn sessions_build_what_files_do() {
    let corpus = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/corpus");
    let mut files: Vec<_> = corpus.read_dir().unwrap().map(|entry| entry.unwrap().path()).collect();
    files.sort();
    let (next, same) = (AtomicUsize::new(0), AtomicUsize::new(0));
    std::thread::scope(|scope| {
        for _ in 0..4 {
            let worker = std::thread::Builder::new().stack_size(256 << 20);
            let work = || {
                while let Some(path) = files.get(next.fetch_add(1, Ordering::SeqCst)) {
                    same.fetch_add(compare(path) as usize, Ordering::SeqCst);
                }
            };
            worker.spawn_scoped(scope, work).unwrap();
        }
    });
    let same = same.into_inner();
    assert!(same > files.len() / 2, "only {same} of {} make components", files.len());
}

/// Returns whether there is a component.
fn compare(path: &Path) -> bool {
    let text = std::fs::read_to_string(path).unwrap();
    let forms = read_all(Sources::default().add("", &*text), &text).unwrap();
    let output = tempfile::NamedTempFile::new().unwrap();
    let mut result = false;
    with(None, false, |mut terminal| {
        let mut definitions: Vec<(String, String)> = Vec::new();
        for (index, form) in forms.iter().enumerate() {
            let source = &text[form.span.start as usize..form.span.end as usize];
            let items = form.list().unwrap_or_default();
            let head = items.first().and_then(|first| first.name()).unwrap_or_default();
            let (name, source) = match head {
                "ns" => continue,
                "extend" => (format!("{} {}", items[1], items[2]), source.to_owned()),
                _ if head.starts_with("def") => {
                    (items[1].name().unwrap_or_default().to_owned(), source.to_owned())
                }
                _ if matches!(form.kind, Kind::Keyword(_)) => continue,
                _ => {
                    let name = format!("case-{index}");
                    let source = format!("(defn ^:export {name} ^string [] (pr-str {source}))");
                    (name, source)
                }
            };
            if !terminal.defines(&source) {
                continue;
            }
            match definitions.iter_mut().find(|(known, _)| *known == name) {
                Some((_, old)) => *old = source,
                None => definitions.push((name, source)),
            }
        }
        let built = terminal.build(Some(output.path()));

        let sources: Vec<_> = definitions.iter().map(|(_, source)| &**source).collect();
        let text = format!("(ns user)\n\n{}", sources.join("\n\n"));
        let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(Packages::wasi()));
        compiler.macros = Box::new(MacroHost::new().unwrap());
        let expected =
            compiler.load_file("user.abel", &text).and_then(|_| Packages::wasi().build(&compiler));
        let messages: Vec<_> = built.problems.iter().map(|one| &*one.message).collect();
        match expected {
            // Without exports there is nothing to build.
            Ok(_) if !text.contains("^:export") => assert!(built.size.is_none()),
            Ok(expected) => {
                assert_eq!(messages, [""; 0], "{}", path.display());
                let same = std::fs::read(output.path()).unwrap() == expected.bytes;
                assert!(same, "{} makes something else", path.display());
                result = true;
            }
            Err(all) => {
                let all: Vec<_> = all.iter().map(|one| &*one.message).collect();
                assert_eq!(messages, all, "{}", path.display());
            }
        }
    });
    result
}
