//! The language server, as an editor uses it.

use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::mpsc::{RecvTimeoutError, Sender};
use std::time::Duration;

const PROJECT: &str = "{:paths [\"src\"]}";

const SHAPES: &str = "\
(ns app.shapes)

(defvariant Shape
  (circle [^f64 radius])
  (square [^f64 side]))

(defrecord Point [^s64 x ^s64 y])

(defprotocol Area
  (area ^f64 [self] \"How much it covers.\"))

(defn twice
  \"Two times `n`.\"
  ^s64 [^s64 n]
  (+ n n))

(defn moved ^Point [^Point p ^s64 by]
  (->Point (+ (:x p) by) (:y p)))
";

const CORE: &str = "\
(ns app.core
  (:require [app.shapes :as shapes :refer [twice]]))

(defn four ^s64 [] (twice 2))

(defn eight ^s64 []
  (let [half (four)]
    (shapes/twice half)))

(defn more ^s64 [^s64 a]
  (let [b 1]
    (+ (identity a) b)))
";

const TEST: &str = "\
(ns app.core-test
  (:require [app.core :as core] [abel.test :refer [deftest is]]))

(deftest fours
  (is (= 4 (core/four)))
  (is (= 3 (core/more 2))))
";

/// How long a test can take. Computers can be busy.
const LIMIT: Duration = Duration::from_secs(30);

struct Editor {
    _running: Sender<()>,
    process: Child,
    input: Option<ChildStdin>,
    output: BufReader<ChildStdout>,
    directory: tempfile::TempDir,
    requests: i64,
    texts: BTreeMap<String, String>,
    /// The last problems of each file.
    problems: BTreeMap<String, Vec<Value>>,
    /// What the server asked for.
    asked: Vec<Value>,
    capabilities: Value,
}

impl Drop for Editor {
    fn drop(&mut self) {
        let _ = self.process.kill();
        let _ = self.process.wait();
    }
}

fn position(text: &str, at: usize) -> Value {
    let line = text[..at].matches('\n').count();
    let start = text[..at].rfind('\n').map_or(0, |at| at + 1);
    json!({ "line": line, "character": text[start..at].encode_utf16().count() })
}

/// Applies edits to a text, as an editor does.
fn edited(text: &str, edits: &Value) -> String {
    let offset = |position: &Value| {
        let line = position["line"].as_u64().unwrap() as usize;
        let start: usize = text.split_inclusive('\n').take(line).map(str::len).sum();
        let units: Vec<_> = text[start..].encode_utf16().collect();
        let character = position["character"].as_u64().unwrap() as usize;
        start + String::from_utf16(&units[..character]).unwrap().len()
    };
    let edits = edits.as_array().unwrap().iter();
    let mut edits: Vec<_> = edits
        .map(|edit| {
            let range = &edit["range"];
            (offset(&range["start"]), offset(&range["end"]), edit["newText"].as_str().unwrap())
        })
        .collect();
    edits.sort();
    let mut text = text.to_owned();
    for (start, end, new) in edits.into_iter().rev() {
        text.replace_range(start..end, new);
    }
    text
}

impl Editor {
    fn new(files: &[(&str, &str)]) -> Self {
        let directory = tempfile::tempdir().unwrap();
        for (path, text) in files {
            let path = directory.path().join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
        let mut process = Command::new(env!("CARGO_BIN_EXE_abel"))
            .arg("lsp")
            .env("XDG_CACHE_HOME", directory.path().join("cache"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        // A test that waits for what never comes fails.
        let id = process.id().to_string();
        let (running, stopped) = std::sync::mpsc::channel::<()>();
        std::thread::spawn(move || {
            if stopped.recv_timeout(LIMIT) == Err(RecvTimeoutError::Timeout) {
                eprintln!("the language server took too long");
                let _ = Command::new("kill").arg(id).status();
            }
        });
        let mut editor = Self {
            _running: running,
            input: process.stdin.take(),
            output: BufReader::new(process.stdout.take().unwrap()),
            process,
            directory,
            requests: 0,
            texts: BTreeMap::new(),
            problems: BTreeMap::new(),
            asked: Vec::new(),
            capabilities: Value::Null,
        };
        let watching = json!({ "didChangeWatchedFiles": { "dynamicRegistration": true } });
        let params = json!({ "capabilities": { "workspace": watching } });
        editor.capabilities = editor.ask("initialize", params)["capabilities"].take();
        editor.tell("initialized", json!({}));
        editor
    }

    fn project() -> Self {
        Self::new(&[
            ("abel.edn", PROJECT),
            ("src/app/shapes.abel", SHAPES),
            ("src/app/core.abel", CORE),
            ("test/app/core-test.abel", TEST),
        ])
    }

    fn send(&mut self, mut message: Value) {
        message["jsonrpc"] = "2.0".into();
        let text = message.to_string();
        let input = self.input.as_mut().unwrap();
        write!(input, "Content-Length: {}\r\n\r\n{text}", text.len()).unwrap();
        input.flush().unwrap();
    }

    fn tell(&mut self, method: &str, params: Value) {
        self.send(json!({ "method": method, "params": params }));
    }

    fn receive(&mut self) -> Value {
        let mut length = 0;
        loop {
            let mut line = String::new();
            assert!(self.output.read_line(&mut line).unwrap() > 0, "the server has stopped");
            match line.trim_end().split_once(": ") {
                Some(("Content-Length", value)) => length = value.parse().unwrap(),
                _ if line == "\r\n" => break,
                _ => panic!("{line:?} isn't a header"),
            }
        }
        let mut bytes = vec![0; length];
        self.output.read_exact(&mut bytes).unwrap();
        let mut message: Value = serde_json::from_slice(&bytes).unwrap();
        if message["method"] == "textDocument/publishDiagnostics" {
            let Value::Array(problems) = message["params"]["diagnostics"].take() else { panic!() };
            let uri = message["params"]["uri"].as_str().unwrap();
            self.problems.insert(self.name(uri), problems);
        } else if message["method"] == "window/logMessage" {
            panic!("{message}");
        } else if message["method"].is_string() && !message["id"].is_null() {
            self.asked.push(message.clone());
            self.send(json!({ "id": message["id"], "result": null }));
        }
        message
    }

    /// The whole answer to a request.
    fn response(&mut self, method: &str, params: Value) -> Value {
        self.requests += 1;
        let id = self.requests;
        self.send(json!({ "id": id, "method": method, "params": params }));
        loop {
            let message = self.receive();
            if message["id"] == id && message["method"].is_null() {
                return message;
            }
        }
    }

    fn ask(&mut self, method: &str, params: Value) -> Value {
        let mut answer = self.response(method, params);
        assert!(answer["error"].is_null(), "{method}: {answer}");
        answer["result"].take()
    }

    fn uri(&self, file: &str) -> String {
        format!("file://{}", self.directory.path().join(file).display())
    }

    /// The name of a file in the project.
    fn name(&self, uri: &str) -> String {
        let path = uri.strip_prefix("file://").unwrap();
        let root = self.directory.path().to_str().unwrap();
        path.strip_prefix(root).unwrap().trim_start_matches('/').to_owned()
    }

    fn open(&mut self, file: &str, text: &str) {
        self.texts.insert(file.to_owned(), text.to_owned());
        let document =
            json!({ "uri": self.uri(file), "languageId": "abel", "version": 1, "text": text });
        self.tell("textDocument/didOpen", json!({ "textDocument": document }));
    }

    /// Replaces the only place with a text, as typing does.
    fn change(&mut self, file: &str, old: &str, new: &str) {
        let text = &self.texts[file];
        assert_eq!(text.matches(old).count(), 1, "{old}");
        let at = text.find(old).unwrap();
        let range = json!({ "start": position(text, at), "end": position(text, at + old.len()) });
        let text = text.replacen(old, new, 1);
        self.texts.insert(file.to_owned(), text);
        let params = json!({
            "textDocument": { "uri": self.uri(file), "version": 2 },
            "contentChanges": [{ "range": range, "text": new }],
        });
        self.tell("textDocument/didChange", params);
    }

    /// What a request says about a place in a file, which is marked with `|` in a part of it.
    fn at(&mut self, method: &str, file: &str, part: &str, more: Value) -> Value {
        let params = self.place(file, part, more);
        self.ask(&format!("textDocument/{method}"), params)
    }

    fn place(&self, file: &str, part: &str, more: Value) -> Value {
        let text = &self.texts[file];
        let (before, after) = part.split_once('|').unwrap();
        let whole = format!("{before}{after}");
        assert_eq!(text.matches(&whole).count(), 1, "{part}");
        let at = text.find(&whole).unwrap() + before.len();
        let mut params = more;
        params["textDocument"] = json!({ "uri": self.uri(file) });
        params["position"] = position(text, at);
        params
    }

    fn hover(&mut self, file: &str, part: &str) -> String {
        let found = self.at("hover", file, part, json!({}));
        found["contents"]["value"].as_str().unwrap_or("").to_owned()
    }

    /// The files and lines of places, from one.
    fn lines(&self, places: &Value) -> Vec<String> {
        let places = places.as_array().unwrap().iter();
        let line = |place: &Value| {
            let line = place["range"]["start"]["line"].as_u64().unwrap() + 1;
            format!("{}:{line}", self.name(place["uri"].as_str().unwrap()))
        };
        places.map(line).collect()
    }

    /// The problems of a file that the server has after all that it was told.
    fn problems(&mut self, file: &str) -> Vec<String> {
        // Its answer needs everything checked.
        self.ask("workspace/symbol", json!({ "query": "" }));
        let problems = self.problems.get(file).cloned().unwrap_or_default();
        let show = |problem: &Value| {
            let line = problem["range"]["start"]["line"].as_u64().unwrap() + 1;
            format!("{line}: {}", problem["message"].as_str().unwrap().lines().next().unwrap())
        };
        problems.iter().map(show).collect()
    }

    /// Renames something, and returns the changed files.
    fn rename(&mut self, file: &str, part: &str, new: &str) -> BTreeMap<String, String> {
        let changes = self.at("rename", file, part, json!({ "newName": new }))["changes"].take();
        let changes = changes.as_object().unwrap().iter();
        let changed = changes.map(|(uri, edits)| {
            let name = self.name(uri);
            let path = self.directory.path().join(&name);
            let text = self.texts.get(&name).cloned();
            let text = text.unwrap_or_else(|| std::fs::read_to_string(path).unwrap());
            (name, edited(&text, edits))
        });
        changed.collect()
    }

    fn refuses_to_rename(&mut self, file: &str, part: &str, new: &str) -> String {
        let params = self.place(file, part, json!({ "newName": new }));
        let answer = self.response("textDocument/rename", params);
        answer["error"]["message"].as_str().unwrap_or_else(|| panic!("{answer}")).to_owned()
    }

    fn labels(&mut self, file: &str, part: &str) -> Vec<String> {
        let found = self.at("completion", file, part, json!({}));
        let all = found.as_array().unwrap().iter();
        all.map(|one| one["label"].as_str().unwrap().to_owned()).collect()
    }
}

const SHAPES_FILE: &str = "src/app/shapes.abel";
const CORE_FILE: &str = "src/app/core.abel";
const TEST_FILE: &str = "test/app/core-test.abel";

#[test]
fn starts_and_stops() {
    let mut editor = Editor::new(&[]);
    assert_eq!(editor.capabilities["positionEncoding"], "utf-16");
    let answer = editor.response("textDocument/nonsense", json!({}));
    assert_eq!(answer["error"]["code"], -32601);
    assert_eq!(editor.asked[0]["method"], "client/registerCapability");
    editor.ask("shutdown", Value::Null);
    assert_eq!(editor.response("textDocument/hover", json!({}))["error"]["code"], -32600);
    editor.tell("exit", Value::Null);
    assert!(editor.process.wait().unwrap().success());

    // An editor that crashed doesn't leave it behind.
    let mut editor = Editor::new(&[]);
    editor.input = None;
    assert_eq!(editor.process.wait().unwrap().code(), Some(1));
}

#[test]
fn problems_while_typing() {
    let mut editor = Editor::project();
    editor.open(CORE_FILE, CORE);
    assert_eq!(editor.problems(CORE_FILE), [""; 0]);

    // They come without a request.
    editor.change(CORE_FILE, "(twice 2)", "(twice \"2\")");
    while editor.problems.get(CORE_FILE).is_none_or(Vec::is_empty) {
        editor.receive();
    }
    let problem = editor.problems[CORE_FILE][0].clone();
    assert_eq!(problem["severity"], 1);
    assert_eq!(problem["range"]["start"], json!({ "line": 3, "character": 26 }));
    // What needs this file has no errors of its own.
    assert_eq!(editor.problems(TEST_FILE), [""; 0]);

    // The linter has its say once there are no errors.
    editor.change(CORE_FILE, "(twice \"2\")", "(let [x 1] (twice 2))");
    assert_eq!(editor.problems(CORE_FILE), ["4: nothing uses `x`"]);
    let problem = &editor.problems[CORE_FILE][0];
    assert_eq!((&problem["code"], &problem["severity"]), (&json!("unused-local"), &json!(2)));
    editor.change(CORE_FILE, "(let [x 1] (twice 2))", "(twice 2)");
    assert_eq!(editor.problems(CORE_FILE), [""; 0]);

    // A change in one file breaks another that isn't open.
    editor.change(CORE_FILE, "(defn more ^s64 [^s64 a]", "(defn more ^s64 [^s64 a ^s64 _n]");
    assert_eq!(editor.problems(TEST_FILE).len(), 1);
    // The text on disk counts again without the editor's.
    editor
        .tell("textDocument/didClose", json!({ "textDocument": { "uri": editor.uri(CORE_FILE) } }));
    assert_eq!(editor.problems(TEST_FILE), [""; 0]);

    // Something else changes a file.
    let path = editor.directory.path().join(SHAPES_FILE);
    std::fs::write(&path, SHAPES.replace("twice", "double")).unwrap();
    editor.tell("workspace/didChangeWatchedFiles", json!({ "changes": [] }));
    assert!(!editor.problems(CORE_FILE).is_empty());
}

#[test]
fn names() {
    let mut editor = Editor::project();
    editor.open(CORE_FILE, CORE);
    editor.open(SHAPES_FILE, SHAPES);
    let hover = editor.hover(CORE_FILE, "(tw|ice 2)");
    assert!(hover.contains("app.shapes/twice : (Fn [s64] s64)"), "{hover}");
    assert!(hover.contains("Two times `n`."), "{hover}");
    assert!(editor.hover(CORE_FILE, "twice ha|lf").contains("half : s64"));
    assert!(editor.hover(CORE_FILE, "(le|t [half").contains("let"));
    assert!(editor.hover(SHAPES_FILE, "(ci|rcle [").contains("circle"));

    let define = |editor: &mut Editor, file: &str, part: &str| {
        let places = editor.at("definition", file, part, json!({}));
        editor.lines(&places)
    };
    assert_eq!(define(&mut editor, CORE_FILE, "(tw|ice 2)"), ["src/app/shapes.abel:12"]);
    assert_eq!(define(&mut editor, CORE_FILE, "twice ha|lf"), ["src/app/core.abel:7"]);
    assert_eq!(define(&mut editor, CORE_FILE, "(sha|pes/twice"), ["src/app/shapes.abel:1"]);
    assert_eq!(define(&mut editor, SHAPES_FILE, "(->Po|int"), ["src/app/shapes.abel:7"]);
    // Abel's library can be opened too.
    let places = editor.at("definition", CORE_FILE, "(id|entity a)", json!({}));
    let path = places[0]["uri"].as_str().unwrap().strip_prefix("file://").unwrap();
    let text = std::fs::read_to_string(path).unwrap();
    let line = places[0]["range"]["start"]["line"].as_u64().unwrap() as usize;
    assert!(text.lines().nth(line).unwrap().contains("identity"), "{places}");

    let all = json!({ "context": { "includeDeclaration": true } });
    let places = editor.at("references", CORE_FILE, "(tw|ice 2)", all);
    let uses = ["src/app/core.abel:2", "src/app/core.abel:4", "src/app/core.abel:8"];
    let mut found = editor.lines(&places);
    found.sort();
    assert_eq!(found, [&uses[..], &["src/app/shapes.abel:12"]].concat());
    let uses = json!({ "context": { "includeDeclaration": false } });
    assert_eq!(editor.at("references", CORE_FILE, "(tw|ice 2)", uses).as_array().unwrap().len(), 3);
    let found = editor.at("documentHighlight", CORE_FILE, "[ha|lf", json!({}));
    assert_eq!(found.as_array().unwrap().len(), 2);

    let found = editor.ask("workspace/symbol", json!({ "query": "egt" }));
    let names: Vec<_> = found.as_array().unwrap().iter().map(|one| &one["name"]).collect();
    assert_eq!(names, ["eight"]);
}

#[test]
fn renaming() {
    let mut editor = Editor::project();
    editor.open(CORE_FILE, CORE);
    editor.open(SHAPES_FILE, SHAPES);
    // Files that aren't open are changed too.
    let changed = editor.rename(CORE_FILE, "four| ^s64", "vier");
    assert_eq!(changed[CORE_FILE], CORE.replace("four", "vier"));
    assert_eq!(changed[TEST_FILE], TEST.replace("core/four", "core/vier"));
    let changed = editor.rename(CORE_FILE, "shapes/tw|ice", "double");
    assert_eq!(changed[SHAPES_FILE], SHAPES.replace("twice", "double"));
    assert_eq!(changed[CORE_FILE], CORE.replace("twice", "double"));
    let changed = editor.rename(SHAPES_FILE, "^Po|int p", "Place");
    assert_eq!(changed[SHAPES_FILE], SHAPES.replace("Point", "Place"));
    let changed = editor.rename(CORE_FILE, "[ha|lf", "h");
    assert_eq!(changed[CORE_FILE], CORE.replace("half", "h"));
    let found = editor.at("prepareRename", CORE_FILE, "shapes/tw|ice", json!({}));
    assert_eq!(found["placeholder"], "twice");

    // Another name that is used already, or that would mean something else somewhere.
    for (part, new, reason) in [
        ("four| ^s64", "eight", "eight"),
        ("four| ^s64", "twice", "twice"),
        ("[b| 1]", "a", "something else"),
        ("[b| 1]", "identity", "can't be used"),
        ("four| ^s64", "a b", "isn't a name"),
        ("four| ^s64", "a/b", "isn't a name"),
        ("four| ^s64", "", "isn't a name"),
    ] {
        let message = editor.refuses_to_rename(CORE_FILE, part, new);
        assert!(message.contains(reason), "{part} {new}: {message}");
    }
    assert!(editor.refuses_to_rename(CORE_FILE, "(id|entity a)", "plus").contains("isn't defined"));
    editor.change(CORE_FILE, "(twice 2)", "(twice 2");
    assert!(editor.refuses_to_rename(CORE_FILE, "[ha|lf", "h").contains("errors"));
}

#[test]
fn files_with_errors() {
    let mut editor = Editor::project();
    editor.open(CORE_FILE, CORE);
    assert_eq!(editor.problems(CORE_FILE), [""; 0]);
    editor.change(CORE_FILE, "(+ (identity a) b)))", "(shapes/twice a) (twi");
    assert!(!editor.problems(CORE_FILE).is_empty());
    assert!(editor.hover(CORE_FILE, "(shapes/tw|ice a").contains("app.shapes/twice"));
    let places = editor.at("definition", CORE_FILE, "(fo|ur)", json!({}));
    assert_eq!(editor.lines(&places), ["src/app/core.abel:4"]);
    assert_eq!(editor.labels(CORE_FILE, "a) (twi|"), ["twice"]);
    let symbols = editor.ask(
        "textDocument/documentSymbol",
        json!({ "textDocument": { "uri": editor.uri(CORE_FILE) } }),
    );
    let names: Vec<_> = symbols.as_array().unwrap().iter().map(|one| &one["name"]).collect();
    assert_eq!(names, ["four", "eight", "more"]);
    // Formatting would need all of it.
    let formatting = json!({ "textDocument": { "uri": editor.uri(CORE_FILE) }, "options": {} });
    assert!(editor.ask("textDocument/formatting", formatting).is_null());
}

#[test]
fn files_that_had_errors_from_the_start() {
    let mut editor = Editor::project();
    // The first definition has no end, and another needs it.
    editor.open(CORE_FILE, &CORE.replace("[] (twice 2))", "[] (twice 2)"));
    assert!(!editor.problems(CORE_FILE).is_empty());
    assert!(editor.hover(CORE_FILE, "(tw|ice 2)").contains("app.shapes/twice"));
    assert!(editor.labels(CORE_FILE, "(+ (id|entity").contains(&"identity".into()));
    assert_eq!(editor.labels(CORE_FILE, "(defn mor|e"), ["more"]);
}

#[test]
fn completion_and_parameters() {
    let mut editor = Editor::project();
    editor.open(CORE_FILE, CORE);
    editor.problems(CORE_FILE);
    let labels = |editor: &mut Editor, new: &str, part: &str| {
        editor.change(CORE_FILE, "(shapes/twice half)", new);
        let found = editor.labels(CORE_FILE, part);
        editor.change(CORE_FILE, new, "(shapes/twice half)");
        found
    };
    assert_eq!(labels(&mut editor, "(+ 1 hal", "1 hal|")[0], "half");
    let found = labels(&mut editor, "(shapes/", "(shapes/|");
    assert!(found.iter().any(|name| name == "shapes/twice"), "{found:?}");
    assert!(found.iter().any(|name| name == "shapes/->Point"), "{found:?}");
    assert_eq!(labels(&mut editor, "(:x", "(:x|"), [":x"]);
    editor.change(CORE_FILE, "[twice]]", "[twice]] [app.");
    assert_eq!(editor.labels(CORE_FILE, "] [app.|"), ["app.core-test", "app.shapes"]);
    editor.change(CORE_FILE, "[twice]] [app.", "[twice]]");

    let mut help = |new: &str, part: &str| {
        editor.change(CORE_FILE, "(shapes/twice half)", new);
        let found = editor.at("signatureHelp", CORE_FILE, part, json!({}));
        editor.change(CORE_FILE, new, "(shapes/twice half)");
        let label = found["signatures"][0]["label"].as_str().unwrap_or("").to_owned();
        (label, found["activeParameter"].as_u64())
    };
    let found = help("(shapes/moved (shapes/->Point 1 2) ", "2) |");
    assert_eq!(found, ("(moved ^Point p ^s64 by)".into(), Some(1)));
    let found = help("(shapes/->Point 1 ", "Point 1 |");
    assert_eq!(found, ("(->Point ^s64 x ^s64 y)".into(), Some(1)));
    assert_eq!(help("(shapes/twice half)", "(shapes/tw|ice").1, None);

    // Parameters that are taken apart.
    let pair = "(defn add [(tuple ^s64 a b) c] (+ a b c))\n\n(defn four";
    editor.change(CORE_FILE, "(defn four", pair);
    assert_eq!(editor.problems(CORE_FILE), [""; 0]);
    assert!(editor.hover(CORE_FILE, "(+ |a b c)").contains("a : s64"));
    assert_eq!(
        editor.rename(CORE_FILE, "(+ |a b c)", "first")[CORE_FILE].matches("first").count(),
        2
    );
    editor.change(CORE_FILE, "(shapes/twice half)", "(add (tuple 1 2) ");
    let found = editor.at("signatureHelp", CORE_FILE, "(tuple 1 2) |", json!({}));
    let label = "(add ^(Tuple s64 s64) (tuple ^s64 a b) ^s64 c)";
    assert_eq!(found["signatures"][0]["label"], label);
}

#[test]
fn changes_to_the_code() {
    let mut editor = Editor::project();
    let text = "(ns app.core)\n\n(defn f ^s64 [^s64 a]\n    (do a))\n\n(defn g [] ; ü😀\n  (let [x 1 y 2] y))\n";
    editor.open(CORE_FILE, text);
    let uri = editor.uri(CORE_FILE);
    let formatting = json!({ "textDocument": { "uri": uri }, "options": {} });
    let edits = editor.ask("textDocument/formatting", formatting);
    assert_eq!(edited(text, &edits), text.replace("    (do", "  (do"));

    let all =
        json!({ "start": { "line": 0, "character": 0 }, "end": { "line": 9, "character": 0 } });
    let params = |only: Value| {
        let context = json!({ "diagnostics": [], "only": only });
        json!({ "textDocument": { "uri": uri }, "range": all, "context": context })
    };
    let fixes = editor.ask("textDocument/codeAction", params(json!(["source.fixAll"])));
    assert_eq!(fixes.as_array().unwrap().len(), 1, "{fixes}");
    let fixed = edited(text, &fixes[0]["edit"]["changes"][&uri]);
    assert!(!fixed.contains("(do"), "{fixed}");

    let fixes = editor.ask("textDocument/codeAction", params(Value::Null));
    let allow = fixes.as_array().unwrap().iter();
    let mut allow = allow.filter(|fix| fix["title"] == "Allow `unused-local` here");
    let allowed = edited(text, &allow.next().unwrap()["edit"]["changes"][&uri]);
    editor.open(CORE_FILE, &allowed);
    let problems = editor.problems(CORE_FILE);
    assert!(problems.iter().all(|problem| !problem.contains("`x`")), "{allowed}\n{problems:?}");
}

#[test]
fn files_without_a_project() {
    let mut editor = Editor::new(&[("other.abel", "(ns other)\n\n(defn one ^s64 [] 1)\n")]);
    editor.open(
        "a file.abel",
        "(ns main (:require [other]))\n\n(defn two ^s64 [] (+ (other/one) 1))\n",
    );
    assert_eq!(editor.problems("a file.abel"), [""; 0]);
    assert!(editor.hover("a file.abel", "other/o|ne").contains("other/one"));
    editor.change("a file.abel", "(+ (other/one) 1)", "(+ (other/one) \"\")");
    assert_eq!(editor.problems("a file.abel").len(), 1);
    assert!(editor.refuses_to_rename("a file.abel", "tw|o ^s64", "zwei").contains("errors"));
}
