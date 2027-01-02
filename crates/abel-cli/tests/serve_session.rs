//! `abel repl --serve`, with an editor that changes the code meanwhile.

use serde_json::{Value, json};
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpStream;
use std::process::{Child, ChildStdout, Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::Duration;

const APP: &str = r#"(ns app (:require [abel.http :as http] [abel.time :as time] ["wasi:http/types@0.3.0" :as wasi]))

(def visits (atom 0))

(defn greeting [] "Hello")

(defn ^:http-handler app
  ^(~> (Result http/Response wasi/error-code)) [^http/Request request]
  (match (:uri request)
    "/trap" (ok (http/response (str (quot 1 @(atom 0)))))
    "/fail" (err (wasi/connection-timeout))
    "/echo" (ok (http/response (or-else (http/body-string request) "?")))
    "/count" (let [(tuple out in) (stream)]
               (spawn (do (write! out (bytes "1,"))
                          (time/sleep (time/ms 20))
                          (write! out (bytes "2"))
                          (close! out)))
               (ok (http/response in)))
    _ (ok (http/response (str (greeting) " " (swap! visits inc))))))
"#;

struct Session {
    process: Child,
    output: BufReader<ChildStdout>,
    port: u16,
    editor: BufReader<TcpStream>,
    directory: tempfile::TempDir,
}

impl Drop for Session {
    fn drop(&mut self) {
        let _ = self.process.kill();
        let _ = self.process.wait();
        if !std::thread::panicking() {
            self.replay();
        }
    }
}

impl Session {
    fn new(app: &str) -> Self {
        let directory = tempfile::tempdir().unwrap();
        std::fs::create_dir(directory.path().join("src")).unwrap();
        std::fs::write(directory.path().join("abel.edn"), "{:paths [\"src\"]}").unwrap();
        std::fs::write(directory.path().join("src/app.abel"), app).unwrap();
        let mut process = Command::new(env!("CARGO_BIN_EXE_abel"))
            .args(["repl", "--serve", "0", "--listen", "--log=effects"])
            .current_dir(directory.path())
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut output = BufReader::new(process.stdout.take().unwrap());
        let line = until(&mut output, "Listening on http://localhost:");
        let port = line.trim().rsplit_once(':').unwrap().1.parse().unwrap();
        until(&mut output, "Editors can connect");
        let file = std::fs::read_to_string(directory.path().join(".abel-repl")).unwrap();
        let file: Value = serde_json::from_str(&file).unwrap();
        let stream = TcpStream::connect(file["address"].as_str().unwrap()).unwrap();
        stream.set_read_timeout(Some(Duration::from_secs(60))).unwrap();
        let editor = BufReader::new(stream);
        let mut session = Self { process, output, port, editor, directory };
        session.ask(json!({ "op": "hello", "token": file["token"] }));
        session
    }

    /// Does all of it again without the server. The process was killed, so the log can end anywhere.
    fn replay(&self) {
        let mut command = Command::new(env!("CARGO_BIN_EXE_abel"));
        let replay = command.arg("replay").current_dir(self.directory.path());
        let found = replay.stdin(Stdio::null()).output().unwrap();
        let text = [found.stdout, found.stderr].map(|text| String::from_utf8(text).unwrap());
        assert!(found.status.success(), "{}", text.concat());
        assert!(text[0].contains("with the same results."), "{}", text.concat());
    }

    fn ask(&mut self, request: Value) -> Vec<Value> {
        let mut request = request;
        request["id"] = 1.into();
        self.editor.get_mut().write_all(format!("{request}\n").as_bytes()).unwrap();
        let mut all = Vec::new();
        loop {
            let mut line = String::new();
            assert!(self.editor.read_line(&mut line).unwrap() > 0);
            let message: Value = serde_json::from_str(&line).unwrap();
            let is_done = message["done"] == true;
            all.push(message);
            if is_done {
                return all;
            }
        }
    }

    fn eval(&mut self, text: &str) -> Vec<Value> {
        self.ask(json!({ "op": "eval", "namespace": "app", "text": text }))
    }

    fn send(&self, path: &str, body: &str) -> (u16, String) {
        request(self.port, path, body)
    }

    fn get(&self, path: &str) -> (u16, String) {
        self.send(path, "")
    }
}

/// The status and the body of a response, as they are sent.
fn request(port: u16, path: &str, body: &str) -> (u16, String) {
    let mut stream = TcpStream::connect(("127.0.0.1", port)).unwrap();
    stream.set_read_timeout(Some(Duration::from_secs(60))).unwrap();
    let size = body.len();
    write!(
            stream,
            "POST {path} HTTP/1.1\r\nHost: a\r\nConnection: close\r\nContent-Length: {size}\r\n\r\n{body}"
        )
        .unwrap();
    let mut text = String::new();
    stream.read_to_string(&mut text).unwrap();
    let (head, body) = text.split_once("\r\n\r\n").unwrap();
    (head.split(' ').nth(1).unwrap().parse().unwrap(), body.to_owned())
}

/// The first line with a text.
fn until(output: &mut impl BufRead, text: &str) -> String {
    loop {
        let mut line = String::new();
        assert!(output.read_line(&mut line).unwrap() > 0, "it ended before `{text}`");
        if line.contains(text) {
            return line;
        }
    }
}

#[test]
fn a_session_answers_requests_while_it_changes() {
    let mut session = Session::new(APP);
    let good = |text: &str| (200, text.to_owned());
    assert_eq!(session.get("/"), good("Hello 1"));
    assert_eq!(session.send("/echo", "æ"), good("æ"));
    let (_, count) = session.get("/count");
    assert!(count.contains("1,") && count.contains('2'), "{count}");

    // A new definition counts from the next request on, and atoms keep their values.
    session.eval("(defn greeting [] \"Hej\")");
    assert_eq!(session.get("/"), good("Hej 2"));
    let found = session.eval("@visits");
    assert_eq!(found[0]["value"], "2");

    // What goes wrong is shown at the prompt, and ends only that request.
    assert_eq!(session.get("/trap").0, 500);
    until(&mut session.output, "division by zero");
    assert_eq!(session.get("/fail").0, 500);
    until(&mut session.output, "the handler returned the error");
    session.eval("(defn greeting [n] n)");
    assert_eq!(session.get("/").0, 500);
    until(&mut session.output, "`app` can't run because it no longer type-checks");
    session.eval("(defn greeting [] \"Back\")");
    assert_eq!(session.get("/"), good("Back 3"));

    // The server isn't one of the tasks that somebody wants to end.
    session.ask(json!({ "op": "cancel" }));
    assert_eq!(session.get("/"), good("Back 4"));

    // The last function with the mark is the handler, also one that only the session has.
    session.eval("(defn ^:http-handler other [^http/Request _request] (http/response \"other\"))");
    assert_eq!(session.get("/"), good("other"));
}

#[test]
fn requests_wait_for_a_handler() {
    let mut session = Session::new("(ns app (:require [abel.http :as http]))");
    until(&mut session.output, "requests wait until there is a function");
    std::thread::scope(|scope| {
        let port = session.port;
        let answer = scope.spawn(move || {
            let mut stream = TcpStream::connect(("127.0.0.1", port)).unwrap();
            write!(stream, "GET / HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n").unwrap();
            let mut text = String::new();
            stream.read_to_string(&mut text).unwrap();
            text
        });
        session.eval("(defn ^:http-handler app [^http/Request _request] (http/response \"late\"))");
        assert!(answer.join().unwrap().ends_with("\r\n\r\nlate"));
    });
}

/// What was needed to answer a request isn't kept, even while others keep coming.
#[test]
fn many_requests_leave_nothing() {
    let mut session = Session::new(APP);
    let port = session.port;
    let (answered, is_over) = (AtomicUsize::new(0), AtomicBool::new(false));
    let memory = std::thread::scope(|scope| {
        for _ in 0..20 {
            scope.spawn(|| {
                while !is_over.load(Ordering::SeqCst) {
                    assert_eq!(request(port, "/", "").0, 200);
                    answered.fetch_add(1, Ordering::SeqCst);
                }
            });
        }
        while answered.load(Ordering::SeqCst) < 2000 {
            std::thread::sleep(Duration::from_millis(10));
        }
        let memory = session.ask(json!({ "op": "memory" }));
        is_over.store(true, Ordering::SeqCst);
        memory
    });
    let handles = memory[0]["handles"].as_array().unwrap();
    let count: u64 = handles.iter().map(|all| all["count"].as_u64().unwrap()).sum();
    assert!(count < 200, "{count} streams and futures are open");
}

/// Requests go to the handler of the branch that is used, also after going back and forth.
#[test]
fn undone_handlers_answer_no_more() {
    let app = "(ns app (:require [abel.http :as http]))
        (def count (atom 0))
        (defn ^:http-handler handle [request] (http/response (str \"old \" (swap! count inc))))";
    let mut session = Session::new(app);
    assert_eq!(session.get("/"), (200, "old 1".into()));
    session.eval(
        "(defn ^:http-handler handle [request] (http/response (str \"new \" (swap! count inc))))",
    );
    assert_eq!(session.get("/"), (200, "new 2".into()));
    let undone = session.ask(json!({"op": "undo"})).pop().unwrap();
    assert_eq!((&undone["branch"], &undone["back"]), (&json!(2), &json!(1)), "{undone}");
    // The request before the form that was undone is in memory, and the one after it isn't.
    assert_eq!(session.get("/"), (200, "old 2".into()));
    session.ask(json!({"op": "switch", "branch": 1}));
    assert_eq!(session.get("/"), (200, "new 3".into()));
    session.ask(json!({"op": "switch", "branch": 2}));
    assert_eq!(session.get("/"), (200, "old 3".into()));
    session.eval("(defn ^:http-handler handle [request] (http/response \"newest\"))");
    assert_eq!(session.get("/"), (200, "newest".into()));
}

/// A request that is being answered waits while its branch is paused.
#[test]
fn requests_wait_for_their_branch() {
    let app = "(ns app (:require [abel.http :as http] [abel.time :as t]))
        (def started (atom 0))
        (defn ^:http-handler handle [^http/Request _request]
          (swap! started inc) (t/sleep (t/ms 1500)) (http/response \"late\"))";
    let mut session = Session::new(app);
    session.eval("(+ 1 2)");
    std::thread::scope(|scope| {
        let port = session.port;
        let answer = scope.spawn(move || request(port, "/", ""));
        while session.eval("@started")[0]["value"] != "1" {
            std::thread::sleep(Duration::from_millis(20));
        }
        let moved = session.ask(json!({"op": "undo"})).pop().unwrap();
        // The library can have one of its own for the request.
        assert!(moved["lost"]["tasks"].as_u64() >= Some(1), "{moved}");
        // This is longer than the handler sleeps.
        std::thread::sleep(Duration::from_millis(2000));
        assert!(!answer.is_finished());
        session.ask(json!({"op": "switch", "branch": moved["back"]}));
        assert_eq!(answer.join().unwrap(), (200, "late".into()));
    });
}
