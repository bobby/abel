//! What editors get from `abel repl --listen`.

use serde_json::{Value, json};
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpStream;
use std::path::Path;
use std::time::Duration;

mod session;
use session::Session;

trait Connect {
    fn details(&self) -> (String, String);
    fn connect(&self) -> Client;
}

impl Connect for Session {
    fn details(&self) -> (String, String) {
        let text = std::fs::read_to_string(self.directory.path().join(".abel-repl")).unwrap();
        let details: Value = serde_json::from_str(&text).unwrap();
        let part = |name: &str| details[name].as_str().unwrap().to_owned();
        (part("address"), part("token"))
    }

    fn connect(&self) -> Client {
        let (address, token) = self.details();
        let mut client = Client::new(&address);
        let welcome = client.ask(json!({"op": "hello", "token": token}));
        assert_eq!(welcome.last().unwrap()["protocol"], 1);
        client
    }
}

struct Client {
    lines: BufReader<TcpStream>,
    count: u64,
}

impl Client {
    fn new(address: &str) -> Self {
        let stream = TcpStream::connect(address).unwrap();
        stream.set_read_timeout(Some(Duration::from_secs(60))).unwrap();
        Self { lines: BufReader::new(stream), count: 0 }
    }

    fn send(&mut self, mut request: Value) -> u64 {
        self.count += 1;
        request["id"] = self.count.into();
        writeln!(self.lines.get_mut(), "{request}").unwrap();
        self.count
    }

    /// The messages for a request, without its number.
    fn receive(&mut self, id: u64) -> Vec<Value> {
        let mut all = Vec::new();
        loop {
            let mut line = String::new();
            assert_ne!(self.lines.read_line(&mut line).unwrap(), 0, "the connection was closed");
            let mut message: Value = serde_json::from_str(&line).unwrap();
            assert_eq!(message.as_object_mut().unwrap().remove("id"), Some(id.into()));
            let is_last = message.get("done").is_some();
            all.push(message);
            if is_last {
                return all;
            }
        }
    }

    fn ask(&mut self, request: Value) -> Vec<Value> {
        let id = self.send(request);
        self.receive(id)
    }

    fn eval(&mut self, text: &str) -> Vec<Value> {
        let mut all = self.ask(json!({"op": "eval", "text": text}));
        let last = all.pop().unwrap();
        assert_eq!(last["ok"], true, "{all:?}");
        all
    }
}

const SHOP: &[(&str, &str)] = &[
    ("abel.edn", "{}"),
    (
        "src/shop.abel",
        "(ns shop (:require [abel.time :as t]))\n\n(defn double \"Twice as many.\" [n] (* 2 n))\n\n(defn slow ^(~> s64) [n] (t/sleep (t/ms 1)) n)",
    ),
];

#[test]
fn code_is_evaluated() {
    let session = Session::new(SHOP, &[]);
    let mut client = session.connect();
    assert_eq!(client.eval("(+ 1 2)"), [json!({"value": "3", "type": "s64"})]);
    let defined = {
        client.eval("(ns user (:require [abel.time :as t]))");
        client.eval("(defn f [^s64 n] (println \"é\" n) (t/sleep (t/ms 1)) (inc n)) (f 4)")
    };
    assert_eq!(
        defined,
        [
            json!({"defined": "f", "type": "(Fn [s64] (~> s64))", "suspends": "may"}),
            json!({"out": "é 4\n"}),
            json!({"value": "5", "type": "s64"}),
        ]
    );

    // Each client has its own namespace, and can name another for one request.
    let request = json!({"op": "eval", "text": "(double 4)", "namespace": "shop"});
    assert_eq!(client.ask(request)[0]["value"], "8");
    assert_eq!(client.eval("(ns shop)"), [json!({"namespace": "shop"})]);
    assert_eq!(client.eval("(double 5)")[0]["value"], "10");
    let mut other = session.connect();
    assert_eq!(other.eval("(f 1)")[1]["value"], "2");

    // Errors have places in the file that the code is from.
    let text = "(double \"a\")";
    let at = json!({"op": "eval", "text": text, "file": "src/shop.abel", "line": 9, "column": 3});
    let answer = client.ask(at);
    assert_eq!(answer.last().unwrap()["ok"], false);
    let found = &answer[0]["diagnostic"];
    assert_eq!((&found["severity"], &found["places"][0]["line"]), (&json!("error"), &json!(9)));
    assert_eq!(found["places"][0]["column"], 11);
    assert!(found["rendered"].as_str().unwrap().contains("src/shop.abel:9:11"));
    let trap = client.ask(json!({"op": "eval", "text": "1 (assert (= 1 2)) 3"}));
    assert_eq!(trap[0]["value"], "1");
    assert_eq!(trap[1]["diagnostic"]["message"], "the assertion failed");
    assert_eq!(trap.len(), 3);
}

#[test]
fn names_are_described_and_completed() {
    let session = Session::new(SHOP, &[]);
    let mut client = session.connect();
    client.eval("(ns user (:require [shop :as s]))");
    let mut describe = |name: &str| {
        let mut all = client.ask(json!({"op": "describe", "name": name}));
        all[0]["found"].take()
    };
    let double = describe("s/double");
    assert_eq!(double["type"], "(Fn [a] a), where a is a number");
    assert_eq!(double["suspends"], "never");
    assert_eq!(double["docs"], "Twice as many.");
    let place = &double["place"];
    assert!(place["file"].as_str().unwrap().ends_with("src/shop.abel"), "{place}");
    assert_eq!((&place["line"], &place["column"]), (&json!(3), &json!(7)));
    assert_eq!(describe("s/slow")["suspends"], "may");
    assert_eq!(describe("map")["suspends"], "depends");
    assert_eq!(describe("map")["place"]["file"], "abel/core.abel");
    assert_eq!(describe("let")["kind"], "special form");
    assert_eq!(describe("nonsense"), Value::Null);

    let library = client.ask(json!({"op": "source", "file": "abel/core.abel"}));
    assert!(library[0]["text"].as_str().unwrap().contains("(defn map"));
    let denied = client.ask(json!({"op": "source", "file": "/etc/hosts"}));
    assert!(denied[0]["problem"].as_str().unwrap().contains("isn't a file of Abel's library"));

    let mut names = |prefix: &str| -> Vec<String> {
        let all = client.ask(json!({"op": "complete", "prefix": prefix}));
        let all = all[0]["all"].as_array().unwrap().clone();
        all.iter().map(|one| one["text"].as_str().unwrap().to_owned()).collect()
    };
    assert_eq!(names("s/"), ["s/double", "s/slow"]);
    assert!(names("defr").contains(&"defrecord".to_owned()));

    // Types are found without running anything.
    let ty = client.ask(json!({"op": "type", "text": "(do (println 1) [(s/double 2)])"}));
    assert_eq!(ty, [json!({"done": true, "type": "(Vec s64)"})]);
    let ty = client.ask(json!({"op": "type", "text": "(def unknown 1)"}));
    assert_eq!(ty[0]["type"], "s64");
    assert_eq!(client.ask(json!({"op": "describe", "name": "unknown"})), [json!({"done": true})]);
}

#[test]
fn files_are_loaded_again() {
    let session = Session::new(SHOP, &[]);
    let mut client = session.connect();
    let changed = "(ns shop)\n(defn quadruple [n] (double (double n)))\n(defn double [n] (* 2 n))";
    let answer = client.ask(json!({"op": "load", "file": "src/shop.abel", "text": changed}));
    let revision = &answer[0]["revision"];
    let expected = json!({"done": true, "ok": true, "namespace": "shop", "revision": revision});
    assert_eq!(answer, [expected]);
    assert_eq!(client.eval("(quadruple 2)")[0]["value"], "8");
    let answer = client
        .ask(json!({"op": "load", "file": "src/shop.abel", "text": "(ns shop) (defn a [] b)"}));
    assert_eq!(answer[1]["ok"], false);
    assert_eq!(client.eval("(quadruple 3)")[0]["value"], "12");
}

#[test]
fn evaluations_can_be_interrupted() {
    let session = Session::new(&[], &[]);
    let (mut client, mut other) = (session.connect(), session.connect());
    let id = client.send(json!({"op": "eval", "text": "(println \"on\") (loop [] (recur))"}));
    let mut line = String::new();
    client.lines.read_line(&mut line).unwrap();
    assert!(line.contains("on\\n"), "{line}");
    // Another client's requests wait for it, and don't stop it.
    other.send(json!({"op": "interrupt"}));
    let waiting = other.send(json!({"op": "eval", "text": "(+ 1 1)"}));
    std::thread::sleep(Duration::from_millis(200));
    client.send(json!({"op": "interrupt"}));
    let answer = client.receive(id);
    assert_eq!(answer.last().unwrap()["ok"], false, "{answer:?}");
    assert_eq!(other.receive(waiting)[0]["value"], "2");

    // Tasks go on between requests.
    client.eval("(ns user (:require [abel.time :as t]))");
    client.eval("(def n (atom 0)) (spawn (dotimes [i 5] (t/sleep (t/ms 1)) (swap! n inc)))");
    std::thread::sleep(Duration::from_millis(200));
    assert_eq!(client.eval("@n")[0]["value"], "5");
    client.eval("(spawn (t/sleep (t/ms 1)) (assert false))");
    let mut line = String::new();
    client.lines.read_line(&mut line).unwrap();
    let message: Value = serde_json::from_str(&line).unwrap();
    assert_eq!(message["diagnostic"]["message"], "the assertion failed");
    assert_eq!(message.get("id"), None);
}

/// Only those who can read the file can use the session.
#[test]
fn strangers_are_refused() {
    let session = Session::new(&[], &[]);
    let (address, token) = session.details();
    #[cfg(unix)]
    {
        let path = Path::new(session.directory.path()).join(".abel-repl");
        let permissions = std::fs::metadata(path).unwrap().permissions();
        assert_eq!(std::os::unix::fs::PermissionsExt::mode(&permissions) & 0o777, 0o600);
    }
    let answer = |request: &str| {
        let mut stream = TcpStream::connect(&address).unwrap();
        stream.set_read_timeout(Some(Duration::from_secs(60))).unwrap();
        stream.write_all(request.as_bytes()).unwrap();
        let mut answer = String::new();
        // Closing a connection with unread input can be an error for the other side.
        let _ = stream.read_to_string(&mut answer);
        answer
    };
    let eval = json!({"id": 1, "op": "eval", "text": "(+ 1 2)"});
    assert!(answer(&format!("{eval}\n")).contains("the first request must be `hello`"));
    let hello = json!({"op": "hello", "token": "0".repeat(token.len())});
    assert!(answer(&format!("{hello}\n{eval}\n")).contains("the first request must be `hello`"));
    // A browser on a page of somebody else sends this.
    let hello = json!({"op": "hello", "token": token});
    let page = format!("POST / HTTP/1.1\r\nHost: {address}\r\n\r\n{hello}\n{eval}\n");
    assert_eq!(answer(&page), "");
    assert_eq!(session.connect().eval("(+ 1 2)")[0]["value"], "3");
}

#[test]
fn a_new_namespace_starts_with_its_form() {
    let session = Session::new(&[], &[]);
    let mut client = session.connect();
    let request = |text: &str| json!({"op": "eval", "text": text, "namespace": "shop"});
    let problem = client.ask(request("1")).pop().unwrap()["problem"].clone();
    assert_eq!(problem, "the namespace `shop` isn't loaded; load its file first");
    let last = client.ask(request("; Prices.\n(ns shop) (def price 3)")).pop().unwrap();
    assert_eq!((&last["ok"], &last["namespace"]), (&json!(true), &json!("shop")));
    assert_eq!(client.ask(request("price"))[0]["value"], "3");
}

/// Clients that subscribe learn what others do, and can go on where they were.
#[test]
fn subscribers_hear_everything() {
    let session = Session::new(&[], &[]);
    let (mut watcher, mut other) = (session.connect(), session.connect());
    other.eval("(def x 1)");
    let next = |client: &mut Client| {
        let mut line = String::new();
        client.lines.read_line(&mut line).unwrap();
        serde_json::from_str::<Value>(&line).unwrap()
    };
    let answer = watcher.ask(json!({"op": "subscribe", "after": 0})).remove(0);
    assert_eq!((&answer["done"], &answer["complete"]), (&json!(true), &json!(true)));
    let own = &answer["client"];
    let submitted = next(&mut watcher);
    assert_eq!((&submitted["submitted"], &submitted["line"]), (&json!("(def x 1)"), &json!(1)));
    assert!(submitted["client"].is_u64() && submitted["client"] != *own);
    assert_eq!(next(&mut watcher)["defined"], "x");
    let done = next(&mut watcher);
    assert_eq!((&done["done"], &done["revision"]), (&json!(true), &answer["revision"]));
    let last = done["position"].as_u64().unwrap();
    assert_eq!(last, answer["last"]);

    // Someone who doesn't subscribe hears nothing of it.
    watcher.send(json!({"op": "eval", "text": "(println 5)"}));
    let mine = [next(&mut watcher), next(&mut watcher), next(&mut watcher), next(&mut watcher)];
    assert!(mine.iter().all(|message| message["id"] == watcher.count), "{mine:?}");
    assert_eq!((&mine[0]["submitted"], &mine[1]["out"]), (&json!("(println 5)"), &json!("5\n")));
    assert_eq!(other.eval("(+ x 1)"), [json!({"value": "2", "type": "s64"})]);

    // Definitions that someone else changed meanwhile aren't overwritten.
    let revision = &answer["revision"];
    other.eval("(def x 2)");
    let request = json!({"op": "eval", "text": "(def x 3)", "expected": revision});
    let refused = other.ask(request).remove(0);
    assert_eq!((&refused["ok"], refused["problem"].is_string()), (&json!(false), true));
    assert_eq!(other.eval("x")[0]["value"], "2");

    drop(watcher);
    let mut watcher = session.connect();
    watcher.ask(json!({"op": "subscribe", "after": last}));
    let again = next(&mut watcher);
    assert_eq!((&again["submitted"], &again["client"]), (&json!("(println 5)"), own));
}

/// The log of a killed session can be read, and says what was running.
#[test]
fn killed_sessions_leave_a_log() {
    let mut session = Session::new(&[], &["--log"]);
    let mut client = session.connect();
    client.eval("(println \"on\") (def x 41)");
    client
        .send(json!({"op": "eval", "text": "(inc x) (loop [i 0] (if (< i 0) i (recur (inc i))))"}));
    let mut line = String::new();
    client.lines.read_line(&mut line).unwrap();
    std::thread::sleep(Duration::from_millis(200));
    session.kill();
    let shown = std::process::Command::new(env!("CARGO_BIN_EXE_abel"))
        .arg("log")
        .current_dir(session.directory.path())
        .output()
        .unwrap();
    let expected = "user=> (println \"on\")
on
unit
user=> (def x 41)
; x : s64
user=> (inc x)
42
user=> (loop [i 0] (if (< i 0) i (recur (inc i))))
; The session ended while this ran. It may have had effects.
";
    assert_eq!(String::from_utf8(shown.stdout).unwrap(), expected);
}

#[test]
fn editors_can_build() {
    let session = Session::new(SHOP, &[]);
    let mut client = session.connect();
    client.eval("(ns shop (:require [abel.time :as t])) (defn triple [n] (* 3 n))");
    let built = client.ask(json!({"op": "build"})).remove(0);
    assert_eq!((&built["ok"], &built["only-here"]), (&json!(true), &json!(["shop/triple"])));
    client.eval("(defn ^:export f ^s64 [] 1) (def start (t/now))");
    let built = client.ask(json!({"op": "build"})).remove(0);
    assert_eq!((&built["ok"], &built["size"]), (&json!(false), &json!(null)));
    let message = built["problems"][0]["message"].as_str().unwrap();
    assert!(message.contains("`start` can't use an import"), "{message}");
}

#[test]
fn editors_can_go_back() {
    let session = Session::new(SHOP, &[]);
    let (mut client, mut other) = (session.connect(), session.connect());
    client.eval("(def n (atom 1))");
    other.eval("1");
    client.eval("(reset! n 2)");
    let moved = client.ask(json!({"op": "undo"})).remove(0);
    assert_eq!(moved["undone"], json!(["(reset! n 2)"]));
    assert_eq!((&moved["branch"], &moved["back"]), (&json!(2), &json!(1)));
    // The other one has moved too. Since it didn't subscribe, it hears nothing that it may not know.
    assert_eq!(other.eval("@n"), client.eval("@n"));
    assert_eq!(client.eval("@n")[0]["value"], "1");
    client.ask(json!({"op": "fork"}));
    client.eval("(reset! n 5)");
    assert_eq!(other.eval("@n")[0]["value"], "1");
    let all = client.ask(json!({"op": "branches"})).remove(0);
    let current = |one: &Value| one["current"] == true;
    let found = all["branches"].as_array().unwrap().iter().find(|one| current(one)).unwrap();
    assert_eq!((&found["branch"], &found["clients"]), (&json!(3), &json!(1)));
    let problem = client.ask(json!({"op": "switch"})).remove(0);
    assert_eq!(problem["problem"], "`branch` must be a number");
}
