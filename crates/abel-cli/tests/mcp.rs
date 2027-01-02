//! What agents get from `abel mcp`.

use serde_json::{Value, json};
use std::io::{BufRead, BufReader, Write};
use std::net::TcpStream;
use std::path::Path;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::time::{Duration, Instant};

mod session;
use session::Session;

const MODERN: &str = "2026-07-28";

struct Agent {
    process: Child,
    input: Option<ChildStdin>,
    output: BufReader<ChildStdout>,
    is_modern: bool,
    count: u64,
}

impl Drop for Agent {
    fn drop(&mut self) {
        let _ = self.process.kill();
        let _ = self.process.wait();
    }
}

impl Agent {
    fn new(directory: &Path, is_modern: bool) -> Self {
        let mut process = Command::new(env!("CARGO_BIN_EXE_abel"))
            .arg("mcp")
            .current_dir(directory)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let output = BufReader::new(process.stdout.take().unwrap());
        let input = process.stdin.take();
        Self { process, input, output, is_modern, count: 0 }
    }

    fn write(&mut self, message: &Value) {
        writeln!(self.input.as_mut().unwrap(), "{message}").unwrap();
    }

    fn send(&mut self, method: &str, mut params: Value) -> u64 {
        self.count += 1;
        if self.is_modern {
            params["_meta"] = json!({
                "io.modelcontextprotocol/protocolVersion": MODERN,
                "io.modelcontextprotocol/clientCapabilities": {},
            });
        }
        let id = self.count;
        self.write(&json!({"jsonrpc": "2.0", "id": id, "method": method, "params": params}));
        id
    }

    /// Nothing but messages is ever written.
    fn receive(&mut self) -> Value {
        let mut line = String::new();
        assert!(self.output.read_line(&mut line).unwrap() > 0, "it ended");
        let message: Value = serde_json::from_str(&line).unwrap();
        assert_eq!(message["jsonrpc"], "2.0");
        message
    }

    fn ask(&mut self, method: &str, params: Value) -> Value {
        let id = self.send(method, params);
        let answer = self.receive();
        assert_eq!(answer["id"], id, "{answer}");
        answer
    }

    /// The text of a result, and whether it worked.
    fn call(&mut self, name: &str, arguments: Value) -> (String, bool) {
        let answer = self.ask("tools/call", json!({"name": name, "arguments": arguments}));
        let result = &answer["result"];
        assert_eq!(result["resultType"] == "complete", self.is_modern, "{answer}");
        let text = result["content"][0]["text"].as_str().unwrap_or_else(|| panic!("{answer}"));
        (text.to_owned(), result["isError"] == false)
    }

    fn works(&mut self, name: &str, arguments: Value) -> String {
        let (text, ok) = self.call(name, arguments);
        assert!(ok, "{text}");
        text
    }

    fn fails(&mut self, name: &str, arguments: Value, problem: &str) {
        let (text, ok) = self.call(name, arguments);
        assert!(!ok && text.contains(problem), "{text}");
    }

    fn leave(mut self) {
        self.input = None;
        assert!(self.process.wait().unwrap().success());
    }
}

/// An editor of the user, in the session that agents join.
struct User(BufReader<TcpStream>);

impl User {
    fn new(session: &Session) -> Self {
        let text = std::fs::read_to_string(session.directory.path().join(".abel-repl")).unwrap();
        let details: Value = serde_json::from_str(&text).unwrap();
        let stream = TcpStream::connect(details["address"].as_str().unwrap()).unwrap();
        let mut user = Self(BufReader::new(stream));
        user.ask(json!({"op": "hello", "token": details["token"]}));
        user
    }

    fn ask(&mut self, mut request: Value) -> Vec<Value> {
        request["id"] = 1.into();
        writeln!(self.0.get_mut(), "{request}").unwrap();
        let mut all = Vec::new();
        loop {
            let mut line = String::new();
            assert!(self.0.read_line(&mut line).unwrap() > 0);
            all.push(serde_json::from_str::<Value>(&line).unwrap());
            if all.last().unwrap()["done"] == true {
                return all;
            }
        }
    }

    fn eval(&mut self, text: &str) -> Value {
        self.ask(json!({"op": "eval", "text": text})).remove(0)["value"].take()
    }

    fn branches(&mut self) -> usize {
        let all = self.ask(json!({"op": "branches"}));
        all[0]["branches"].as_array().unwrap().len()
    }
}

#[test]
fn agents_have_a_session_of_their_own() {
    for is_modern in [false, true] {
        let directory = tempfile::tempdir().unwrap();
        let mut agent = Agent::new(directory.path(), is_modern);
        let text = agent.works("eval", json!({"code": "(print \"a\") (defn f [x] (* x 2)) (f 4)"}));
        let expected = "Started branch 2 from 1.\na\nunit : unit\n; f : (Fn [a] a), where a is a \
                        number\n8 : s64\n[branch 2, namespace user, revision 2]";
        assert_eq!(text, expected);

        // Without a branch, a call knows nothing of earlier ones.
        agent.fails("eval", json!({"code": "(f 4)"}), "unknown name `f`");
        agent.fails("type", json!({"code": "(f 4)"}), "unknown name `f`");
        assert_eq!(agent.works("type", json!({"code": "(f 4)", "branch": 2})), "s64");
        // Each branch goes on in its namespace.
        agent.works("eval", json!({"code": "(ns other) (def n (atom 1))", "branch": 2}));
        agent.works("eval", json!({"code": "(reset! n 2)", "branch": 2}));
        let text = agent.works("undo", json!({"branch": 2}));
        assert!(text.contains("Undone: (reset! n 2)\nThis is branch 4 now."), "{text}");
        assert!(agent.works("eval", json!({"code": "@n", "branch": 4})).starts_with("1 : s64"));
        assert!(agent.works("eval", json!({"code": "@n", "branch": 2})).starts_with("2 : s64"));
        let code = json!({"code": "(f 1)", "branch": 2, "namespace": "user"});
        assert!(agent.works("eval", code).starts_with("2 : s64"));
        assert_eq!(agent.works("fork", json!({"branch": 2})), "Started branch 5 from 2.");
        let text = agent.works("branches", json!({}));
        assert!(text.starts_with("1: 0 forms, revision 0 (the user's)\n2: "), "{text}");
        agent.works("close", json!({"branch": 2}));
        agent.fails("eval", json!({"code": "1", "branch": 2}), "there is no branch 2");

        let text = agent.works("describe", json!({"name": "map"}));
        assert!(text.starts_with("abel.core/map : (Fn ") && text.contains("collection"), "{text}");
        assert!(agent.works("complete", json!({"prefix": "redu"})).contains("reduce : (Fn"));
        let text = agent.works("build", json!({"branch": 4}));
        assert!(text.contains("No file has: other/n, user/f"), "{text}");

        let path = directory.path().join("shapes.abel");
        let source = "(ns shapes)\n(defn area ^f64 [^f64 w ^f64 h] (* w h))";
        std::fs::write(&path, source).unwrap();
        let text = agent.works("load", json!({"path": "shapes.abel"}));
        assert!(text.contains("[branch 6, namespace shapes"), "{text}");
        let text = agent.works("eval", json!({"code": "(area 2.0 1.5)", "branch": 6}));
        assert!(text.starts_with("3.0 : f64"), "{text}");
        let revision = text.rsplit_once("revision ").unwrap().1.trim_end_matches(']');
        let revision: u64 = revision.parse().unwrap();
        let old = json!({"path": "shapes.abel", "branch": 6, "expected_revision": revision - 1});
        agent.fails("load", old, "definitions have changed");

        agent.fails("eval", json!({}), "`code` is missing");
        agent.fails("eval", json!({"code": 1}), "`code` must be a string");
        agent.fails("eval", json!({"code": "1", "brnch": 1}), "no argument `brnch`");
        agent.fails("load", json!({"path": "nothing.abel"}), "can't read");
        agent.leave();
    }
}

#[test]
fn both_ways_to_start_work() {
    let directory = tempfile::tempdir().unwrap();
    let mut agent = Agent::new(directory.path(), false);
    for (asked, given) in [("2025-06-18", "2025-06-18"), ("2099-01-01", "2025-11-25")] {
        let params = json!({"protocolVersion": asked, "capabilities": {}, "clientInfo": {}});
        let result = agent.ask("initialize", params)["result"].take();
        assert_eq!(result["protocolVersion"], given);
        assert!(result["instructions"].as_str().unwrap().contains("branch"));
        assert!(result.get("resultType").is_none());
    }
    agent.write(&json!({"jsonrpc": "2.0", "method": "notifications/initialized"}));
    assert_eq!(agent.ask("ping", json!({}))["result"], json!({}));
    let tools = agent.ask("tools/list", json!({}))["result"].take();
    assert_eq!(tools["tools"].as_array().unwrap().len(), 10);
    assert!(tools.get("ttlMs").is_none());
    assert_eq!(agent.ask("nothing", json!({}))["error"]["code"], -32601);
    assert_eq!(agent.ask("tools/call", json!({"name": "nothing"}))["error"]["code"], -32602);
    writeln!(agent.input.as_mut().unwrap(), "{{").unwrap();
    assert_eq!(agent.receive()["error"]["code"], -32700);

    agent.is_modern = true;
    let found = agent.ask("server/discover", json!({}))["result"].take();
    assert_eq!(found["supportedVersions"][0], MODERN);
    assert_eq!(found["resultType"], "complete");
    assert_eq!(found["_meta"]["io.modelcontextprotocol/serverInfo"]["name"], "abel");
    let again = agent.ask("tools/list", json!({}))["result"].take();
    assert_eq!(again["tools"], tools["tools"]);
    assert!(again["ttlMs"].is_u64() && again["cacheScope"] == "public");
    agent.is_modern = false;
    let meta = json!({"_meta": {"io.modelcontextprotocol/protocolVersion": "1900-01-01"}});
    let error = agent.ask("tools/list", meta)["error"].take();
    assert_eq!((&error["code"], &error["data"]["supported"][0]), (&json!(-32022), &json!(MODERN)));
    agent.leave();
}

const ENDLESS: &str = "(loop [i 0] (if (= i -1) i (recur (bit-and (inc i) 1023))))";

#[test]
fn results_and_time_have_limits() {
    let directory = tempfile::tempdir().unwrap();
    let mut agent = Agent::new(directory.path(), false);
    let code = "(println \"first\") (dotimes [i 20000] (println \"line\" i)) (println \"last\")";
    let text = agent.works("eval", json!({"code": code}));
    assert!(text.len() < 31_000, "{}", text.len());
    assert!(text.contains("\nfirst\n") && text.contains(" bytes left out]"));
    assert!(text.contains("line 19999\n") && text.contains("\nlast\n"));

    let start = Instant::now();
    let code = format!("(def n (atom 1)) (reset! n 2) {ENDLESS}");
    agent.fails("eval", json!({"code": code, "timeout": 1}), "It was stopped after 1 s.");
    assert!(start.elapsed() < Duration::from_secs(20));
    assert!(agent.works("eval", json!({"code": "@n", "branch": 3})).starts_with("2 : s64"));

    // What is cancelled has no answer, whether it runs or waits. Others don't wait for a ping.
    let runs = agent.send("tools/call", json!({"name": "eval", "arguments": {"code": ENDLESS}}));
    let waits =
        agent.send("tools/call", json!({"name": "eval", "arguments": {"code": "1", "branch": 3}}));
    std::thread::sleep(Duration::from_millis(300));
    assert_eq!(agent.ask("ping", json!({}))["result"], json!({}));
    for id in [waits, runs] {
        agent.write(&json!({
            "jsonrpc": "2.0", "method": "notifications/cancelled", "params": {"requestId": id},
        }));
    }
    assert!(agent.works("eval", json!({"code": "(inc @n)", "branch": 3})).starts_with("3 : s64"));
    // Leaving stops what runs.
    agent.send("tools/call", json!({"name": "eval", "arguments": {"code": ENDLESS}}));
    std::thread::sleep(Duration::from_millis(300));
    agent.leave();
}

#[test]
fn agents_work_beside_the_user() {
    let mut session = Session::new(&[], &[]);
    let mut user = User::new(&session);
    user.eval("(def n (atom 1))");
    let mut agent = Agent::new(session.directory.path(), true);
    assert!(agent.works("type", json!({"code": "@n"})).starts_with("s64"));
    assert_eq!(user.branches(), 1, "questions need no branch");

    let text = agent.works("eval", json!({"code": "(reset! n 10)"}));
    assert!(text.contains("Started branch 2 from 1.\n10 : s64"), "{text}");
    assert_eq!(user.eval("@n"), "1");
    user.eval("(reset! n 3)");
    assert!(agent.works("eval", json!({"code": "@n", "branch": 2})).starts_with("10 : s64"));
    // It can do that if the user wants it.
    agent.works("eval", json!({"code": "(swap! n inc)", "branch": 1}));
    assert_eq!(user.eval("@n"), "4");
    // A new branch is from how things are now.
    assert!(agent.works("eval", json!({"code": "@n"})).contains("4 : s64"));
    let text = agent.works("branches", json!({}));
    assert!(text.contains("(the user's)") && text.contains("the session of the user"), "{text}");

    // The user goes on where the agent was.
    user.ask(json!({"op": "switch", "branch": 2}));
    assert_eq!(user.eval("@n"), "10");

    let code = "(ns web (:require [abel.http :as http])) (http/get \"http://localhost:1/\")";
    let (text, _) = agent.call("eval", json!({"code": code}));
    assert!(text.contains("`--http` allows them. Only the user can do that"), "{text}");

    // What nobody else uses goes with the agent.
    assert_eq!(user.branches(), 4);
    agent.leave();
    let end = Instant::now() + Duration::from_secs(20);
    while user.branches() > 2 && Instant::now() < end {
        std::thread::sleep(Duration::from_millis(20));
    }
    assert_eq!(user.branches(), 2);
    assert_eq!(user.eval("@n"), "10");

    let mut agent = Agent::new(session.directory.path(), true);
    agent.works("eval", json!({"code": "(reset! n 1)"}));
    session.kill();
    let (text, ok) = agent.call("eval", json!({"code": "@n"}));
    // Whether it has noticed that already is up to chance.
    assert!(!ok && (text.contains("has ended") || text.contains("unknown name")), "{text}");
    assert!(agent.works("eval", json!({"code": "(+ 1 2)"})).contains("3 : s64"));
    assert!(agent.works("branches", json!({})).contains("only for agents"));
}

/// The file could be in a repository of somebody else.
#[test]
fn sessions_are_on_this_computer() {
    let directory = tempfile::tempdir().unwrap();
    let details = json!({"address": "192.0.2.1:7000", "token": "a"});
    std::fs::write(directory.path().join(".abel-repl"), details.to_string()).unwrap();
    let mut agent = Agent::new(directory.path(), false);
    agent.fails("eval", json!({"code": "1"}), "192.0.2.1:7000 isn't on this computer");
}
