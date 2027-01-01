//! `abel serve`, as a browser and a terminal use it.

use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpStream;
use std::path::Path;
use std::process::{Child, ChildStderr, Command, Output, Stdio};
use std::time::Duration;

const APP: &str = r#"(ns app
  (:require [abel.http :as http]
            [abel.time :as time]
            ["wasi:http/types@0.3.0" :as wasi]))

(def visits (atom 0))
(def here (atom 0))

(defn ^:private wait-for-two ^(~> unit) []
  (when (< @here 2) (time/sleep (time/ms 5)) (recur)))

(defn ^:private count-down ^(~> unit) [^(Writer u8) out ^s64 n]
  (when (and (> n 0) (write! out (bytes (str n "\n")))) (recur out (dec n))))

(defn ^:http-handler app
  ^(~> (Result http/Response wasi/error-code)) [^http/Request request]
  (match (:uri request)
    "/" (ok (http/response (str "Visit " (swap! visits inc))))
    "/both" (do (swap! here inc) (wait-for-two) (ok (http/response "both")))
    "/echo" (ok (http/response (or-else (http/body-string request) "?")))
    "/host" (ok (http/response (str (:server-name request) " " (:server-port request))))
    "/trap" (ok (http/response (str (quot 1 @(atom 0)))))
    "/fail" (err (wasi/connection-timeout))
    "/slow" (do (time/sleep (time/ms 600)) (ok (http/response "late")))
    "/get" (ok (or-else (http/get "http://127.0.0.1:9/") (http/response "denied")))
    "/count" (let [(tuple out in) (stream)]
               (spawn (count-down out 3))
               (ok (http/response in)))
    _ (ok (http/not-found "No such page"))))
"#;

struct Server {
    process: Child,
    port: u16,
    errors: BufReader<ChildStderr>,
    _directory: tempfile::TempDir,
}

impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.process.kill();
        let _ = self.process.wait();
    }
}

fn abel(directory: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_abel")).args(args).current_dir(directory).output().unwrap()
}

impl Server {
    /// Serves the file, or the component that is built of it.
    fn new(is_built: bool) -> Self {
        let directory = tempfile::tempdir().unwrap();
        std::fs::write(directory.path().join("app.abel"), APP).unwrap();
        let file = match is_built {
            true => {
                let built = abel(directory.path(), &["build", "app.abel"]);
                assert!(built.status.success(), "{built:?}");
                "app.wasm"
            }
            false => "app.abel",
        };
        let mut process = Command::new(env!("CARGO_BIN_EXE_abel"))
            .args(["serve", file, "--addr", "0"])
            .current_dir(directory.path())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let mut line = String::new();
        BufReader::new(process.stdout.take().unwrap()).read_line(&mut line).unwrap();
        let port = line.trim().strip_prefix("Listening on http://localhost:");
        let port = port.unwrap_or_else(|| panic!("{line}")).parse().unwrap();
        let errors = BufReader::new(process.stderr.take().unwrap());
        Self { process, port, errors, _directory: directory }
    }

    fn send(&self, method: &str, path: &str, body: &str) -> TcpStream {
        let mut stream = TcpStream::connect(("127.0.0.1", self.port)).unwrap();
        stream.set_read_timeout(Some(Duration::from_secs(60))).unwrap();
        write!(
            stream,
            "{method} {path} HTTP/1.1\r\nHost: example.com:81\r\nConnection: close\r\n\
             Content-Length: {}\r\n\r\n{body}",
            body.len()
        )
        .unwrap();
        stream
    }

    fn get(&self, path: &str) -> (u16, String) {
        received(self.send("GET", path, ""))
    }

    /// Lines of the errors, up to one that has a text.
    fn errors_until(&mut self, text: &str) -> String {
        let mut all = String::new();
        loop {
            let before = all.len();
            assert!(self.errors.read_line(&mut all).unwrap() > 0, "{all}");
            if all[before..].contains(text) {
                return all;
            }
        }
    }
}

/// The status and the body of a response.
fn received(mut stream: TcpStream) -> (u16, String) {
    let mut text = String::new();
    stream.read_to_string(&mut text).unwrap();
    let (head, body) = text.split_once("\r\n\r\n").unwrap_or_else(|| panic!("{text:?}"));
    let status = head.split(' ').nth(1).unwrap().parse().unwrap();
    if !head.to_ascii_lowercase().contains("transfer-encoding: chunked") {
        return (status, body.to_owned());
    }
    let (mut rest, mut all) = (body, String::new());
    loop {
        let (size, after) = rest.split_once("\r\n").unwrap();
        let size = usize::from_str_radix(size, 16).unwrap();
        if size == 0 {
            return (status, all);
        }
        all += &after[..size];
        rest = &after[size + 2..];
    }
}

fn answers(is_built: bool) {
    let mut server = Server::new(is_built);
    // All requests have the same instance.
    for n in 1..=3 {
        assert_eq!(server.get("/"), (200, format!("Visit {n}")));
    }
    assert_eq!(server.get("/nothing").0, 404);
    assert_eq!(server.get("/host").1, "example.com 81");
    assert_eq!(received(server.send("POST", "/echo", "æ 1")), (200, "æ 1".into()));
    // The body goes on after the handler has returned.
    assert_eq!(server.get("/count").1, "3\n2\n1\n");
    // Each of these waits for the other.
    let both = [(); 2].map(|()| server.send("GET", "/both", ""));
    assert_eq!(both.map(received), [(); 2].map(|()| (200, "both".into())));

    assert_eq!(server.get("/get").1, "denied");
    server.errors_until("`--http` allows them");
    assert_eq!(server.get("/fail").0, 500);
    server.errors_until("the handler returned the error");

    // A trap is explained, and the next request has a new instance.
    assert_eq!(server.get("/trap").0, 500);
    let errors = server.errors_until("starts again");
    // A component has no source to explain it with.
    let expected = if is_built { "unreachable" } else { "division by zero\n  --> app.abel:22:" };
    assert!(errors.contains(expected), "{errors}");
    assert_eq!(server.get("/"), (200, "Visit 1".into()));

    let mut stream = TcpStream::connect(("127.0.0.1", server.port)).unwrap();
    write!(stream, "GET / HTTP/1.0\r\n\r\n").unwrap();
    assert_eq!(received(stream).0, 400);
}

#[test]
fn a_file_answers_requests() {
    answers(false);
}

#[test]
fn a_component_answers_requests() {
    answers(true);
}

#[cfg(unix)]
#[test]
fn it_stops_after_the_open_requests() {
    let mut server = Server::new(false);
    server.get("/");
    let slow = server.send("GET", "/slow", "");
    std::thread::sleep(Duration::from_millis(200));
    let id = server.process.id().to_string();
    assert!(Command::new("kill").args(["-INT", &id]).status().unwrap().success());
    assert_eq!(received(slow), (200, "late".into()));
    assert!(server.process.wait().unwrap().success());
}

#[test]
fn mistakes() {
    let directory = tempfile::tempdir().unwrap();
    let write = |name: &str, text: &str| std::fs::write(directory.path().join(name), text).unwrap();
    write("app.abel", APP);
    write("main.abel", "(defn ^:main start [] (println 1))");
    write("other.abel", "(defn ^:export f [^s64 n] n)");
    let fail = |args: &[&str]| {
        let output = abel(directory.path(), args);
        assert_eq!(output.status.code(), Some(1), "{args:?}");
        String::from_utf8(output.stderr).unwrap()
    };
    assert!(fail(&["run", "app.abel"]).contains("use `abel serve`"));
    assert!(fail(&["serve", "main.abel"]).contains("use `abel run`"));
    assert!(fail(&["serve", "other.abel"]).contains("`^:http-handler`"));
    let taken = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let port = taken.local_addr().unwrap().port().to_string();
    let error = fail(&["serve", "app.abel", "--addr", &port]);
    assert!(error.contains("something else listens on 127.0.0.1:"), "{error}");
    assert!(fail(&["serve", "app.abel", "--addr", "nowhere"]).contains("nowhere"));
}
