//! `examples/embedding`: many instances of a handler that share a store.

use std::collections::BTreeSet;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{SocketAddr, TcpStream};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

fn example() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/embedding")
}

fn run(command: &mut Command) -> String {
    let output = command.output().unwrap();
    let errors = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{errors}");
    String::from_utf8(output.stdout).unwrap()
}

fn abel(args: &[&str]) -> String {
    let mut command = Command::new(env!("CARGO_BIN_EXE_abel"));
    run(command.args(args).current_dir(example().join("handler")))
}

/// The store, built as the README says.
fn store() -> Vec<u8> {
    let target = example().join("../../target/components");
    let mut command = Command::new(env!("CARGO"));
    command
        .args(["build", "--quiet", "--release", "--locked", "--target", "wasm32-wasip2"])
        .current_dir(example().join("store"))
        .env("CARGO_TARGET_DIR", &target)
        .env_remove("RUSTFLAGS");
    run(&mut command);
    std::fs::read(target.join("wasm32-wasip2/release/store.wasm")).unwrap()
}

/// Starts the host, which runs until the tests end.
fn serve() -> SocketAddr {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("handler.wasm");
    abel(&["build", "-o", path.to_str().unwrap()]);
    let handler = std::fs::read(path).unwrap();
    let store = store();
    let (send, address) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        tokio::runtime::Runtime::new().unwrap().block_on(async {
            let host = embedding::Host::new(&store, &handler).await.unwrap();
            let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
            send.send(listener.local_addr().unwrap()).unwrap();
            host.serve(listener).await.unwrap();
        });
    });
    address.recv().unwrap()
}

#[derive(Debug)]
struct Answer {
    status: u16,
    instance: u64,
    body: String,
}

/// A request whose body isn't sent yet.
struct Open(TcpStream);

impl Open {
    fn new(server: SocketAddr, method: &str, path: &str, size: usize) -> Self {
        let mut stream = TcpStream::connect(server).unwrap();
        stream.set_read_timeout(Some(Duration::from_secs(60))).unwrap();
        write!(
            stream,
            "{method} {path} HTTP/1.1\r\nHost: shop.test\r\nConnection: close\r\nContent-Length: {size}\r\n\r\n"
        )
        .unwrap();
        Self(stream)
    }

    fn finish(mut self, body: &str) -> Answer {
        self.0.write_all(body.as_bytes()).unwrap();
        let mut lines = BufReader::new(self.0);
        let mut line = || {
            let mut line = String::new();
            lines.read_line(&mut line).unwrap();
            line.trim_end().to_lowercase()
        };
        let status = line().split(' ').nth(1).unwrap().parse().unwrap();
        let mut instance = 0;
        loop {
            let line = line();
            if line.is_empty() {
                break;
            }
            if let Some(number) = line.strip_prefix("x-instance: ") {
                instance = number.parse().unwrap();
            }
        }
        let mut body = String::new();
        lines.read_to_string(&mut body).unwrap();
        Answer { status, instance, body }
    }
}

#[test]
fn instances_share_a_store() {
    let server = serve();
    let ask = |method: &str, path: &str, body: &str| {
        Open::new(server, method, path, body.len()).finish(body)
    };
    let good = |answer: Answer, body: &str| {
        assert_eq!((answer.status, &*answer.body), (200, body), "{answer:?}");
        answer.instance
    };
    let first = good(ask("POST", "/tea", "5"), "5\n");
    let second = good(ask("GET", "/tea", ""), "5\n");
    assert_ne!(first, second);

    // While one instance waits for its client, others answer, and one of them stops.
    let slow = Open::new(server, "POST", "/tea", 2);
    good(ask("POST", "/tea", "1"), "6\n");
    let broken = ask("POST", "/tea", &i64::MAX.to_string());
    assert_eq!((broken.status, &*broken.body), (500, "Something went wrong.\n"));
    good(ask("GET", "/", ""), "tea 6\n");
    let slow = good(slow.finish("-2"), "4\n");
    assert!(slow != broken.instance && slow != first);

    // No change is lost, whoever makes it.
    let instances: BTreeSet<u64> = std::thread::scope(|scope| {
        let clients: Vec<_> = (0..20)
            .map(|_| {
                scope.spawn(|| {
                    let all = (0..20).map(|_| ask("POST", "/cups", "1"));
                    all.inspect(|answer| assert_eq!(answer.status, 200, "{answer:?}"))
                        .map(|answer| answer.instance)
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        clients.into_iter().flat_map(|client| client.join().unwrap()).collect()
    });
    assert_eq!(instances.len(), 400);
    good(ask("GET", "/", ""), "cups 400\ntea 4\n");

    assert_eq!(ask("DELETE", "/cups", "").status, 204);
    assert_eq!(ask("GET", "/cups", "").status, 404);
}

/// The handler needs neither the host nor the store for its own tests.
#[test]
fn the_handler_has_tests() {
    let text = abel(&["test"]);
    assert!(text.ends_with(" passed, 0 failed\n"), "{text}");
}
