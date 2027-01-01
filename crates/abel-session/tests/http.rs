//! `abel.http`: handlers that are called directly, services, and requests to a real server.

use abel_compiler::{Compiler, NoLoader};
use abel_session::{MacroHost, Program, Session};
use abel_syntax::read_all;
use abel_wit::Packages;
use http_body_util::{BodyExt, Full};
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{SocketAddr, TcpListener};
use std::sync::Arc;
use std::sync::atomic::{AtomicU32, Ordering::SeqCst};
use std::time::Duration;
use wasmtime::component::Component;
use wasmtime_wasi_http::p3::Request;
use wasmtime_wasi_http::p3::bindings::Service;

const REQUIRE: &str = "(ns user (:require [abel.http :as http] [abel.string :as string]
                                           [\"wasi:http/types\" :as wasi]))";

struct Test(Session);

impl Test {
    fn new() -> Self {
        let mut test = Self(Session::new(Box::new(NoLoader), Packages::wasi()).unwrap());
        assert_eq!(test.eval(REQUIRE), "in user");
        test
    }

    fn eval(&mut self, text: &str) -> String {
        let session = &mut self.0;
        let file = session.compiler.sources.add("test", text);
        let mut last = String::new();
        for form in read_all(file, text).unwrap() {
            last = match session.eval(&form) {
                Ok(found) => found.typed(),
                Err(error) => error.render(&session.compiler.sources, false),
            };
            session.check_memory().unwrap_or_else(|e| panic!("{text}: {e}"));
        }
        last
    }

    fn check(&mut self, cases: &[(&str, &str)]) {
        for (text, expected) in cases {
            assert_eq!(self.eval(text), *expected, "{text}");
        }
    }
}

#[test]
fn requests_and_responses_are_values() {
    Test::new().check(&[
        (
            "(http/response \"Hi\")",
            "(http/->Response 200 {} (http/text-body \"Hi\")) : Response",
        ),
        (
            "(-> (http/response unit) (http/status 204) (http/header \"X-A\" 1) (http/header \"x-a\" 2))",
            "(http/->Response 204 {\"x-a\" [\"2\"]} (http/no-body)) : Response",
        ),
        (
            "(let [r (-> (http/response (array (u8 1))) (http/add-header \"Set-Cookie\" \"a\")
                         (http/add-header \"set-cookie\" \"b\") (http/content-type \"x/y\"))]
               [(str (http/headers-of r)) (str (http/body-of r)) (str (http/get-header r \"SET-cookie\"))
                (str (http/get-header r \"none\"))])",
            "[\"{\\\"set-cookie\\\" [\\\"a\\\" \\\"b\\\"], \\\"content-type\\\" [\\\"x/y\\\"]}\" \
             \"(bytes-body (array 1))\" \"(some \\\"a\\\")\" \"(none)\"] : (Vec string)",
        ),
        (
            "[(http/redirect \"/a\") (http/redirect \"/a\" 303) (http/created \"/b\") (http/created \"/b\" \"x\")
              (http/bad-request \"no\") (http/not-found \"no\")]",
            "[(http/->Response 302 {\"location\" [\"/a\"]} (http/no-body)) \
             (http/->Response 303 {\"location\" [\"/a\"]} (http/no-body)) \
             (http/->Response 201 {\"location\" [\"/b\"]} (http/no-body)) \
             (http/->Response 201 {\"location\" [\"/b\"]} (http/text-body \"x\")) \
             (http/->Response 400 {} (http/text-body \"no\")) \
             (http/->Response 404 {} (http/text-body \"no\"))] : (Vec Response)",
        ),
        (
            "(-> (http/->request :post \"https://example.com:8443/a/b?c=d&e#f\") (http/body \"x\"))",
            "(http/->Request :post :https \"example.com\" 8443 \"/a/b\" (some \"c=d&e\") {} \
             (http/text-body \"x\")) : Request",
        ),
    ]);
}

#[test]
fn own_messages_and_contents() {
    let mut test = Test::new();
    test.eval(
        "(defrecord Page [^string title])
         (extend http/Content Page
           (as-body [page] (http/text-body (str \"<h1>\" (:title page) \"</h1>\"))))
         (defrecord Draft [^(Map string (Vec string)) headers ^http/Body content])
         (extend http/Message Draft
           (headers-of [draft] (:headers draft))
           (with-headers [draft headers] (assoc draft :headers headers))
           (body-of [draft] (:content draft))
           (with-body [draft body] (assoc draft :content body)))",
    );
    test.check(&[
        (
            "(http/body (http/response unit) (->Page \"Hi\"))",
            "(http/->Response 200 {} (http/text-body \"<h1>Hi</h1>\")) : Response",
        ),
        (
            "(-> (->Draft {} (http/no-body)) (http/header \"A\" 1) (http/body \"x\"))",
            "(->Draft {\"a\" [\"1\"]} (http/text-body \"x\")) : Draft",
        ),
        ("(http/as-body \"a\")", "(http/text-body \"a\") : Body"),
    ]);
}

#[test]
fn urls() {
    let mut test = Test::new();
    test.eval(
        "(defn parts [url]
           (let [r (http/->request :get url)]
             (str (:scheme r) \" \" (:server-name r) \" \" (:server-port r) \" \" (:uri r) \" \" (:query-string r))))",
    );
    for (url, expected) in [
        ("http://a.b", ":http a.b 80 / (none)"),
        ("HTTPS://a.b/", ":https a.b 443 / (none)"),
        ("http://a.b?x=/y?", ":http a.b 80 / (some \\\"x=/y?\\\")"),
        ("http://[::1]:80/x", ":http [::1] 80 /x (none)"),
        ("http://[::1]/x", ":http [::1] 80 /x (none)"),
        ("http://a:/x", ":http a: 80 /x (none)"),
        ("http://a:99999/x", ":http a:99999 80 /x (none)"),
        ("/x?", ":http localhost 80 /x (some \\\"\\\")"),
    ] {
        assert_eq!(test.eval(&format!("(parts \"{url}\")")), format!("\"{expected}\" : string"));
    }
}

const APP: &str = r#"
(defn wrap-powered [handler]
  (fn [request] (http/header (handler request) "x-powered-by" "Abel")))

(defn count-down ^(~> unit) [^(Writer u8) writer ^s64 n]
  (when (> n 0)
    (when (write! writer (bytes (str n " "))) (recur writer (dec n)))))

(defn describe [^http/Request r]
  (str (:request-method r) " " (:scheme r) " " (:server-name r) " " (:server-port r) " "
       (:uri r) " " (:query-string r) " " (http/get-header r "X-Test")))

(defn base [^http/Request r] (or-else (http/get-header r "x-upstream") ""))

(defn text-of ^(~> string) [^(Result http/Response wasi/error-code) found]
  (match found
    (ok response) (match (http/body-string response)
                    (ok text) (str (:status response) " " text)
                    (err e) (str "broken: " e))
    (err e) (str "failed: " e)))

(defn answer ^(~> (Result http/Response wasi/error-code)) [^http/Request r]
  (match (tuple (:request-method r) (:uri r))
    (tuple :get "/") (ok (http/content-type (http/response "Hello") "text/plain"))
    (tuple _ "/describe") (ok (http/response (describe r)))
    (tuple :post "/length") (ok (http/response (str (count (? (http/body-bytes r))))))
    (tuple :post "/echo") (ok (http/response (:body r)))
    ;; It goes on after the response has been returned.
    (tuple _ "/stream") (match (stream)
                          (tuple writer reader)
                            (do (spawn (count-down writer 2000)) (ok (http/response reader))))
    (tuple _ "/both") (let [a (spawn (text-of (http/get (str (base r) "/slow/a"))))
                            b (spawn (text-of (http/get (str (base r) "/slow/b"))))]
                        (ok (http/response (str (join a) "," (join b)))))
    (tuple _ "/proxy") (http/get (str (base r) "/long"))
    (tuple _ "/fail") (err (wasi/HTTP-response-timeout))
    (tuple _ "/invalid") (ok (http/header (http/response "") "a b" "c"))
    (tuple _ "/status") (ok (http/status (http/response "") 7))
    _ (ok (http/not-found unit))))
"#;

#[test]
fn handlers_can_be_called_directly() {
    let mut test = Test::new();
    test.eval(APP);
    test.eval("(defn ask [^http/Request r] (text-of (answer r)))");
    test.check(&[
        ("(ask (http/->request :get \"/\"))", "\"200 Hello\" : string"),
        ("(ask (http/->request :get \"/none\"))", "\"404 \" : string"),
        ("(ask (http/body (http/->request :post \"/length\") \"é!\"))", "\"200 3\" : string"),
        (
            "(ask (http/body (http/->request :post \"/echo\") (array (u8 0x41) (u8 0xff))))",
            "\"200 A\u{fffd}\" : string",
        ),
        ("(count (chars (ask (http/->request :get \"/stream\"))))", "8897 : s64"),
        (
            "((wrap-powered (fn [r] (http/response \"x\"))) (http/->request :get \"/\"))",
            "(http/->Response 200 {\"x-powered-by\" [\"Abel\"]} (http/text-body \"x\")) : Response",
        ),
        // Streams are read once.
        (
            "(match (stream) (tuple w r) (let [m (http/response r)]
            (spawn (do (write! w (bytes \"abc\")) (close! w)))
            [(str (http/body-string m)) (str (http/body-string m))]))",
            "[\"(ok \\\"abc\\\")\" \"(ok \\\"\\\")\"] : (Vec string)",
        ),
        (
            "(let [m (http/response \"abc\") r (http/body-reader m)] [(read! r) (read! r)])",
            "[(some (array 97 98 99)) (none)] : (Vec (Option (Array u8)))",
        ),
        // Nothing can make requests unless that is allowed.
        (
            "(http/get \"http://127.0.0.1:1/\")",
            "(err (wasi/HTTP-request-denied)) : (Result Response error-code)",
        ),
        ("(text-of (http/get \"no url\"))", "\"failed: (HTTP-request-URI-invalid)\" : string"),
    ]);
}

/// A server that knows a few paths. `/slow/...` answers once two requests are there.
fn server() -> SocketAddr {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let address = listener.local_addr().unwrap();
    let waiting = Arc::new(AtomicU32::new(0));
    std::thread::spawn(move || {
        for connection in listener.incoming() {
            let (mut connection, waiting) = (connection.unwrap(), waiting.clone());
            std::thread::spawn(move || {
                let mut reader = BufReader::new(connection.try_clone().unwrap());
                let (mut first, mut head, mut size) = (String::new(), Vec::new(), 0);
                reader.read_line(&mut first).unwrap();
                loop {
                    let mut line = String::new();
                    reader.read_line(&mut line).unwrap();
                    let line = line.trim().to_lowercase();
                    if line.is_empty() {
                        break;
                    }
                    if let Some(length) = line.strip_prefix("content-length: ") {
                        size = length.parse().unwrap();
                    }
                    head.push(line);
                }
                let path = first.split(' ').nth(1).unwrap().to_owned();
                let (length, body) = match &*path {
                    "/long" => (300_000, "0123456789".repeat(30_000)),
                    // It promises more than it sends.
                    "/broken" => (100, "part".to_owned()),
                    "/echo" => {
                        let mut body = vec![0; size];
                        reader.read_exact(&mut body).unwrap();
                        head.retain(|line| line.starts_with("x-") || line.starts_with("content"));
                        head.sort();
                        let text = format!(
                            "{} {} {}",
                            first.trim(),
                            head.join(" "),
                            String::from_utf8(body).unwrap()
                        );
                        (text.len(), text)
                    }
                    _ if path.starts_with("/slow/") => {
                        waiting.fetch_add(1, SeqCst);
                        for _ in 0..500 {
                            if waiting.load(SeqCst) >= 2 {
                                break;
                            }
                            std::thread::sleep(Duration::from_millis(10));
                        }
                        let text = match waiting.load(SeqCst) {
                            2.. => path[6..].to_owned(),
                            _ => "alone".to_owned(),
                        };
                        (text.len(), text)
                    }
                    _ => (0, String::new()),
                };
                let status = if body.is_empty() { "404 Not Found" } else { "200 OK" };
                let _ = write!(
                    connection,
                    "HTTP/1.1 {status}\r\nX-Two: 1\r\nX-Two: 2\r\nContent-Length: {length}\r\n\
                     Connection: close\r\n\r\n{body}"
                );
            });
        }
    });
    address
}

#[test]
fn a_session_makes_requests() {
    let address = server();
    let mut test = Test::new();
    test.0.host().grants.http = true;
    test.eval(APP);
    test.eval(&format!("(def url \"http://{address}\")"));
    test.check(&[
        ("(count (chars (text-of (http/get (str url \"/long\")))))", "300004 : s64"),
        ("(text-of (http/get (str url \"/none\")))", "\"404 \" : string"),
        (
            "(text-of (http/request (-> (http/->request :patch (str url \"/echo\")) (http/header \"X-A\" \"b\") (http/body \"text\"))))",
            "\"200 PATCH /echo HTTP/1.1 content-length: 4 x-a: b text\" : string",
        ),
        (
            "(text-of (http/post (str url \"/echo\") (array (u8 65))))",
            "\"200 POST /echo HTTP/1.1 content-length: 1 A\" : string",
        ),
        ("(match (http/head (str url \"/none\")) (ok r) (str (get (http/headers-of r) \"x-two\")) (err e) (str e))",
         "\"(some [\\\"1\\\" \\\"2\\\"])\" : string"),
        ("(text-of (http/put (str url \"/echo\") \"a\"))",
         "\"200 PUT /echo HTTP/1.1 content-length: 1 a\" : string"),
        ("(text-of (http/patch (str url \"/echo\") \"a\"))",
         "\"200 PATCH /echo HTTP/1.1 content-length: 1 a\" : string"),
        ("(string/starts-with? (text-of (http/delete (str url \"/echo\"))) \"200 DELETE /echo \")", "true : bool"),
        // A part of a body isn't taken for all of it.
        ("(string/starts-with? (text-of (http/get (str url \"/broken\"))) \"broken: \")", "true : bool"),
        ("(string/starts-with? (text-of (http/get \"http://127.0.0.1:1/\")) \"failed: \")", "true : bool"),
        // A response that nobody reads
        ("(do (http/get (str url \"/long\")) unit)", "unit : unit"),
        // Two at the same time
        ("(let [a (spawn (text-of (http/get (str url \"/slow/a\")))) b (spawn (text-of (http/get (str url \"/slow/b\"))))]
            [(join a) (join b)])", "[\"200 a\" \"200 b\"] : (Vec string)"),
    ]);
}

fn compile(text: &str) -> Result<Vec<u8>, String> {
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(Packages::wasi()));
    compiler.macros = Box::new(MacroHost::new().unwrap());
    let built =
        compiler.load_file("app.abel", text).and_then(|_| Packages::wasi().build(&compiler));
    built.map(|built| built.bytes).map_err(|errors| {
        errors.iter().map(|e| e.render(&compiler.sources, false)).collect::<String>()
    })
}

struct Served {
    status: u16,
    headers: Vec<String>,
    body: Vec<u8>,
}

/// Asks a service as an HTTP server does.
fn serve(program: &Program, request: http::request::Builder, body: &str) -> Result<Served, String> {
    let component = Component::new(program.engine(), program.bytes()).unwrap();
    let mut store = program.host.store();
    let instance = program.host.instantiate(&mut store, &component).unwrap();
    let service = Service::new(&mut store, &instance).unwrap();
    let body = Full::new(body.to_owned().into_bytes().into());
    let request = request.body(body).unwrap();
    let (request, sent) = Request::from_http(&mut Hooks, request);
    program.host.runtime.block_on(async {
        let done = store.run_concurrent(async |store| {
            let answer = async {
                let response = match service.handle(store, request).await.unwrap() {
                    Ok(response) => response,
                    Err(error) => return Err(format!("{error:?}")),
                };
                let response =
                    store.with(|store| response.into_http(store, async { Ok(()) })).unwrap();
                let (parts, body) = response.into_parts();
                let body = body.collect().await.map_err(|e| format!("{e:?}"))?;
                let headers = parts.headers.iter();
                Ok(Served {
                    status: parts.status.as_u16(),
                    headers: headers
                        .map(|(name, value)| format!("{name}: {}", value.to_str().unwrap()))
                        .collect(),
                    body: body.to_bytes().to_vec(),
                })
            };
            let (answer, _) = futures::join!(answer, sent);
            answer
        });
        done.await.unwrap()
    })
}

struct Hooks;

impl wasmtime_wasi_http::WasiHttpHooks for Hooks {}

#[test]
fn a_service_answers() {
    let address = server();
    let text = format!("{REQUIRE}\n{APP}\n(defn ^:http-handler app [request] (answer request))");
    let mut program = Program::new(&compile(&text).unwrap_or_else(|e| panic!("{e}"))).unwrap();
    program.host.grants.http = true;
    let ask = |method: &str, path: &str, body: &str| {
        let request = http::Request::builder()
            .method(method)
            .uri(format!("http://example.com:81{path}"))
            .header("X-Test", "yes")
            .header("x-upstream", format!("http://{address}"));
        serve(&program, request, body)
    };
    let text = |method: &str, path: &str, body: &str| {
        let found = ask(method, path, body).unwrap_or_else(|e| panic!("{path}: {e}"));
        format!("{} {}", found.status, String::from_utf8(found.body).unwrap())
    };
    let hello = ask("GET", "/", "").unwrap();
    assert_eq!((hello.status, &*hello.body), (200, &b"Hello"[..]));
    assert_eq!(hello.headers, ["content-type: text/plain", "content-length: 5"]);
    assert_eq!(text("GET", "/none", ""), "404 ");
    assert_eq!(
        text("PURGE", "/describe?a=%20", ""),
        "200 :purge :http example.com 81 /describe (some \"a=%20\") (some \"yes\")"
    );
    let long = "x".repeat(200_000);
    assert_eq!(text("POST", "/length", &long), "200 200000");
    assert_eq!(text("POST", "/echo", &long), format!("200 {long}"));
    let numbers: String = (1..=2000).rev().map(|n| format!("{n} ")).collect();
    assert_eq!(text("GET", "/stream", ""), format!("200 {numbers}"));
    assert_eq!(text("GET", "/both", ""), "200 200 a,200 b");
    assert_eq!(text("GET", "/proxy", ""), format!("200 {}", "0123456789".repeat(30_000)));
    let failure = |path: &str| ask("GET", path, "").err().unwrap();
    assert!(failure("/fail").contains("ResponseTimeout"), "{}", failure("/fail"));
    assert!(failure("/invalid").contains("a header is invalid"), "{}", failure("/invalid"));
    assert!(failure("/status").contains("the status is invalid"), "{}", failure("/status"));
}

#[test]
fn marked_handlers() {
    let hello = |text: &str| {
        let program = Program::new(&compile(text).unwrap_or_else(|e| panic!("{e}"))).unwrap();
        let request = http::Request::builder().uri("http://a/");
        String::from_utf8(serve(&program, request, "").unwrap().body).unwrap()
    };
    // Middleware returns a value, and nothing else has to be required.
    let wrapped = format!(
        "{REQUIRE}
         (defn wrap [handler text] (fn [r] (http/body (handler r) text)))
         (def ^:http-handler app (wrap (fn [^http/Request r] (http/response \"a\")) \"b\"))"
    );
    assert_eq!(hello(&wrapped), "b");
    let request = format!(
        "{REQUIRE} (defn ^:http-handler request [^http/Request r] (http/response (:uri r)))"
    );
    assert_eq!(hello(&request), "/");
    let errors = [
        ("(defn ^:http-handler app [] 1)", "marks a function with one parameter"),
        ("(defn ^:http-handler app [r] 1)", "`s64` doesn't implement `Answer`"),
        ("(defn ^:http-handler app [r] (http/response 1))", "`s64` doesn't implement `Content`"),
        (
            "(defn ^:http-handler app [r] (http/response (array 1)))",
            "`(Array s64)` doesn't implement `Content`",
        ),
        (
            "(defn ^:http-handler a [r] (http/response \"\"))
             (defn ^:http-handler b [r] (http/response \"\"))",
            "can only have one `^:http-handler`",
        ),
    ];
    for (text, expected) in errors {
        let found = compile(&format!("{REQUIRE}\n{text}")).err().unwrap_or_default();
        assert!(found.contains(expected), "{text}: {found}");
    }
}

/// The size of a small service. Section 10 of the design has the target.
#[test]
fn a_small_service_is_small() {
    let text = "(ns hello (:require [abel.http :as http]))
                (defn ^:http-handler app [request] (http/response \"Hello\"))";
    let size = compile(text).unwrap().len();
    assert!(size < 82_000, "{size} bytes");
}

/// What was offered to WASI is still offered when tasks are cancelled, until WASI has it or
/// lets go of it.
#[test]
fn what_requests_offer_outlives_cancelling() {
    for form in [
        "(str (http/get \"http://127.0.0.1:1/\"))",
        "(str (http/post \"http://127.0.0.1:1/\" \"text\"))",
    ] {
        for allowed in [false, true] {
            let mut test = Test::new();
            test.0.host().grants.http = allowed;
            let expected = if allowed { "connection-refused" } else { "HTTP-request-denied" };
            assert_eq!(test.eval(form), format!("\"(err ({expected}))\" : string"));
            test.0.cancel_tasks();
            test.0.check_memory().unwrap();
            test.0.run_tasks(&false.into());
            assert!(!test.0.has_tasks(), "{form}");
            assert!(test.0.take_task_failures().is_empty());
            test.0.check_memory().unwrap();
        }
    }
}
