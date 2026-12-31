//! `abel.net`, in a session and in a component, with real sockets of this computer.

use abel_compiler::{Compiler, NoLoader};
use abel_session::{MacroHost, Program, Session};
use abel_syntax::read_all;
use abel_wit::Packages;
use wasmtime::component::Val;

const REQUIRE: &str = "
(ns user (:require [abel.net :as net] [abel.time :as time] [\"wasi:sockets/types\" :as wasi]))

(defn echo ^(~> unit) [^net/Connection c]
  (match (net/receive c)
    (ok (some all)) (match (net/send c all) (ok _) (recur c) (err _) unit)
    _ unit))

(defn everything ^(~> string) [^net/Connection c ^(Array u8) all]
  (match (net/receive c)
    (ok (some more)) (recur c (concat all more))
    (ok (none)) (or-else (bytes->string all) \"?\")
    (err reason) (str reason)))

(defrecord Greeting [^string name])
(extend net/Content Greeting (as-bytes [greeting] (bytes (str \"hi \" (:name greeting)))))

(defn port-of ^u16 [^net/Server server]
  (match (net/local-address server) (ok address) (net/port address) (err _) 0))

(defn send-all [^net/Connection c content] (? (net/send c content)) (net/finish c))

;; Sends in one task and receives in another.
(defn talk ^(~> string) [^u16 port content]
  (match (net/connect \"127.0.0.1\" port)
    (ok c)
      (par [sent (send-all c content)
            all (everything c (array))]
        (match sent (ok _) all (err reason) (str reason)))
    (err reason) (str reason)))

;; Calls a function with the port of a server, which is cancelled after that.
(defn with-server ^(~> string) [^(Fn [net/Connection] (~> unit)) handler ^(Fn [u16] (~> string)) f]
  (match (net/listen \"127.0.0.1\" 0)
    (ok server)
      (let [port (port-of server)
            serving (spawn (net/serve server handler))
            result (f port)]
        (cancel serving)
        (try-join serving)
        result)
    (err reason) (str reason)))
";

/// Pairs of an expression, which gives a string, and what that is.
const CASES: &[(&str, &str)] = &[
    (
        "(with-server echo (fn [port] (par [a (talk port \"one\") b (talk port \"\") c (talk port (bytes \"three\"))]
           (str a \",\" b \",\" c))))",
        "one,,three",
    ),
    // More than any system keeps for a connection, so both sides must read and write.
    (
        "(let [large (chars->string (loop [i 0 all (array)] (if (= i 3000000) all (recur (inc i) (conj all \\a)))))]
           (with-server echo (fn [port] (str (= (talk port large) large)))))",
        "true",
    ),
    // What was sent just before a connection ends arrives.
    (
        "(with-server (fn [c] (net/send c \"bye\") unit) (fn [port] (talk port \"\")))",
        "bye",
    ),
    // A server that is cancelled closes its connections and stops listening.
    (
        "(let [ports (atom (u16 0))
               clients (atom [])]
           (with-server
             (fn [c] (match (net/receive c) _ (await-nothing)))
             (fn [port]
               (reset! ports port)
               (match (net/connect \"127.0.0.1\" port)
                 (ok c) (do (net/send c \"x\") (swap! clients conj c) (time/sleep (time/ms 20)) \"\")
                 (err reason) (str reason))))
           (str (everything (nth @clients 0) (array)) (talk @ports \"\")))",
        "(connection-refused)",
    ),
    // A task that is cancelled closes its connection, which the server notices.
    (
        "(let [log (atom \"\")]
           (with-server
             (fn [c] (loop [] (match (net/receive c) (ok (some _)) (recur) other (do (swap! log str other) unit))))
             (fn [port]
               (let [client (spawn (match (net/connect \"127.0.0.1\" port)
                                     (ok c) (do (net/send c \"x\") (await-nothing) (net/finish c) unit)
                                     (err _) unit))]
                 (time/sleep (time/ms 50))
                 (cancel client)
                 (try-join client)
                 (loop [i 0] (when (and (= @log \"\") (< i 200)) (time/sleep (time/ms 5)) (recur (inc i))))
                 @log))))",
        "(ok (none))",
    ),
    // One connection at a time, without `serve`
    (
        "(match (net/listen \"127.0.0.1\" 0)
           (ok server)
             (let [port (match (net/local-address server) (ok address) (net/port address) (err _) 0)
                   client (spawn (talk port (->Greeting \"you\")))]
               (match (net/accept server)
                 (some c)
                   (let [text (everything c (array))
                         same (= (net/local-address server) (net/local-address c))
                         host (match (net/remote-address c)
                                (ok (wasi/ip-socket-address.ipv4 found)) (str (:address found))
                                other (str other))
                         sent (net/send c \"there\")
                         finished (net/finish c)]
                     (str text same host sent finished (net/finish c) (net/receive c) (net/send c \"!\") (join client)))
                 (none) \"none\"))
           (err reason) (str reason))",
        "hi youtrue(tuple 127 0 0 1)(ok unit)(ok unit)(ok unit)(ok (none))(err (connection-broken))there",
    ),
    // UDP
    (
        "(match (net/open-udp \"127.0.0.1\" 0)
           (ok a)
             (match (net/open-udp \"127.0.0.1\" 0)
               (ok b)
                 (let [answer (spawn (match (net/receive-from b)
                                       (ok (tuple text from)) (net/send-to b (concat text (bytes \"!\")) from)
                                       (err reason) (err reason)))
                       to (net/local-address b)]
                   (match to
                     (ok address)
                       (let [sent (net/send-to a \"hello\" address)]
                         (match (net/receive-from a)
                           (ok (tuple text from)) (str sent (join answer) (bytes->string text) (= to (ok from)))
                           (err reason) (str reason)))
                     (err reason) (str reason)))
               (err reason) (str reason))
           (err reason) (str reason))",
        "(ok unit)(ok unit)(some \"hello!\")true",
    ),
    // Waiting for a message can be cancelled.
    (
        "(match (net/open-udp \"127.0.0.1\" 0)
           (ok a) (select [_ (net/receive-from a)] \"message\" [_ (time/sleep (time/ms 5))] \"timeout\")
           (err reason) (str reason))",
        "timeout",
    ),
    // Names and addresses
    (
        "(match (net/lookup \"localhost\") (ok all) (str (> (count all) 0)) (err reason) (str reason))",
        "true",
    ),
    (
        "(match (net/address \"127.0.0.1\" 80) (ok a) (str (net/address->string a) (net/port a)) (err reason) (str reason))",
        "127.0.0.1:8080",
    ),
    (
        "(match (net/address \"2001:db8::ff\" 443) (ok a) (net/address->string a) (err reason) (str reason))",
        "[2001:db8:0:0:0:0:0:ff]:443",
    ),
    (
        "(str (net/lookup \"not a name\"))",
        "(err (invalid-argument))",
    ),
];

/// Waits until the task is cancelled.
const NEVER: &str = "
(defn await-nothing ^(~> unit) [] (time/sleep (time/minutes 60)))
";

fn session(net: bool) -> impl FnMut(&str) -> String {
    let options =
        abel_compiler::emit::Options { checked: true, fault: None, names: false, naive: false };
    let mut session = Session::with_options(Box::new(NoLoader), Packages::wasi(), options).unwrap();
    session.host().grants.net = net;
    let mut eval = move |text: &str| {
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
    };
    eval(&format!("{REQUIRE}{NEVER}"));
    eval
}

#[test]
fn a_session_uses_sockets() {
    let mut eval = session(true);
    for (text, expected) in CASES {
        // Checked code is slow.
        let text = &text.replace("3000000", "300000");
        assert_eq!(eval(text), format!("{expected:?} : string"), "{text}");
    }
    assert_eq!(
        eval("(defn own [socket] (net/local-address socket))"),
        "own : (Fn [a] (Result ip-socket-address error-code)), where a implements `Socket`"
    );
    assert_eq!(
        eval("(defn answer [^net/UdpSocket socket] (net/receive-from socket))"),
        "answer : (Fn [UdpSocket] (~> (Result (Tuple (Array u8) ip-socket-address) error-code)))"
    );
    // A connection can be kept for later.
    eval(
        "(def server (nth (match (net/listen \"127.0.0.1\" 0) (ok server) [server] (err _) []) 0))",
    );
    eval("(def port (match (net/local-address server) (ok a) (net/port a) (err _) 0))");
    eval("(def client (nth (match (net/connect \"127.0.0.1\" port) (ok c) [c] (err _) []) 0))");
    assert_eq!(eval("(net/send client \"hi\")"), "(ok unit) : (Result unit error-code)");
    eval("(def there (match (net/accept server) (some c) c (none) client))");
    assert_eq!(eval("(net/finish client)"), "(ok unit) : (Result unit error-code)");
    assert_eq!(eval("(everything there (array))"), "\"hi\" : string");
}

#[test]
fn a_component_uses_sockets() {
    let cases = CASES
        .iter()
        .enumerate()
        .map(|(i, (text, _))| format!("(defn ^:export case{i} ^(~> string) [] {text})\n"));
    let text = format!("{REQUIRE}{NEVER}{}", cases.collect::<String>());
    let packages = Packages::wasi();
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(packages.clone()));
    compiler.macros = Box::new(MacroHost::new().unwrap());
    let built = compiler.load_file("app.abel", &text).and_then(|_| packages.build(&compiler));
    let built = built.unwrap_or_else(|errors| {
        panic!("{}", errors.iter().map(|e| e.render(&compiler.sources, false)).collect::<String>())
    });
    let mut program = Program::new(&built.bytes).unwrap();
    program.host.grants.net = true;
    for (index, (text, expected)) in CASES.iter().enumerate() {
        match program.invoke(&format!("case{index}"), &[], None) {
            Ok(Some(Val::String(found))) => assert_eq!(found, *expected, "{text}"),
            Ok(other) => panic!("{text}: {other:?}"),
            Err(error) => panic!("{text}: {}", error.render(&compiler.sources, false)),
        }
    }
}
