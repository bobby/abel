//! Command-line programs, whose streams can be slow, closed or both.

use abel_compiler::{Compiler, NoLoader};
use abel_session::standard::Input;
use abel_session::{Error, MacroHost, Program, Session};
use abel_syntax::read_all;
use abel_wit::Packages;
use std::io::{Cursor, Write};
use std::pin::Pin;
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll};
use std::time::Duration;
use tokio::io::{AsyncRead, AsyncWrite, ReadBuf};
use wasmtime::component::{Component, Val};
use wasmtime_wasi::cli::{IsTerminal, StdinStream, StdoutStream};

/// How a stream treats the program.
#[derive(Clone, Copy, PartialEq)]
enum Pace {
    Quick,
    /// A few bytes at a time, and each time only after a while.
    Slow,
    /// Enough for long output.
    Steady,
    Never,
    Closed,
}

struct Stream {
    pace: Pace,
    bytes: Arc<Mutex<Vec<u8>>>,
    pause: Option<Pin<Box<tokio::time::Sleep>>>,
    is_held: Arc<AtomicBool>,
}

#[derive(Clone)]
struct Standard {
    pace: Pace,
    bytes: Arc<Mutex<Vec<u8>>>,
    /// Whether a steady stream waits until this changes.
    is_held: Arc<AtomicBool>,
}

impl Standard {
    fn new(pace: Pace, bytes: &str) -> Self {
        Self { pace, bytes: Arc::new(Mutex::new(bytes.into())), is_held: Arc::default() }
    }

    fn text(&self) -> String {
        String::from_utf8(self.bytes.lock().unwrap().clone()).unwrap()
    }

    fn stream(&self) -> Stream {
        let (bytes, is_held) = (self.bytes.clone(), self.is_held.clone());
        Stream { pace: self.pace, bytes, pause: None, is_held }
    }
}

impl Stream {
    /// How many bytes can be used now.
    fn poll(&mut self, cx: &mut Context<'_>) -> Poll<usize> {
        match self.pace {
            Pace::Quick => Poll::Ready(usize::MAX),
            Pace::Closed => Poll::Ready(0),
            Pace::Never => Poll::Pending,
            Pace::Slow | Pace::Steady => {
                let new = || Box::pin(tokio::time::sleep(Duration::from_micros(300)));
                let pause = self.pause.get_or_insert_with(new);
                std::task::ready!(pause.as_mut().poll(cx));
                self.pause = None;
                if self.is_held.load(SeqCst) {
                    return self.poll(cx);
                }
                Poll::Ready(if self.pace == Pace::Slow { 3 } else { 1000 })
            }
        }
    }
}

impl AsyncWrite for Stream {
    fn poll_write(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        bytes: &[u8],
    ) -> Poll<std::io::Result<usize>> {
        let count = std::task::ready!(self.poll(cx)).min(bytes.len());
        self.bytes.lock().unwrap().extend(&bytes[..count]);
        Poll::Ready(Ok(count))
    }

    fn poll_flush(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<std::io::Result<()>> {
        Poll::Ready(Ok(()))
    }

    fn poll_shutdown(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<std::io::Result<()>> {
        Poll::Ready(Ok(()))
    }
}

impl AsyncRead for Stream {
    fn poll_read(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        to: &mut ReadBuf<'_>,
    ) -> Poll<std::io::Result<()>> {
        let count = std::task::ready!(self.poll(cx)).min(to.remaining());
        let mut bytes = self.bytes.lock().unwrap();
        let count = count.min(bytes.len());
        to.put_slice(&bytes.drain(..count).collect::<Vec<_>>());
        Poll::Ready(Ok(()))
    }
}

impl IsTerminal for Standard {
    fn is_terminal(&self) -> bool {
        false
    }
}

impl StdoutStream for Standard {
    fn async_stream(&self) -> Box<dyn AsyncWrite + Send + Sync> {
        Box::new(self.stream())
    }
}

impl StdinStream for Standard {
    fn async_stream(&self) -> Box<dyn AsyncRead + Send + Sync> {
        Box::new(self.stream())
    }
}

fn compile(text: &str) -> Result<Compiler, String> {
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(Packages::wasi()));
    compiler.macros = Box::new(MacroHost::new().unwrap());
    match compiler.load_file("app.abel", text) {
        Ok(_) => Ok(compiler),
        Err(errors) => {
            Err(errors.iter().map(|e| e.render(&compiler.sources, false)).collect::<String>())
        }
    }
}

struct App {
    program: Program,
    output: Standard,
    error: Standard,
}

impl App {
    fn new(text: &str, output: Pace, (pace, input): (Pace, &str)) -> Self {
        let compiler = compile(text).unwrap_or_else(|e| panic!("{e}"));
        let built = Packages::wasi().build(&compiler);
        let built = built.unwrap_or_else(|e| panic!("{e:?}"));
        let mut program = Program::new(&built.bytes).unwrap();
        let (output, error) = (Standard::new(output, ""), Standard::new(output, ""));
        let streams = (output.clone(), error.clone(), Standard::new(pace, input));
        let grants = &mut program.host.grants;
        grants.args = ["app", "Ada", "Bo"].map(str::to_owned).into();
        grants.env = vec![("HOME".into(), "/home".into()), ("A".into(), "é".into())];
        grants.change = Some(Box::new(move |builder| {
            let (output, error, input) = streams.clone();
            builder.stdout(output).stderr(error).stdin(input);
        }));
        Self { program, output, error }
    }

    fn call(&self, name: &str) -> String {
        match self.program.invoke(name, &[], None) {
            Ok(Some(Val::String(text))) => text,
            Ok(value) => format!("{value:?}"),
            Err(Error::Exit(status)) => format!("exit {status}"),
            Err(error) => error.render(&Default::default(), false),
        }
    }
}

const NONE: (Pace, &str) = (Pace::Quick, "");

#[test]
fn blocking_output_waits_for_the_host() {
    let text = "
        (defn ^:main start []
          (println \"one\" 2 [\"three\"])
          (eprintln \"problem\")
          (print \"no end\")
          (print)
          (println)
          (prn \"q\" \\c (some 1.5)))";
    for pace in [Pace::Quick, Pace::Slow] {
        let app = App::new(text, pace, NONE);
        assert_eq!(app.program.main(None).unwrap(), 0);
        assert_eq!(app.output.text(), "one 2 [\"three\"]\nno end\n\"q\" \\c (some 1.5)\n");
        assert_eq!(app.error.text(), "problem\n");
    }
    // Nobody reads it.
    let app = App::new(text, Pace::Closed, NONE);
    assert_eq!(app.program.main(None).unwrap(), 0);
    assert_eq!(app.output.text(), "");
}

/// Whatever starts first, each call's text stays together.
#[test]
fn tasks_print_without_mixing() {
    let text = "
        (ns user (:require [abel.time :as time]))
        (defn say ^(~> unit) [^string name ^s64 times]
          (when (> times 0)
            (println name times \"abcdefgh\")
            (time/sleep (time/ms 1))
            (recur name (dec times))))
        (defn ^:export talk ^(~> unit) []
          (with-scope
            (let [a (spawn (say \"a\" 6)) b (spawn (say \"b\" 6)) c (spawn (say \"c\" 6))]
              (join a) (join b) (join c)))
          (flush))
        (defn ^:export left ^(~> unit) []
          (with-scope
            (spawn (say \"x\" 9))
            (spawn (say \"y\" 9))
            unit)
          (println \"after\")
          (flush))";
    for pace in [Pace::Quick, Pace::Slow] {
        let app = App::new(text, pace, NONE);
        app.call("talk");
        let output = app.output.text();
        let lines: Vec<_> = output.lines().collect();
        for name in ["a", "b", "c"] {
            let own: Vec<_> = lines.iter().filter(|l| l.starts_with(name)).copied().collect();
            let expected: Vec<_> = (1..=6).rev().map(|n| format!("{name} {n} abcdefgh")).collect();
            assert_eq!(own, expected, "{output}");
        }
        assert_eq!(lines.len(), 18, "{output}");
        // What cancelled tasks have printed still comes.
        let app = App::new(text, pace, NONE);
        app.call("left");
        assert_eq!(app.output.text(), "x 9 abcdefgh\ny 9 abcdefgh\nafter\n");
    }
}

#[test]
fn slow_output_stops_nothing_until_there_is_much() {
    let text = "
        (ns user (:require [abel.time :as time] [abel.string :as string]))
        (defn ^:export talk ^(~> string) []
          (println \"one\")
          (atomic (println \"two\"))
          (time/sleep (time/ms 1))
          (println \"three\")
          \"done\")
        (def line (string/join \"\" (repeat 1000 \"0123456789\")))
        (defn lines ^unit [^s64 n] (when (> n 0) (println n line) (recur (dec n))))
        (defn ^:export much ^(~> string) [] (lines 30) \"done\")
        (defn ^:main start [] (lines 30))";
    for pace in [Pace::Never, Pace::Closed] {
        let app = App::new(text, pace, NONE);
        assert_eq!(app.call("talk"), "done");
        assert_eq!(app.output.text(), "");
    }
    let app = App::new(text, Pace::Steady, NONE);
    assert_eq!(app.call("much"), "done");
    // A program ends only after all of it.
    let app = App::new(text, Pace::Steady, NONE);
    assert_eq!(app.program.main(None).unwrap(), 0);
    let line = "0123456789".repeat(1000);
    let expected: String = (1..=30).rev().map(|n| format!("{n} {line}\n")).collect();
    assert!(app.output.text() == expected);
}

/// An export that isn't async can't wait, and nothing goes on after it.
#[test]
fn exports_that_cannot_wait() {
    let text = "
        (ns user (:require [abel.string :as string]))
        (def line (string/join \"\" (repeat 3000 \"0123456789\")))
        (defn ^:export talk ^unit [^s64 n] (println n line))
        (defn ^:export little ^unit [] (println \"little\") (flush))
        (defn ^:export later ^(~> unit) [] (println \"later\") (flush))";
    let app = App::new(text, Pace::Steady, NONE);
    let host = &app.program.host;
    let mut store = host.store();
    let component = Component::new(app.program.engine(), app.program.bytes()).unwrap();
    let instance = host.instantiate(&mut store, &component).unwrap();
    let find = |store: &mut _, name: &str| instance.get_func(store, name).unwrap();
    let talk = find(&mut store, "talk");
    app.output.is_held.store(true, SeqCst);
    // The host has the first. There is room for the next two, but not for the others.
    for n in 1..=5 {
        let args = [Val::S64(n)];
        host.runtime.block_on(async { talk.call_async(&mut store, &args, &mut []).await }).unwrap();
    }
    app.output.is_held.store(false, SeqCst);
    let little = find(&mut store, "little");
    host.runtime.block_on(async { little.call_async(&mut store, &[], &mut []).await }).unwrap();
    let later = find(&mut store, "later");
    host.runtime.block_on(async { later.call_async(&mut store, &[], &mut []).await }).unwrap();
    let line = "0123456789".repeat(3000);
    let output = app.output.text();
    let short = output.replace(&line, "...");
    assert_eq!(short, "1 ...\n2 ...\n3 ...\n[60006 bytes of output were lost]\nlittle\nlater\n");
}

#[test]
fn input_is_read_by_lines() {
    let text = "
        (ns user (:require [abel.time :as time]))
        (defn lines ^(~> (Vec string)) [^(Vec string) found]
          (match (read-line)
            (some line) (recur (conj found line))
            (none) found))
        (defn ^:export all ^(~> string) [] (pr-str (lines [])))
        (defn ^:export shared ^(~> string) []
          (with-scope
            (let [a (spawn (lines [])) b (spawn (lines [])) c (spawn (lines []))]
              (str (+ (count (join a)) (+ (count (join b)) (count (join c))))))))
        ;; A cancelled read loses nothing.
        (defn ^:export cancelled ^(~> string) []
          (with-scope (spawn (read-line)) unit)
          (pr-str (lines [])))
        ;; Others go on while one waits.
        (defn ^:export patient ^(~> string) []
          (select
            [_ (read-line)] \"a line\"
            [_ (time/sleep (time/ms 5))] \"slept\"))";
    let long = "x".repeat(10_000);
    let input = format!("one\r\n\ntwo é\n{long}\nlast");
    let expected = format!("[\"one\" \"\" \"two é\" \"{long}\" \"last\"]");
    let short = "one\r\n\ntwo é\nlast\n";
    for pace in [Pace::Quick, Pace::Slow] {
        let input = if pace == Pace::Quick { &input } else { short };
        let expected = match pace {
            Pace::Quick => &*expected,
            _ => "[\"one\" \"\" \"two é\" \"last\"]",
        };
        let app = App::new(text, Pace::Quick, (pace, input));
        assert_eq!(app.call("all"), expected);
        let app = App::new(text, Pace::Quick, (pace, input));
        let count = expected.matches("\" \"").count() + 1;
        assert_eq!(app.call("shared"), count.to_string());
    }
    let app = App::new(text, Pace::Quick, (Pace::Slow, short));
    assert_eq!(app.call("cancelled"), "[\"one\" \"\" \"two é\" \"last\"]");
    let app = App::new(text, Pace::Quick, (Pace::Closed, ""));
    assert_eq!(app.call("all"), "[]");
    let app = App::new(text, Pace::Quick, (Pace::Never, ""));
    assert_eq!(app.call("patient"), "slept");
}

#[test]
fn main_functions() {
    let run = |text: &str| {
        let app = App::new(text, Pace::Quick, NONE);
        let status = app.program.main(None).unwrap();
        (status, app.output.text(), app.error.text())
    };
    let result = |status, output: &str, error: &str| (status, output.to_owned(), error.to_owned());
    assert_eq!(
        run("(defn ^:main start [args] (prn args (count args)))"),
        result(0, "(array \"Ada\" \"Bo\") 2\n", "")
    );
    assert_eq!(run("(defn ^:main start ^(Result s64 string) [] (ok 1))"), result(0, "", ""));
    assert_eq!(
        run("(defn ^:main start ^(~> (Result unit (Vec string))) [_] (err [\"bad\"]))"),
        result(1, "", "[\"bad\"]\n")
    );
    assert_eq!(
        run("(ns user (:require [abel.cli :as cli]))
             (defn ^:main start [args]
               (when (= (nth args 0) \"Ada\") (println \"bye\") (cli/exit 7))
               (println \"never\"))"),
        result(7, "bye\n", "")
    );
    assert_eq!(
        run("(ns user (:require [abel.cli :as cli]))
             (defn ^:main start []
               (prn (cli/env \"A\") (cli/env \"B\") (count (cli/env)) (cli/arguments)))"),
        result(0, "(some \"é\") (none) 2 (array \"Ada\" \"Bo\")\n", "")
    );
}

/// What is computed before imports can be called can hold functions that call them.
#[test]
fn values_with_functions_that_print() {
    let before = "(ns user (:require [abel.time :as time]))
(defn show ^s64 [^s64 n] (println n) n)
(defn late ^(~> s64) [^s64 n] (time/sleep (time/ms 1)) (show n))
(defprotocol Shape (area ^s64 [self]) (draw ^s64 [self]))
(defrecord Square [^s64 side] Shape (area [self] (* (:side self) (:side self))) (draw [self] (show (:side self))))
(defn wrap [f] (fn [^s64 n] (+ 1 (f n))))
(defn run ^s64 [^(Fn [s64] s64) f] (f 7))
(def ^(Atom (Fn [] s64)) hook (atom (fn [] 1)))
";
    let fine = [
        ("(def x [show inc])", "((nth x 0) 3)", "3\n"),
        ("(def x {\"a\" late})", "((or-else (get x \"a\") late) 4)", "4\n"),
        ("(def x (-> late wrap wrap))", "(println (x 1))", "1\n3\n"),
        ("(def x (comp show inc))", "(x 1)", "2\n"),
        ("(def x (map (fn [^s64 n] (fn [] (show n))) [1 2]))", "((nth x 1))", "2\n"),
        (
            "(def ^Shape x (->Square 5))\n(def size (area x))",
            "(do (draw x) (println size))",
            "5\n25\n",
        ),
        ("(def ^:dynamic x show)", "(binding [x inc] (println (x 1)))", "2\n"),
        ("(def x time/mark)", "(let [_ (x)] (println \"now\"))", "now\n"),
        ("(def x (let [f (fn [] (show 1))] (reset! hook f) 2))", "(println x (@hook))", "1\n2 1\n"),
    ];
    for (definition, body, expected) in fine {
        let text = format!("{before}{definition}\n(defn ^:main start [] {body} unit)");
        let app = App::new(&text, Pace::Quick, NONE);
        assert_eq!(app.program.main(None).unwrap(), 0, "{definition}");
        assert_eq!(app.output.text(), expected, "{definition}");
    }
    let wrong = [
        "(def x (run show))",
        "(def x (run (wrap show)))",
        "(def x (into [] (map show [1 2])))",
        "(def x (let [f (fn [] (show 1))] (f)))",
        "(def ^Shape s (->Square 5))\n(def x (draw s))",
        "(def handlers [show])\n(def x ((nth handlers 0) 1))",
        "(def x (let [a (atom show)] (@a 1)))",
        "(defn g [] (defer (show 1)) 2)\n(def x (g))",
        "(def ^:dynamic d show)\n(def x (binding [d (wrap show)] (d 1)))",
        "(def x (reduce (fn [^s64 a ^s64 b] (+ a (show b))) 0 [1 2]))",
    ];
    for definition in wrong {
        let error = compile(&format!("{before}{definition}")).err().unwrap_or_default();
        assert!(error.contains("the value of `x` can't print"), "{definition}: {error}");
    }
}

#[test]
fn mistakes() {
    let errors = [
        ("(defn ^:main start [a b] unit)", "marks a function with at most one parameter"),
        ("(def ^:main start 1)", "marks a function with at most one parameter"),
        ("(defn ^:main a [])\n(defn ^:main b [])", "can only have one `^:main`"),
        ("(defn ^:main start [] 5)", "`s64` doesn't implement `MainResult`"),
        ("(def x (do (println \"a\") 1))", "the value of `x` can't print"),
        ("(def x (or-else (read-line) \"\"))", "the value of `x` can't read standard input"),
        ("(defmacro m [a] (println \"a\") (ok a))", "the macro `m` can't print"),
        ("(defn f [] (atomic (read-line)))", "suspend"),
        ("(defn ^:export f ^string [] (or-else (read-line) \"\"))", "suspend"),
        ("(defn ^{:export \"wasi:cli/run#walk\"} f [] unit)", "has no function `walk`"),
    ];
    for (text, expected) in errors {
        let found = compile(text).err().unwrap_or_default();
        assert!(found.contains(expected), "{text}: {found}");
    }
    let wit = "package a:b; world w { export f: func(); }";
    let packages = Packages::parse(wit, Some("w")).unwrap();
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(packages.clone()));
    compiler.load_file("a", "(defn g [] (println 1))\n(defn ^:export f [] (g))").unwrap();
    let errors = packages.build(&compiler).err().unwrap();
    let found: String = errors.iter().map(|e| e.render(&compiler.sources, false)).collect();
    assert!(found.contains("the world `w` doesn't import `wasi:cli/stdout@0.3.0"), "{found}");
    assert!(found.contains("a:1:7"), "{found}");
}

#[derive(Clone, Default)]
struct Shared(Arc<Mutex<Vec<u8>>>);

impl Write for Shared {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0.lock().unwrap().write(bytes)
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

#[test]
fn sessions_print_and_read() {
    let mut session = Session::new(Box::new(NoLoader), Packages::wasi()).unwrap();
    let (output, error) = (Shared::default(), Shared::default());
    let streams = session.streams();
    streams.output = Box::new(output.clone());
    streams.error = Box::new(error.clone());
    streams.input = Input::Other(Box::new(Cursor::new("one\ntwo\nthree")));
    session.host().grants.env = vec![("A".into(), "b".into())];
    let mut eval = |text: &str| {
        let file = session.compiler.sources.add("test", text);
        let mut last = String::new();
        for form in read_all(file, text).unwrap() {
            last = match session.eval(&form) {
                Ok(found) => found.typed(),
                Err(e) => e.render(&session.compiler.sources, false),
            };
            session.check_memory().unwrap_or_else(|e| panic!("{text}: {e}"));
        }
        let printed = std::mem::take(&mut *output.0.lock().unwrap());
        (String::from_utf8(printed).unwrap(), last)
    };
    let both = |printed: &str, value: &str| (printed.to_owned(), value.to_owned());
    assert_eq!(eval("(println \"a\" 1)"), both("a 1\n", "unit : unit"));
    assert_eq!(eval("(println \"a\") (flush) (prn \"b\")"), both("a\n\"b\"\n", "unit : unit"));
    assert_eq!(eval("(map println [1 2])").0, "1\n2\n");
    assert_eq!(eval("(atomic (println 1) 2)"), both("1\n", "2 : s64"));
    assert_eq!(eval("(read-line)"), both("", "(some \"one\") : (Option string)"));
    assert_eq!(eval("(def x (do (println \"in\") (read-line)))").0, "in\n");
    assert_eq!(
        eval("[x (read-line) (read-line)]").1,
        "[(some \"two\") (some \"three\") (none)] : (Vec (Option string))"
    );
    assert!(eval("(do (println \"before\") (nth [1] 5))").1.contains("out of range"));
    assert_eq!(eval("(println \"still\")").0, "still\n");
    assert_eq!(
        eval("(defn ^:main start [^(Array string) args] (println args))").1,
        "start : (Fn [(Array string)] unit)"
    );
    assert_eq!(eval("(start (array \"x\"))").0, "(array \"x\")\n");
    assert_eq!(
        eval("(ns user (:require [abel.cli :as cli]))\n(cli/env \"A\")").1,
        "(some \"b\") : (Option string)"
    );
    assert_eq!(eval("(cli/finish unit)").1, "(ok unit) : (Result unit unit)");
    let ended = eval("(cli/exit 3)").1;
    assert!(ended.contains("the program asked to end with status 3"), "{ended}");
    assert_eq!(eval("(eprintln \"e\") 1"), both("", "1 : s64"));
    assert_eq!(&*error.0.lock().unwrap(), b"e\n");
}
