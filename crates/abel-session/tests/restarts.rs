//! What a session keeps when one of its components fails.

use abel_session::Restart;
use abel_session::wasi::Wasi;
use abel_wit::Packages;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::mpsc::Sender;
use std::sync::{Arc, Mutex};
use std::time::Duration;
use wasmtime::StoreContextMut;
use wasmtime::component::StreamReader;

mod again;

use again::Again;

const WIT: &str = "package demo:parts;
interface one { next: func() -> u32; crash: func(); spin: func(); }
interface two { next: func() -> u32; crash: func(); spin: func(); }
interface host { next: func() -> u32; crash: func(); slow: async func(text: string) -> string;
  numbers: func() -> stream<u8>; }
interface nowhere { next: func() -> u32; later: async func(); }
interface busy { block: func(); take: async func(data: stream<u8>) -> u32; }
interface wrong { next: func() -> u32; }";

/// A component that counts, and can fail in two ways.
fn counter(name: &str) -> Vec<u8> {
    let text = format!(
        r#"(component
  (core module $code
    (global $count (mut i32) (i32.const 0))
    (func (export "next") (result i32)
      (global.set $count (i32.add (global.get $count) (i32.const 1)))
      (global.get $count))
    (func (export "crash") unreachable)
    (func (export "spin") (loop (br 0))))
  (core instance $code (instantiate $code))
  (func $next (result u32) (canon lift (core func $code "next")))
  (func $crash (canon lift (core func $code "crash")))
  (func $spin (canon lift (core func $code "spin")))
  (instance $all
    (export "next" (func $next)) (export "crash" (func $crash)) (export "spin" (func $spin)))
  (export "demo:parts/{name}" (instance $all)))"#
    );
    wat::parse_str(text).unwrap()
}

/// A component whose async function never starts once it has said that it is busy.
fn busy() -> Vec<u8> {
    let text = r#"(component
  (type $bytes (stream u8))
  (core func $busy (canon backpressure.inc))
  (core module $code
    (import "" "busy" (func $busy))
    (func (export "block") (call $busy))
    (func (export "take") (param i32) (result i32) (i32.const 5)))
  (core instance $code (instantiate $code (with "" (instance (export "busy" (func $busy))))))
  (func $block (canon lift (core func $code "block")))
  (func $take async (param "data" $bytes) (result u32) (canon lift (core func $code "take")))
  (instance $all (export "block" (func $block)) (export "take" (func $take)))
  (export "demo:parts/busy" (instance $all)))"#;
    wat::parse_str(text).unwrap()
}

/// A component where `next` has another type than the WIT says.
fn wrong() -> Vec<u8> {
    let text = r#"(component
  (core module $code (func (export "next") (result i64) (i64.const 1)))
  (core instance $code (instantiate $code))
  (func $next (result u64) (canon lift (core func $code "next")))
  (instance $all (export "next" (func $next)))
  (export "demo:parts/wrong" (instance $all)))"#;
    wat::parse_str(text).unwrap()
}

fn session() -> Again {
    let packages = Packages::parse(WIT, None).unwrap();
    let mut session = Again::new(packages);
    session.host().add("one", &counter("one")).unwrap();
    session.host().add("two", &counter("two")).unwrap();
    session.host().add("busy", &busy()).unwrap();
    session.host().add("wrong", &wrong()).unwrap();
    let mut host = session.host().linker.instance("demo:parts/host").unwrap();
    let count = AtomicU32::new(1);
    host.func_wrap("next", move |_, (): ()| Ok((count.fetch_add(1, Ordering::SeqCst),))).unwrap();
    host.func_wrap("crash", |_, (): ()| -> wasmtime::Result<()> {
        Err(wasmtime::format_err!("the disk is full"))
    })
    .unwrap();
    host.func_wrap_concurrent("slow", |_, (text,): (String,)| {
        Box::pin(async move {
            tokio::time::sleep(Duration::from_millis(50)).await;
            Ok((text.to_uppercase(),))
        })
    })
    .unwrap();
    host.func_wrap("numbers", |store: StoreContextMut<'_, Wasi>, (): ()| {
        Ok((StreamReader::new(store, vec![1u8, 2, 3])?,))
    })
    .unwrap();
    let require = "(ns user (:require [\"demo:parts/one\" :as one] [\"demo:parts/two\" :as two]
        [\"demo:parts/host\" :as host] [\"demo:parts/nowhere\" :as nowhere]
        [\"demo:parts/wrong\" :as wrong] [\"demo:parts/busy\" :as busy]))";
    eval(&mut session, require).unwrap();
    session
}

fn eval(session: &mut Again, text: &str) -> Result<String, String> {
    session.eval(text)
}

fn check(session: &mut Again, forms: &[(&str, Result<&str, &str>)]) {
    for (text, expected) in forms {
        match (eval(session, text), expected) {
            (Ok(found), Ok(expected)) => assert_eq!(found, *expected, "{text}"),
            (Err(found), Err(expected)) => assert!(found.contains(expected), "{text}: {found}"),
            (found, _) => panic!("{text}: {found:?}"),
        }
    }
}

#[test]
fn others_keep_their_state() {
    let session = &mut session();
    check(
        session,
        &[
            ("(one/next)", Ok("1 : u32")),
            ("(one/next)", Ok("2 : u32")),
            ("(two/next)", Ok("1 : u32")),
            ("(one/crash)", Err("the import `crash` failed")),
            ("(two/next)", Ok("2 : u32")),
            ("(one/next)", Ok("1 : u32")),
            // A failure of the host is one of its store only.
            ("(host/crash)", Err("the disk is full")),
            ("(host/next)", Ok("1 : u32")),
            ("(two/next)", Ok("3 : u32")),
            ("(one/next)", Ok("2 : u32")),
            // These never run, so they end nothing.
            ("(nowhere/next)", Err("nothing implements `demo:parts/nowhere#next`")),
            ("(nowhere/later)", Err("nothing implements `demo:parts/nowhere#later`")),
            ("(wrong/next)", Err("another type")),
            ("(two/next)", Ok("4 : u32")),
            ("(one/next)", Ok("3 : u32")),
        ],
    );
    assert_eq!(session.take_restarts(), []);
}

#[test]
fn tasks_of_others_go_on() {
    let session = &mut session();
    check(
        session,
        &[
            ("(def t (spawn (str (host/slow \"a\") (host/slow \"b\"))))", Ok("t : (Task string)")),
            ("(one/crash)", Err("the import `crash` failed")),
            ("(join t)", Ok("\"AB\" : string")),
            ("(def t (spawn (str (host/slow \"a\") (host/slow \"b\"))))", Ok("t : (Task string)")),
            ("(host/crash)", Err("the disk is full")),
            ("(join t)", Err("")),
        ],
    );
}

/// Tells a thread that a form prints something.
struct Started(Sender<()>);

impl std::io::Write for Started {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0.send(()).unwrap();
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// An interrupt ends what a component computes, and nothing else.
#[test]
fn interrupts_lose_only_what_computes() {
    let session = &mut session();
    check(
        session,
        &[
            ("(one/next)", Ok("1 : u32")),
            ("(two/next)", Ok("1 : u32")),
            ("(def t (spawn (str (host/slow \"a\") (host/slow \"b\"))))", Ok("t : (Task string)")),
        ],
    );
    let (started, starts) = std::sync::mpsc::channel();
    session.streams().output = Box::new(Started(started));
    let starts = Arc::new(Mutex::new(starts));
    for text in [
        "(one/spin)",
        "(loop [i 0] (if (< i 0) i (recur (rem (inc i) 5))))",
        "(loop [i 0] (if (< i 0) \"\" (do (host/slow \"x\") (recur (rem (inc i) 5)))))",
    ] {
        let (interrupter, starts) = (session.interrupter(), starts.clone());
        let thread = std::thread::spawn(move || {
            starts.lock().unwrap().recv().unwrap();
            // The form calls the component next.
            std::thread::sleep(Duration::from_millis(100));
            interrupter.interrupt();
        });
        check(session, &[(&format!("(do (println \"\") {text})"), Err("interrupted"))]);
        thread.join().unwrap();
    }
    check(
        session,
        &[
            ("(join t)", Ok("\"AB\" : string")),
            ("(one/next)", Ok("1 : u32")),
            ("(two/next)", Ok("2 : u32")),
        ],
    );
}

/// An interrupt isn't forgotten while a form becomes machine code, where no code of it runs yet.
#[test]
fn interrupts_come_before_the_start() {
    let session = &mut session();
    // How long the form that runs waits for it, and how often one wasn't enough.
    let (running, missed) = (Arc::new(AtomicU32::new(NONE)), Arc::new(AtomicU32::new(0)));
    const NONE: u32 = u32::MAX;
    let (known, count) = (running.clone(), missed.clone());
    let interrupter = session.interrupter();
    session.observer = Some(Box::new(move |_, _| {
        let (interrupter, known, count) = (interrupter.clone(), known.clone(), count.clone());
        let time = known.load(Ordering::SeqCst);
        std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(time.into()));
            interrupter.interrupt();
            // Without this, a mistake would be a test that never ends.
            std::thread::sleep(Duration::from_secs(5));
            if known.load(Ordering::SeqCst) == time {
                count.fetch_add(1, Ordering::SeqCst);
                interrupter.interrupt();
            }
        });
    }));
    // Much code, which takes a while.
    let parts: String = (0..60).map(|i| format!("(str i \"{i}\" (* i {i})) ")).collect();
    let form = format!("(loop [i 0] (if (< i 0) (str {parts}) (recur (rem (inc i) 5))))");
    for time in (0..40).step_by(4) {
        running.store(time, Ordering::SeqCst);
        check(session, &[(&form, Err("interrupted"))]);
        running.store(NONE, Ordering::SeqCst);
        assert_eq!(missed.load(Ordering::SeqCst), 0, "after {time} ms");
    }
}

/// Streams of others stay open, and the session says what is lost if its values refer to it.
#[test]
fn streams_of_others_stay() {
    let session = &mut session();
    check(
        session,
        &[
            ("(def numbers (host/numbers))", Ok("numbers : (Reader u8)")),
            ("(one/crash)", Err("the import `crash` failed")),
            ("(read! numbers)", Ok("(some (array 1 2 3)) : (Option (Array u8))")),
            ("(def more (host/numbers))", Ok("more : (Reader u8)")),
        ],
    );
    assert_eq!(session.take_restarts(), []);
    // The form's own stream isn't counted, because nothing refers to it any more.
    check(
        session,
        &[
            ("(let [mine (host/numbers)] (host/crash) (read! mine) 1)", Err("the disk is full")),
            ("(read! more)", Err("the other end of this stream or future is gone")),
        ],
    );
    let restarts = session.take_restarts();
    let module = Some("demo:parts/host".to_owned());
    assert_eq!(restarts, [Restart { module, streams: 2, ..Restart::default() }]);
    let text = "components were started again for `demo:parts/host`; 2 streams are lost";
    assert_eq!(restarts[0].to_string(), text);
}

/// A call that is cancelled before it starts drops what it was given.
#[test]
fn calls_that_never_start_drop_what_they_got() {
    let session = &mut session();
    let take = "(match (stream) (tuple w r)
        (let [t (spawn (busy/take r))]
          (host/slow \"a\")
          (cancel t)
          (let [is-taken (write! w (bytes \"x\"))] (close! w) is-taken)))";
    check(session, &[("(busy/block)", Ok("unit : unit")), (take, Ok("false : bool"))]);
}

/// Components go along when a session goes back, and what they did stays done. The store of the host
/// stays with tasks that are paused if it isn't needed.
#[test]
fn going_back_keeps_components() {
    let session = &mut session();
    check(session, &[("(one/next)", Ok("1 : u32"))]);
    let image = session.image();
    let task = "(def t (spawn (str (host/slow \"a\") (host/slow \"b\"))))";
    check(session, &[("(one/next)", Ok("2 : u32")), (task, Ok("t : (Task string)"))]);
    let (first, _) = session.go_back(&image).unwrap();
    check(session, &[("(one/next)", Ok("3 : u32")), ("(host/slow \"c\")", Ok("\"C\" : string"))]);
    session.switch(first);
    check(session, &[("(join t)", Ok("\"AB\" : string")), ("(one/next)", Ok("1 : u32"))]);
    assert_eq!(session.take_restarts(), []);

    // Now values need the host's store.
    check(session, &[("(def blocks (host/numbers))", Ok("blocks : (Reader u8)"))]);
    let image = session.image();
    check(session, &[(task, Ok("t : (Task string)"))]);
    let (first, _) = session.go_back(&image).unwrap();
    check(session, &[("(read! blocks)", Ok("(some (array 1 2 3)) : (Option (Array u8))"))]);
    session.switch(first);
    let lost = Restart { streams: 1, tasks: 1, ..Restart::default() };
    assert_eq!(session.take_restarts(), [lost]);
    check(session, &[("(join t)", Err("cancelled")), ("(host/slow \"c\")", Ok("\"C\" : string"))]);
}
