//! Streams and futures that go from one component to another, both written in Abel.

use abel_compiler::{Compiler, NoLoader};
use abel_session::{Error, Host, MacroHost};
use abel_wit::Packages;
use std::time::Duration;
use wasmtime::component::{Component, Linker};
use wasmtime::{Config, Engine, Result, Store, StoreLimitsBuilder};

const WIT: &str = include_str!("streams/streams.wit");
const SOURCE: &str = include_str!("streams/source.abel");
const APP: &str = include_str!("streams/app.abel");

fn build(world: &str, text: &str) -> std::result::Result<Vec<u8>, String> {
    let packages = Packages::parse(WIT, Some(world)).unwrap();
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(packages.clone()));
    compiler.macros = Box::new(MacroHost::new().unwrap());
    let built = compiler.load_file("app.abel", text).and_then(|_| packages.build(&compiler));
    match built {
        Ok(component) => Ok(component.bytes),
        Err(errors) => Err(Error::Compile(errors).render(&compiler.sources, false)),
    }
}

/// An app that is joined with the component that it imports from.
struct App {
    engine: Engine,
    component: Component,
}

impl App {
    fn new(source: &str, app: &str) -> Self {
        let engine = Engine::new(&Config::new()).unwrap();
        let mut host = Host::new(&engine);
        let part = |world, text| build(world, text).unwrap_or_else(|e| panic!("{e}"));
        host.add("source", &part("provider", source)).unwrap();
        let component = host.join(&part("app", app)).unwrap();
        Self { engine, component }
    }

    /// Makes some calls in one instance, first alone and then all at once.
    fn run(&self, numbers: &[u32]) -> Result<Vec<String>> {
        let runtime = tokio::runtime::Builder::new_current_thread().enable_time().build()?;
        runtime.block_on(async {
            let mut store = Store::new(&self.engine, ());
            let instance =
                Linker::new(&self.engine).instantiate_async(&mut store, &self.component).await?;
            let run = instance.get_typed_func::<(u32,), (String,)>(&mut store, "run")?;
            let mut found = Vec::new();
            let limit = Duration::from_secs(20);
            for all in numbers.iter().map(std::slice::from_ref).chain([numbers]) {
                let calls = store.run_concurrent(async |a| {
                    let calls = all.iter().map(|n| run.call_concurrent(a, (*n,)));
                    futures::future::try_join_all(calls).await
                });
                let calls = tokio::time::timeout(limit, calls).await;
                let calls =
                    calls.map_err(|_| wasmtime::format_err!("{all:?} take too long"))???;
                found.extend(calls.into_iter().map(|(text,)| text));
            }
            Ok(found)
        })
    }
}

const EXPECTED: [&str; 20] = [
    "0 1 2 3 4 5 ",
    "0item 0;1item 1;2item 2;",
    "wait...",
    "0 1 2 3 (ok 4)",
    "12",
    "a, b false",
    "1a!;2b!;3c!;4d!;",
    "0 1 2 3 ",
    "trueHello you",
    "3",
    "0 1 2 ",
    "nothing",
    "(some (array 0))(some (array 1))14",
    "after 0 1 ",
    "false",
    "ignored",
    "true",
    "40200",
    "nowHello now",
    "in...Hello in...",
];

#[test]
fn streams_between_components() {
    let app = App::new(SOURCE, APP);
    let mut failures = Vec::new();
    for (number, expected) in (0..).zip(EXPECTED) {
        match app.run(&[number]) {
            Ok(found) if found == [expected; 2] => {}
            Ok(found) => failures.push(format!("{number}: {found:?}, not {expected:?}")),
            Err(e) => failures.push(format!("{number}: {e:?}")),
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    let numbers: Vec<_> = (0..EXPECTED.len() as u32).collect();
    let expected: Vec<_> = EXPECTED.iter().chain(&EXPECTED).collect();
    assert_eq!(app.run(&numbers).unwrap().iter().collect::<Vec<_>>(), expected);
}

/// What isn't dropped would soon fill the memory that is allowed.
#[test]
fn streams_leave_nothing_behind() -> Result<()> {
    let app = App::new(SOURCE, APP);
    let runtime = tokio::runtime::Builder::new_current_thread().enable_time().build()?;
    runtime.block_on(async {
        // 13 keeps a future whose promise nobody fulfils.
        for number in (0..EXPECTED.len()).filter(|n| *n != 13) {
            let limits = StoreLimitsBuilder::new().memory_size(4 << 16).build();
            let mut store = Store::new(&app.engine, limits);
            store.limiter(|limits| limits);
            let instance =
                Linker::new(&app.engine).instantiate_async(&mut store, &app.component).await?;
            let run = instance.get_typed_func::<(u32,), (String,)>(&mut store, "run")?;
            for turn in 0..400 {
                let call =
                    store.run_concurrent(async |a| run.call_concurrent(a, (number as u32,)).await);
                let (text,) = call.await?.map_err(|e| e.context(format!("{number}, {turn}")))?;
                assert_eq!(text, EXPECTED[number], "{number}, call {turn}");
            }
        }
        Ok(())
    })
}

/// Exports of a program without a world, some of which can't wait.
#[test]
fn streams_in_inferred_worlds() {
    let packages = Packages::parse("package a:b;", None).unwrap();
    let build = |text: &str| {
        let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(packages.clone()));
        let built = compiler.load_file("app.abel", text).and_then(|_| packages.build(&compiler));
        built.map_err(|errors| Error::Compile(errors).render(&compiler.sources, false))
    };
    let text = "(ns app)
        (defrecord Item [^u32 id ^string name])
        (defn ^:export same ^(Reader u8) [^(Reader u8) bytes] bytes)
        (defn ^:export both [^(Option (Reader Item)) items ^(Future string) name]
          (tuple items name))
        (defn ^:export starts ^(~> (Result (Reader Item) string)) []
          (match (stream)
            (tuple writer reader)
              (do (spawn (write! writer (array (->Item 1 \"a\")))) (ok reader))))
        (defn ^:export beats ^(~> unit) [^(Reader unit) beats] (read! beats) ())";
    let component = build(text).unwrap_or_else(|e| panic!("{e}"));
    let text = wasmprinter::print_bytes(component.bytes).unwrap();
    for part in ["(stream u8)", "(stream)", "(future string)"] {
        assert!(text.contains(part), "no {part}");
    }
    for (text, reason) in [
        ("(defn ^:export f [^(Writer u8) w] ())", "the end that writes can't be passed"),
        ("(defn ^:export f [^(Promise u8) p] ())", "the end that writes can't be passed"),
    ] {
        let error = build(&format!("(ns app) {text}")).err().expect(text);
        assert!(error.contains(reason), "{error}");
    }
}

#[test]
fn streams_of_streams_arent_supported() {
    let wit =
        "package a:b; interface i { f: async func() -> list<stream<u8>>; } world w { import i; }";
    let packages = Packages::parse(wit, Some("w")).unwrap();
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(packages));
    let text = "(ns app (:require [\"a:b/i\" :as i])) (defn g [] (i/f))";
    let errors = compiler.load_file("app.abel", text).err().unwrap();
    assert!(
        errors[0].message.contains("streams or futures aren't supported"),
        "{}",
        errors[0].message
    );
}
