//! Data that passes between components: the interface in `tests/components/wit` has a
//! function for every kind of type, which returns what it is given. It is implemented in
//! Rust, in Abel and by the host, and random values go through each combination.

use abel_compiler::{Compiler, NoLoader};
use abel_session::wasi::Wasi;
use abel_session::{Error, Host, Session};
use abel_syntax::read_all;
use abel_wit::Packages;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::LazyLock;
use wasmtime::component::types::{ComponentFunc, ComponentItem};
use wasmtime::component::{Component, Func, Instance, Linker, Val};
use wasmtime::{Engine, Store};
use wit_component::ComponentEncoder;

mod values;

use values::{Generator, sorted};

const ECHO: &str = "demo:echo/echo@1.0.0";
const RELAY: &str = "demo:echo/relay@1.0.0";
const TROUBLE: &str = "demo:echo/trouble@1.0.0";

fn directory() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/components")
}

/// The component written in Rust.
static RUST: LazyLock<Vec<u8>> = LazyLock::new(|| {
    let target = directory().join("../../target/components");
    let status = Command::new(env!("CARGO"))
        .args(["build", "--quiet", "--release", "--locked", "--target", "wasm32-unknown-unknown"])
        .current_dir(directory().join("echo"))
        .env("CARGO_TARGET_DIR", &target)
        .env_remove("RUSTFLAGS")
        .status()
        .unwrap();
    assert!(status.success(), "try `rustup target add wasm32-unknown-unknown`");
    let module = std::fs::read(target.join("wasm32-unknown-unknown/release/echo.wasm")).unwrap();
    ComponentEncoder::default().validate(true).module(&module).unwrap().encode().unwrap()
});

fn packages(world: Option<&str>) -> Packages {
    let text = std::fs::read_to_string(directory().join("wit/echo.wit")).unwrap();
    Packages::parse(&text, world).unwrap()
}

/// Compiles Abel source for a world.
fn build(packages: Packages, text: &str) -> Result<Vec<u8>, String> {
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(packages.clone()));
    let built = compiler.load_file("test.abel", text).and_then(|_| packages.build(&compiler));
    match built {
        Ok(component) => Ok(component.bytes),
        Err(errors) => Err(Error::Compile(errors).render(&compiler.sources, false)),
    }
}

fn abel(world: &str, file: &str) -> Vec<u8> {
    let text = std::fs::read_to_string(directory().join(file)).unwrap();
    build(packages(Some(world)), &text).unwrap_or_else(|e| panic!("{e}"))
}

static ABEL: LazyLock<Vec<u8>> = LazyLock::new(|| abel("direct", "echo.abel"));
static ABEL_RELAY: LazyLock<Vec<u8>> = LazyLock::new(|| abel("relayed", "relay.abel"));

/// Writes a value as Abel does.
fn write(value: &Val) -> String {
    let call = |name: &str, args: &[&Val]| {
        let args: Vec<_> = args.iter().map(|value| format!(" {}", write(value))).collect();
        format!("({name}{})", args.concat())
    };
    let payload = |name: &str, value: &Option<Box<Val>>| {
        call(name, &value.iter().map(|value| &**value).collect::<Vec<_>>())
    };
    let unit = |name: &str, value: &Option<Box<Val>>| match value {
        Some(_) => payload(name, value),
        None => format!("({name} unit)"),
    };
    let all =
        |values: &[Val]| -> String { values.iter().map(|v| format!(" {}", write(v))).collect() };
    match value {
        Val::Bool(v) => v.to_string(),
        Val::S8(v) => v.to_string(),
        Val::U8(v) => v.to_string(),
        Val::U16(v) => v.to_string(),
        Val::S32(v) => v.to_string(),
        Val::U32(v) => v.to_string(),
        Val::S64(v) => v.to_string(),
        Val::U64(v) => v.to_string(),
        Val::Float32(v) => format!("{v:?}"),
        Val::Float64(v) => format!("{v:?}"),
        Val::Char(_) | Val::String(_) => {
            let kind = match value {
                Val::Char(c) => abel_syntax::Kind::Char(*c),
                Val::String(text) => abel_syntax::Kind::String(text.as_str().into()),
                _ => unreachable!(),
            };
            let file = abel_syntax::Sources::default().add("", "");
            let span = abel_syntax::Span { file, start: 0, end: 0 };
            abel_syntax::Form::new(kind, span).to_string()
        }
        Val::List(items) => format!("(array{})", all(items)),
        Val::Tuple(parts) => format!("(tuple{})", all(parts)),
        Val::Map(entries) => {
            let entries = entries.iter().map(|(k, v)| format!("{} {}", write(k), write(v)));
            format!("{{{}}}", entries.collect::<Vec<_>>().join(" "))
        }
        Val::Record(fields) => {
            let name = match &*fields[0].0 {
                "x" => "point",
                "names" => "index",
                _ => "mixed",
            };
            call(&format!("t/->{name}"), &fields.iter().map(|(_, v)| v).collect::<Vec<_>>())
        }
        Val::Variant(name, value) => payload(&format!("t/{name}"), value),
        Val::Enum(name) => format!("(t/{name})"),
        Val::Option(value) => payload(if value.is_some() { "some" } else { "none" }, value),
        Val::Result(Ok(value)) => unit("ok", value),
        Val::Result(Err(value)) => unit("err", value),
        _ => panic!("unexpected value {value:?}"),
    }
}

/// The functions of an interface that a component exports.
fn functions(engine: &Engine, bytes: &[u8], interface: &str) -> Vec<(String, ComponentFunc)> {
    let component = Component::new(engine, bytes).unwrap();
    let ty = component.component_type();
    let Some(ComponentItem::ComponentInstance(instance)) =
        ty.get_export(engine, interface).map(|item| item.ty)
    else {
        panic!("no {interface}")
    };
    let function = |(name, item): (&str, wasmtime::component::types::ComponentExtern)| match item.ty
    {
        ComponentItem::ComponentFunc(ty) => Some((name.to_owned(), ty)),
        _ => None,
    };
    instance.exports(engine).filter_map(function).collect()
}

/// Starts a component with those that it imports.
fn start(host: &Host, component: &[u8]) -> (Store<Wasi>, Instance) {
    let mut store = host.store();
    let instance = host.instantiate(&mut store, &host.join(Some(component)).unwrap()).unwrap();
    (store, instance)
}

fn export(store: &mut Store<Wasi>, instance: &Instance, interface: &str, name: &str) -> Func {
    let interface = instance.get_export_index(&mut *store, None, interface).unwrap();
    let index = instance.get_export_index(&mut *store, Some(&interface), name).unwrap();
    instance.get_func(store, index).unwrap()
}

/// Passes random values to every function of a component and expects them back.
fn returns_everything(component: &[u8], interface: &str, provider: Option<&[u8]>) {
    let engine = Engine::default();
    let mut host = Host::new(&engine);
    if let Some(provider) = provider {
        host.add("provider", provider).unwrap();
    }
    let (mut store, instance) = start(&host, component);
    let mut generator = Generator(0x9e37_79b9_7f4a_7c15);
    for (name, ty) in functions(&engine, component, interface) {
        let func = export(&mut store, &instance, interface, &name);
        for _ in 0..100 {
            let args: Vec<_> = ty.params().map(|(_, ty)| generator.value(&ty)).collect();
            let mut results = vec![Val::Bool(false); ty.results().len()];
            func.call(&mut store, &args, &mut results)
                .unwrap_or_else(|e| panic!("{name} {args:?}: {e:?}"));
            assert_eq!(results.first().map(sorted), expected(&args).as_ref().map(sorted), "{name}");
        }
    }
}

fn expected(args: &[Val]) -> Option<Val> {
    match args {
        [] => None,
        [one] => Some(one.clone()),
        all => Some(Val::Tuple(all.to_vec())),
    }
}

#[test]
fn exports_take_and_return_everything() {
    returns_everything(&ABEL, ECHO, None);
}

#[test]
fn imports_from_rust_take_and_return_everything() {
    returns_everything(&RUST, ECHO, None);
    returns_everything(&ABEL_RELAY, RELAY, Some(&RUST));
}

/// Abel's own implementation can be imported in the same way.
#[test]
fn imports_from_abel_take_and_return_everything() {
    let engine = Engine::default();
    let mut without = Host::new(&engine);
    without.add("echo", &ABEL).unwrap();
    returns_everything(&ABEL_RELAY, RELAY, Some(&ABEL));
}

fn session() -> Session {
    let options =
        abel_compiler::emit::Options { checked: true, fault: None, names: false, naive: false };
    Session::with_options(Box::new(NoLoader), packages(None), options).unwrap()
}

fn eval(session: &mut Session, text: &str) -> Result<String, String> {
    let file = session.compiler.sources.add("test", text);
    let mut last = String::new();
    for form in read_all(file, text).unwrap() {
        let result = session.eval(&form);
        session.check_memory().unwrap_or_else(|problems| panic!("{form}: {problems}"));
        last = result.map_err(|e| e.render(&session.compiler.sources, false))?.typed();
    }
    Ok(last)
}

const REQUIRE: &str = "(ns user (:require [\"demo:echo/echo\" :as echo] [\"demo:echo/types\" :as t]
                                          [\"demo:echo/trouble\" :as trouble]))";

/// Does the same from a session, whose adapters take the place of a component.
fn session_returns_everything(session: &mut Session) {
    let engine = Engine::default();
    eval(session, REQUIRE).unwrap();
    let mut generator = Generator(0x2545_f491_4f6c_dd1d);
    for (name, ty) in functions(&engine, &RUST, ECHO) {
        for _ in 0..12 {
            let args: Vec<_> = ty.params().map(|(_, ty)| generator.value(&ty)).collect();
            let shown: String = args.iter().map(|value| format!(" {}", write(value))).collect();
            let result = eval(session, &format!("(echo/{name}{shown})"))
                .unwrap_or_else(|e| panic!("{name}{shown}: {e}"));
            let expected = expected(&args).map_or("unit".into(), |value| write(&value));
            let (value, _) = result.rsplit_once(" : ").unwrap();
            // Printing may leave out some of a long value, and maps have no order.
            if value.contains("#<") || value.contains('{') {
                let equal = eval(session, &format!("(= (echo/{name}{shown}) {expected})"));
                assert_eq!(equal.unwrap(), "true : bool", "{name}");
            } else {
                assert_eq!(value, expected, "{name}");
            }
        }
    }
}

#[test]
fn a_session_imports_from_rust() {
    let mut session = session();
    session.host().add("echo", &RUST).unwrap();
    session_returns_everything(&mut session);
}

#[test]
fn a_session_imports_from_abel() {
    let mut session = session();
    session.host().add("echo", &ABEL).unwrap();
    session_returns_everything(&mut session);
}

/// Functions of the host are reached through a component that is made for this.
#[test]
fn a_session_imports_from_the_host() {
    let mut session = session();
    let engine = Engine::default();
    let mut linker = session.host().linker.instance(ECHO).unwrap();
    for (name, _) in functions(&engine, &RUST, ECHO) {
        linker
            .func_new(&name, |_, _, args, results| {
                results.iter_mut().zip(expected(args)).for_each(|(result, value)| *result = value);
                Ok(())
            })
            .unwrap();
    }
    session_returns_everything(&mut session);
}

#[test]
fn a_session_survives_failures_in_components() {
    let mut session = session();
    session.host().add("echo", &RUST).unwrap();
    let s = &mut session;
    eval(s, REQUIRE).unwrap();
    eval(s, "(def kept (str \"ke\" \"pt\"))").unwrap();
    assert_eq!(eval(s, "(trouble/next)").unwrap(), "1 : u32");
    assert_eq!(eval(s, "(trouble/next)").unwrap(), "2 : u32");
    // The arguments and other data in use are freed: `eval` checks memory.
    let error = eval(s, "(let [text (str kept \"!\")] (str text (trouble/crash text)))");
    let error = error.unwrap_err();
    assert!(
        error.contains("the import `crash` failed: ") && error.contains("unreachable"),
        "{error}"
    );
    assert!(error.contains("it belongs to `demo:echo/trouble@1.0.0`"), "{error}");
    // The component has been started again.
    assert_eq!(eval(s, "(trouble/next)").unwrap(), "1 : u32");
    assert_eq!(eval(s, "(echo/same-text kept)").unwrap(), "\"kept\" : string");

    // An interrupt reaches code in components as well.
    let interrupter = s.interrupter();
    let done = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let stop = done.clone();
    let thread = std::thread::spawn(move || {
        while !stop.load(std::sync::atomic::Ordering::Relaxed) {
            std::thread::sleep(std::time::Duration::from_millis(20));
            interrupter.interrupt();
        }
    });
    let error = eval(s, "(trouble/spin)").unwrap_err();
    done.store(true, std::sync::atomic::Ordering::Relaxed);
    thread.join().unwrap();
    assert!(error.contains("interrupted"), "{error}");
    assert_eq!(eval(s, "(echo/same-text kept)").unwrap(), "\"kept\" : string");
}

#[test]
fn a_session_survives_errors_of_the_host() {
    let mut session = session();
    let mut linker = session.host().linker.instance(TROUBLE).unwrap();
    linker.func_new("next", |_, _, _, _| Err(wasmtime::format_err!("the disk is full"))).unwrap();
    linker.func_wrap("crash", |_, (text,): (String,)| Ok((text,))).unwrap();
    linker.func_wrap("spin", |_, (): ()| Ok(())).unwrap();
    let s = &mut session;
    eval(s, REQUIRE).unwrap();
    let error = eval(s, "(trouble/next)").unwrap_err();
    assert!(error.contains("the import `next` failed: the disk is full"), "{error}");
    assert_eq!(eval(s, "(trouble/crash \"fine\")").unwrap(), "\"fine\" : string");
    // Nothing implements this one, which is no problem until it is called.
    eval(s, "(defn f [x] (echo/same-text x))").unwrap();
    let error = eval(s, "(f \"\")").unwrap_err();
    assert!(error.contains("nothing implements `demo:echo/echo@1.0.0#same-text`"), "{error}");
    // Once something does, the same code works.
    s.host().add("echo", &ABEL).unwrap();
    assert_eq!(eval(s, "(f \"now\")").unwrap(), "\"now\" : string");
}

/// Only a definition at the prompt may call imports to get its value.
#[test]
fn initializers_and_imports() {
    let mut session = session();
    session.host().add("echo", &RUST).unwrap();
    let s = &mut session;
    eval(s, REQUIRE).unwrap();
    let text = "(def items (array (echo/same-text \"a\") (echo/same-text \"b\")))";
    assert_eq!(eval(s, text).unwrap(), "items : (Array string)");
    assert_eq!(eval(s, "items").unwrap(), "(array \"a\" \"b\") : (Array string)");

    let file = "(ns bad (:require [\"demo:echo/echo\" :as echo]))
(defn fetch [x] (echo/same-text x))
(defn both [] (str (fetch \"a\") \"b\"))
(def fine (str \"a\" \"b\"))
(def items (both))
(defn ^:export same-text [^string x] (str x items fine))";
    let error = build(packages(Some("relayed")), file).unwrap_err();
    assert!(error.contains("the value of `items` can't use an import"), "{error}");
    for part in
        ["test.abel:5:6", "through `fetch`", "through `both`", "`same-text` is imported from"]
    {
        assert!(error.contains(part), "{part}: {error}");
    }
    let error = s.load_file("bad.abel", file).unwrap_err();
    assert!(error.render(&s.compiler.sources, false).contains("can't use an import"));
}

#[test]
fn messages_about_imports() {
    let mut session = session();
    let s = &mut session;
    eval(s, REQUIRE).unwrap();
    let mut fail = |text: &str| eval(s, text).unwrap_err();
    let error = fail("(echo/same-text)");
    for part in [
        "`echo/same-text` needs 1 argument, found 0",
        "--> demo:echo/echo@1.0.0:",
        "same-text: func(value: string) -> string;",
        "= Returns the text.",
    ] {
        assert!(error.contains(part), "{part}: {error}");
    }
    let error = fail("(echo/same-text 5)");
    assert!(error.contains("`same-text` takes `string` here"), "{error}");
    let error = fail("(echo/same-texts \"\")");
    assert!(error.contains("did you mean `echo/same-text`?"), "{error}");
    let error = fail("(t/->point 1)");
    assert!(
        error.contains("record point { x: s32, label: string, tags: list<string> }"),
        "{error}"
    );
    let error = fail("(ns user (:require [\"demo:echo/ech\"]))");
    assert!(error.contains("can't find the WIT interface `demo:echo/ech`"), "{error}");
    assert!(error.contains("\"demo:echo/echo@1.0.0\""), "{error}");
}

#[test]
fn versions_and_unsupported_parts() {
    let wit = "
package demo:app;
world app { import demo:lib/items@2.0.0; export run: func() -> string; }

package demo:lib@1.0.0 { interface items { get: func() -> u8; } }
package demo:lib@2.0.0 {
  interface items {
    flags mode { fast, safe }
    resource file { size: func() -> u64; }
    enum left { a, b }
    enum right { b, c, get }
    get: func() -> string;
    set: func(mode: mode);
    open: func(errors: list<error-context>) -> file;
    later: async func();
    pick: func(l: left) -> right;
  }
}";
    let packages = || Packages::parse(wit, Some("app")).unwrap();
    let program = |ns: &str, body: &str| {
        build(
            packages(),
            &format!("(ns app (:require [\"{ns}\" :as i]))\n(defn ^:export run [] {body})"),
        )
    };
    let error = program("demo:lib/items", "(i/get)").unwrap_err();
    assert!(error.contains("the project has several versions of `demo:lib/items`"), "{error}");
    assert!(error.contains("\"demo:lib/items@1.0.0\", \"demo:lib/items@2.0.0\""), "{error}");
    program("demo:lib/items@2.0.0", "(i/get)").unwrap();
    let error = program("demo:lib/items@1.0.0", "(do (i/get) \"\")").unwrap_err();
    assert!(error.contains("the world `app` doesn't import `demo:lib/items@1.0.0#get`"), "{error}");
    let error = program("demo:lib/items@3.0.0", "(i/get)").unwrap_err();
    assert!(error.contains("have \"demo:lib/items@1.0.0\", \"demo:lib/items@2.0.0\""), "{error}");
    let error = program("demo:lib/items@2.0.0", "(do (i/open 1) \"\")").unwrap_err();
    assert!(error.contains("`i/open` can't be used: "), "{error}");
    for (code, message) in [
        ("(i/set (i/->mode :fast :slow))", "`mode` has no field `:slow`"),
        ("(i/set (i/->mode true))", "expected the name of a flag"),
        ("(match (i/->mode) (i/->mode :fast) unit)", "flags can't be matched"),
        ("(match (i/->mode) {:fast fast} (assert fast))", "flags can't be matched"),
    ] {
        let error = program("demo:lib/items@2.0.0", &format!("(do {code} \"\")")).unwrap_err();
        assert!(error.contains(message), "{code}: {error}");
    }
    let text = "(let [m (i/->mode :fast) n (assoc m :safe (:fast m) :fast false)]
                  (i/set n)
                  (str (:fast n) (:safe n) (= n (i/->mode :safe))))";
    program("demo:lib/items@2.0.0", text).unwrap();
    let error = program("demo:lib/items@2.0.0", "(do (i/later) \"\")").unwrap_err();
    assert!(error.contains("`run` can't suspend, but it calls `later`, which may"), "{error}");
    // A case that shares its name is written with its type.
    let text = "(match (i/pick (i/left.b)) (i/right.b) \"b\" (i/c) \"c\" (i/right.get) \"get\")";
    program("demo:lib/items@2.0.0", text).unwrap();
}

/// The names of what a component imports.
fn imports(bytes: &[u8]) -> BTreeSet<String> {
    let engine = Engine::default();
    let component = Component::new(&engine, bytes).unwrap();
    let mut names = BTreeSet::new();
    for (name, item) in component.component_type().imports(&engine) {
        match item.ty {
            ComponentItem::ComponentInstance(instance) => {
                let functions = instance
                    .exports(&engine)
                    .filter(|(_, item)| matches!(item.ty, ComponentItem::ComponentFunc(_)));
                names.extend(functions.map(|(function, _)| format!("{name}#{function}")));
            }
            _ => _ = names.insert(name.to_owned()),
        }
    }
    names
}

#[test]
fn unused_imports_are_left_out() {
    let all = imports(&ABEL_RELAY);
    assert_eq!(all.len(), 25, "{all:?}");
    assert!(all.iter().all(|name| name.starts_with(ECHO)), "{all:?}");
    let wit = "package demo:app; interface api { a: func() -> u8; b: func() -> u8; }
        world w { import api; import other: func(); export run: func() -> u8; }";
    let text = "(ns app (:require [\"demo:app/api\" :as api] [\"demo:app/w\" :as w]))
        (defn unused [] (do (w/other) (api/b)))
        (defn ^:export run [] (api/a))";
    let bytes = build(Packages::parse(wit, Some("w")).unwrap(), text).unwrap();
    assert_eq!(imports(&bytes), BTreeSet::from(["demo:app/api#a".to_owned()]));
}

/// A store whose memories can't grow past a limit.
fn limited(component: &[u8], interface: &str, name: &str, limit: usize) -> (Store<Limits>, Func) {
    let engine = Engine::default();
    let limits = wasmtime::StoreLimitsBuilder::new().memory_size(limit).build();
    let mut store = Store::new(&engine, limits);
    store.limiter(|limits| limits);
    store.set_hostcall_fuel(usize::MAX);
    let component = Component::new(&engine, component).unwrap();
    let instance = Linker::new(&engine).instantiate(&mut store, &component).unwrap();
    let index = instance.get_export_index(&mut store, None, interface);
    let index = instance.get_export_index(&mut store, index.as_ref(), name).unwrap();
    let func = instance.get_func(&mut store, index).unwrap();
    (store, func)
}

type Limits = wasmtime::StoreLimits;

/// Any block that isn't freed would soon fill the two pages that are allowed.
#[test]
fn repeated_calls_dont_grow_memory() {
    let engine = Engine::default();
    let mut generator = Generator(77);
    for (name, ty) in functions(&engine, &ABEL, ECHO) {
        let (mut store, func) = limited(&ABEL, ECHO, &name, 2 << 16);
        let args: Vec<Vec<_>> =
            (0..8).map(|_| ty.params().map(|(_, ty)| generator.value(&ty)).collect()).collect();
        for i in 0..12_000 {
            let mut results = vec![Val::Bool(false); ty.results().len()];
            func.call(&mut store, &args[i % args.len()], &mut results)
                .unwrap_or_else(|e| panic!("{name}, call {i}: {e:?}"));
        }
    }
}

/// There is room for the argument once, but not twice.
#[test]
fn arguments_are_adopted_without_copying() {
    let size = (8 << 20) - 8;
    let (mut store, func) = limited(&ABEL, ECHO, "same-text", (8 << 20) + (1 << 17));
    let mut call = |value: Val| {
        let mut result = [Val::Bool(false)];
        func.call(&mut store, &[value], &mut result).map(|()| result)
    };
    // This function joins strings, so it does need more.
    call(Val::String("a".repeat(size))).unwrap_err();
    let (mut store, func) = limited(&ABEL, ECHO, "same-bytes", (8 << 20) + (1 << 17));
    let value = Val::List(vec![Val::U8(7); size]);
    for _ in 0..2 {
        let mut result = [Val::Bool(false)];
        func.call(&mut store, std::slice::from_ref(&value), &mut result).unwrap();
        assert!(result[0] == value);
    }
}

/// Runs a call of a program that has no world.
fn inferred(packages: Packages, text: &str, call: &str) -> Result<String, String> {
    let program = abel_session::Program::new(&build(packages, text)?).unwrap();
    let result = program.call(call, None).map_err(|e| format!("{e:?}"))?;
    Ok(result.unwrap_or_default())
}

#[test]
fn a_program_without_a_world_can_export_data() {
    let text = "
(defrecord LineItem [^string name ^(Option s64) cents])
(defvariant Discount (none-off) (fixed [^s64 cents ^string why]))
(defvariant Direction (left) (right))
(defn ^:export item [name] (->LineItem name (some 5)))
(defn ^:export names [^(Array LineItem) all] (array (:name (nth all 1))))
(defn ^:export fix [^Discount d ^Direction to]
  (tuple (match d (none-off) (fixed 1 \"new\") other other) to))";
    let run = |call: &str| inferred(Packages::default(), text, call).unwrap();
    assert_eq!(run("item(\"a, (b\")"), "{name: \"a, (b\", cents: some(5)}");
    assert_eq!(
        run("names([{name: \"a\", cents: none}, {name: \"b\", cents: some(1)}])"),
        "[\"b\"]"
    );
    assert_eq!(run("fix(none-off, left)"), "(fixed((1, \"new\")), left)");
    for (text, message) in [
        ("(defn ^:export f [] (fn [^s64 x] x))", "functions can't be passed"),
        (
            "(defvariant L (nil) (cons [^s64 first ^L rest])) (defn ^:export f ^L [] (nil))",
            "`L` contains itself",
        ),
        (
            "(defrecord A [^s64 ok?]) (defn ^:export f ^s64 [^A a] 1)",
            "`ok?` isn't a valid WIT name",
        ),
        ("(defn ^:export f ^s64 [^unit a] 1)", "no `unit` values"),
    ] {
        let error = build(Packages::default(), text).unwrap_err();
        assert!(error.contains(message), "{text}: {error}");
    }
    // Types that come from WIT keep their definitions.
    let text = "(ns app (:require [\"demo:echo/types\" :as t]))
(defrecord point [^t/color c])
(defn ^:export f ^point [^t/point p ^t/color c] (->point c))";
    let result = inferred(packages(None), text, "f({x: 1, label: \"\", tags: []}, green)");
    assert_eq!(result.unwrap(), "{c: green}");
}

/// The component must be what the project's WIT describes.
#[test]
fn a_component_with_another_type_is_refused() {
    let wit = |ty: &str| {
        format!(
            "package demo:app; interface api {{ get: func() -> {ty}; }} world w {{ export api; }}"
        )
    };
    let provider = Packages::parse(&wit("s64"), Some("w")).unwrap();
    let provider = build(provider, "(defn ^:export get [] 5)").unwrap();
    let packages = Packages::parse(&wit("string"), None).unwrap();
    let mut session = Session::new(Box::new(NoLoader), packages).unwrap();
    session.host().add("api", &provider).unwrap();
    let error = eval(&mut session, "(ns user (:require [\"demo:app/api\" :as api])) (api/get)");
    let error = error.unwrap_err();
    assert!(error.contains("has another type than the project's WIT says"), "{error}");
    assert!(error.contains("func() -> string") && error.contains("func() -> s64"), "{error}");
}

/// Every import is replaced by a function that returns its arguments. No component runs.
#[test]
fn replaced_imports_take_and_return_everything() {
    let mut session = session();
    eval(&mut session, REQUIRE).unwrap();
    // These were compiled before anything was replaced.
    let (mut before, mut fakes, mut calls) = (String::new(), String::new(), String::new());
    let mut generator = Generator(0x0123_4567_89ab_cdef);
    for (name, ty) in functions(&Engine::default(), &RUST, ECHO) {
        let names: Vec<_> = (0..ty.params().len()).map(|i| format!("p{i}")).collect();
        let result = match &names[..] {
            [] => "unit".to_owned(),
            [one] => one.clone(),
            all => format!("(tuple {})", all.join(" ")),
        };
        let params = names.join(" ");
        before += &format!("(defn call-{name} [{params}] (echo/{name} {params}))\n");
        fakes += &format!("echo/{name} (fn [{params}] {result})\n");
        for _ in 0..3 {
            let args: Vec<_> = ty.params().map(|(_, ty)| generator.value(&ty)).collect();
            let args: String = args.iter().map(|value| format!(" {}", write(value))).collect();
            let expected = match ty.params().len() {
                0 => "unit".to_owned(),
                1 => args.clone(),
                _ => format!("(tuple {args})"),
            };
            calls += &format!("(assert (= (call-{name}{args}) {expected}))\n");
        }
    }
    eval(&mut session, &before).unwrap();
    eval(&mut session, &format!("(with-redefs [{fakes}] {calls})")).unwrap();
    let error = eval(&mut session, "(call-same-text \"\")").unwrap_err();
    assert!(error.contains("nothing implements"), "{error}");
}

#[test]
fn replacing_imports() {
    let mut session = session();
    session.host().add("echo", &RUST).unwrap();
    let s = &mut session;
    eval(s, REQUIRE).unwrap();
    eval(s, "(defn twice [x] (str (echo/same-text x) (echo/same-text x)))").unwrap();
    assert_eq!(eval(s, "(twice \"a\")").unwrap(), "\"aa\" : string");
    // They can keep values, nest, and be passed around.
    let text = "(let [mark (str \"<\" \">\") log (atom [])]
        (with-redefs [echo/same-text (fn [x] (swap! log conj x) (str mark x))]
          (let [outer (twice \"a\")
                inner (with-redefs [echo/same-text (fn [x] \"i\")] (twice \"b\"))]
            [outer inner (twice \"c\") (str (count @log))])))";
    let all = "[\"<>a<>a\" \"ii\" \"<>c<>c\" \"4\"] : (Vec string)";
    assert_eq!(eval(s, text).unwrap(), all);
    assert_eq!(eval(s, "(twice \"a\")").unwrap(), "\"aa\" : string");
    // `?` returns from the function around it, and what was replaced comes back.
    let text = "(defn leave [^(Result s64 s64) a]
        (let [n (with-redefs [echo/same-text (fn [x] \"new\")]
                  (let [x (? a)] (tuple x (echo/same-text \"old\"))))]
          (ok n)))";
    eval(s, text).unwrap();
    let text = "(tuple (leave (err 5)) (echo/same-text \"old\") (leave (ok 1)))";
    let expected = "(tuple (err 5) \"old\" (ok (tuple 1 \"new\")))";
    assert!(eval(s, text).unwrap().starts_with(expected));
    // The functions are evaluated before any is in place.
    let text = "(with-redefs [echo/same-text (fn [x] \"new\")
                              echo/same-small (let [was (echo/same-text \"old\")]
                                                (fn [n] (if (= was \"old\") n 0)))]
                  (echo/same-small 7))";
    assert_eq!(eval(s, text).unwrap(), "7 : s8");
    // A trap ends the replacement as well.
    let text =
        "(with-redefs [echo/same-text (fn [x] (assert (= x \"\") \"empty\") x)] (twice \"a\"))";
    let error = eval(s, text).unwrap_err();
    assert!(error.contains("the assertion failed: empty"), "{error}");
    assert_eq!(eval(s, "(twice \"a\")").unwrap(), "\"aa\" : string");
}

/// It means the same in a component, though it is made for tests.
#[test]
fn replacing_imports_in_a_component() {
    let relay = std::fs::read_to_string(directory().join("relay.abel")).unwrap();
    let plain = "[value] (echo/same-text value))";
    let replaced = "[value]
      (let [mark (str value \"!\")
            inside (with-redefs [echo/same-text (fn [x] (str mark x))] (echo/same-text value))]
        (str inside \" \" (echo/same-text value))))";
    assert!(relay.contains(plain));
    let bytes = build(packages(Some("relayed")), &relay.replace(plain, replaced)).unwrap();
    let mut host = Host::new(&Engine::default());
    host.add("echo", &RUST).unwrap();
    let (mut store, instance) = start(&host, &bytes);
    let func = export(&mut store, &instance, RELAY, "same-text");
    for _ in 0..3 {
        let mut results = [Val::Bool(false)];
        func.call(&mut store, &[Val::String("a".into())], &mut results).unwrap();
        assert_eq!(results[0], Val::String("a!a a".into()));
    }
}

/// As in a map that is made with `assoc`, the last value of a key counts.
#[test]
fn keys_that_occur_twice() {
    let entry = |key: &str, n| (Val::String(key.into()), Val::S64(n));
    let value = Val::Map(vec![entry("a", 1), entry("b", 2), entry("a", 3)]);
    let (mut store, func) = limited(&ABEL, ECHO, "same-counts", 2 << 16);
    let mut result = [Val::Bool(false)];
    func.call(&mut store, std::slice::from_ref(&value), &mut result).unwrap();
    assert_eq!(sorted(&result[0]), Val::Map(vec![entry("a", 3), entry("b", 2)]));

    let mut session = session();
    let mut linker = session.host().linker.instance(ECHO).unwrap();
    for (name, _) in functions(&Engine::default(), &ABEL, ECHO) {
        let value = value.clone();
        let give = move |_: wasmtime::StoreContextMut<_>, _, _: &[Val], results: &mut [Val]| {
            results[0] = value.clone();
            Ok(())
        };
        linker.func_new(&name, give).unwrap();
    }
    eval(&mut session, REQUIRE).unwrap();
    let found = eval(&mut session, "(= (echo/same-counts {}) {\"a\" 3 \"b\" 2})");
    assert_eq!(found.unwrap(), "true : bool");
}

#[test]
fn maps_without_a_world() {
    let build = |text: &str| build(Packages::parse("package a:b;", None).unwrap(), text);
    let text = "(ns app)
        (defrecord Event [^string kind ^(Map string string) attributes])
        (defn ^:export kinds ^(Map string u32) [^(Array Event) events]
          (reduce (fn [^(Map string u32) all event] (assoc all (:kind event) 1)) {} events))";
    let text = wasmprinter::print_bytes(build(text).unwrap_or_else(|e| panic!("{e}"))).unwrap();
    assert!(text.contains("(map string u32)"), "{text}");
    for (ty, reason) in [
        ("(Map f64 string)", "characters or strings, not `f64`"),
        ("(Map (Tuple u8 u8) string)", "pass an `Array` of tuples"),
        ("(Map string (Fn [] unit))", "functions can't be passed"),
    ] {
        let error = build(&format!("(ns app) (defn ^:export f [^{ty} m] unit)")).unwrap_err();
        assert!(error.contains(reason), "{error}");
    }
    let wit = "package a:b; interface i { resource r; f: func(all: map<string, r>); }
        world w { import i; }";
    let text = "(ns app (:require [\"a:b/i\" :as i])) (defn g [x] (i/f x))";
    let error = failure(wit, text);
    assert!(error.contains("maps of resources, streams or futures aren't supported"), "{error}");
}

fn failure(wit: &str, text: &str) -> String {
    build(Packages::parse(wit, Some("w")).unwrap(), text).unwrap_err()
}

/// Prints how long calls with maps take, and the same with lists of tuples.
#[test]
#[ignore = "a measurement"]
fn maps_and_lists() {
    const WIT: &str = "package demo:decide;
interface maps {
  record event { kind: string, attributes: map<string, string> }
  ignore: func(state: map<string, string>, events: list<event>) -> u32;
  find: func(state: map<string, string>, events: list<event>) -> u32;
}
interface lists {
  record event { kind: string, attributes: list<tuple<string, string>> }
  ignore: func(state: list<tuple<string, string>>, events: list<event>) -> u32;
  find: func(state: list<tuple<string, string>>, events: list<event>) -> u32;
}
world provider { export maps; export lists; }
world app { import maps; import lists; export run: func(what: u32, entries: u32, times: u32) -> u32; }";
    let provider = "(ns provider (:require [\"demo:decide/maps\" :as m] [\"demo:decide/lists\" :as l]))
        (defn ^{:export \"demo:decide/maps#ignore\"} ignore-maps [state events] (u32 (count events)))
        (defn ^{:export \"demo:decide/lists#ignore\"} ignore-lists [state events] (u32 (count events)))
        (defn size ^u32 [^(Option string) found]
          (match found (some text) (u32 (count (bytes text))) (none) 0))
        (defn ^{:export \"demo:decide/maps#find\"} find-maps [state events]
          (reduce (fn [^u32 n event] (+ n (size (get (:attributes event) \"attribute 2\"))))
            (size (get state \"attribute 2\")) events))
        (defn look ^(Option string) [^(Array (Tuple string string)) all ^string key]
          (loop [i 0]
            (if (= i (count all))
              (none)
              (match (nth all i) (tuple k v) (if (= k key) (some v) (recur (inc i)))))))
        (defn ^{:export \"demo:decide/lists#find\"} find-lists [state events]
          (reduce (fn [^u32 n event] (+ n (size (look (:attributes event) \"attribute 2\"))))
            (size (look state \"attribute 2\")) events))";
    let app = "(ns app (:require [\"demo:decide/maps\" :as m] [\"demo:decide/lists\" :as l]))
        (defn entries ^(Array (Tuple string string)) [^u32 n]
          (into (array) (map (fn [i] (tuple (str \"attribute \" i) (str \"value \" i))) (range 0 (s64 n)))))
        (defn repeat-call ^u32 [^u32 times ^(Fn [] u32) f]
          (loop [i 0 last 0] (if (= i (s64 times)) (u32 last) (recur (inc i) (s64 (f))))))
        (defn ^:export run [what n times]
          (let [list (entries n)
                map-of-all (into {} list)
                lists (into (array) (map (fn [_] (l/->event \"created\" list)) (range 0 10)))
                maps (into (array) (map (fn [_] (m/->event \"created\" map-of-all)) (range 0 10)))]
            (cond
              (= what 0) (repeat-call times (fn [] (l/ignore list lists)))
              (= what 1) (repeat-call times (fn [] (m/ignore map-of-all maps)))
              (= what 2) (repeat-call times (fn [] (l/find list lists)))
              :else (repeat-call times (fn [] (m/find map-of-all maps))))))";
    let part = |world, text| {
        build(Packages::parse(WIT, Some(world)).unwrap(), text).unwrap_or_else(|e| panic!("{e}"))
    };
    let engine = Engine::new(wasmtime::Config::new().consume_fuel(true)).unwrap();
    let mut host = Host::new(&engine);
    host.add("provider", &part("provider", provider)).unwrap();
    let component = host.join(Some(&part("app", app))).unwrap();
    let mut store = Store::new(&engine, ());
    store.set_fuel(u64::MAX).unwrap();
    let instance = Linker::new(&engine).instantiate(&mut store, &component).unwrap();
    let run = instance.get_typed_func::<(u32, u32, u32), (u32,)>(&mut store, "run").unwrap();
    for entries in [4, 20, 200] {
        for (what, name) in
            (0..).zip(["lists, ignored", "maps, ignored", "lists, one found", "maps, one found"])
        {
            let times = 2000 / entries;
            // Other programs only ever make this slower.
            let mut measure = |times| {
                let mut best = (f64::MAX, 0);
                for _ in 0..15 {
                    let (start, fuel) = (std::time::Instant::now(), store.get_fuel().unwrap());
                    run.call(&mut store, (what, entries, times)).unwrap();
                    let time = start.elapsed().as_secs_f64() * 1e6;
                    best = (best.0.min(time), fuel - store.get_fuel().unwrap());
                }
                best
            };
            let (setup, all) = (measure(0), measure(times));
            println!(
                "{entries} entries, {name}: {:.1} µs, {} instructions",
                (all.0 - setup.0) / f64::from(times),
                (all.1 - setup.1) / u64::from(times)
            );
        }
    }
}
