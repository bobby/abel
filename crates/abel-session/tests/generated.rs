//! Passes values of generated types through a component in Rust, whose source is generated too.

use abel_compiler::{Compiler, NoLoader};
use abel_session::wasi::Wasi;
use abel_session::{Error, Host, Session};
use abel_syntax::read_all;
use abel_wit::Packages;
use std::fmt::Write;
use std::path::Path;
use std::process::Command;
use std::sync::LazyLock;
use wasmtime::component::types::{ComponentFunc, ComponentItem};
use wasmtime::component::{Component, Func, Instance, Val};
use wasmtime::{Engine, Store};
use wit_component::ComponentEncoder;

mod values;

use values::{Generator, sorted};

const SOURCE: &str = "demo:generated/source";
const RELAY: &str = "demo:generated/relay";

enum Ty {
    /// The names of a scalar or `string` in WIT and Rust.
    Plain(&'static str, &'static str),
    List(Box<Ty>),
    Option(Box<Ty>),
    Result(Option<Box<Ty>>, Option<Box<Ty>>),
    Tuple(Vec<Ty>),
    Map(Box<Ty>, Box<Ty>),
    /// The number of a definition.
    Named(usize),
}

enum Def {
    Record(Vec<Ty>),
    Variant(Vec<Option<Ty>>),
    Enum(usize),
    Flags(usize),
}

const PLAIN: [(&str, &str); 13] = [
    ("bool", "bool"),
    ("s8", "i8"),
    ("u8", "u8"),
    ("s16", "i16"),
    ("u16", "u16"),
    ("s32", "i32"),
    ("u32", "u32"),
    ("s64", "i64"),
    ("u64", "u64"),
    ("f32", "f32"),
    ("f64", "f64"),
    ("char", "char"),
    ("string", "String"),
];

/// Sizes where the layout changes.
const FLAGS: [usize; 7] = [1, 7, 8, 9, 16, 17, 32];

struct Program {
    defs: Vec<Def>,
    functions: Vec<Vec<Ty>>,
}

static PROGRAM: LazyLock<Program> = LazyLock::new(|| {
    let random = &mut Generator(0x9e37_79b9_7f4a_7c15);
    let mut defs: Vec<_> = FLAGS.map(Def::Flags).into();
    defs.extend([3, 256, 257].map(Def::Enum));
    for _ in 0..14 {
        let count = 1 + random.below(5);
        defs.push(match random.below(2) {
            0 => Def::Record((0..count).map(|_| ty(random, defs.len(), 2)).collect()),
            _ => {
                // An enum would be the same without any data.
                let mut cases = vec![Some(ty(random, defs.len(), 2))];
                for _ in 0..count {
                    let has_data = random.below(3) > 0;
                    cases.push(has_data.then(|| ty(random, defs.len(), 2)));
                }
                Def::Variant(cases)
            }
        });
    }
    // Each definition by itself, some in lists, and then anything.
    let mut functions: Vec<_> = (0..defs.len()).map(|i| vec![Ty::Named(i)]).collect();
    functions.extend((0..defs.len()).step_by(2).map(|i| vec![Ty::List(Box::new(Ty::Named(i)))]));
    functions.extend((0..20).map(|_| {
        let count = 1 + random.below(4);
        (0..count).map(|_| ty(random, defs.len(), 3)).collect()
    }));
    Program { defs, functions }
});

/// Generates a type that can use the first `known` definitions.
fn ty(random: &mut Generator, known: usize, depth: usize) -> Ty {
    let plain = |random: &mut Generator| {
        let (wit, rust) = PLAIN[random.below(PLAIN.len())];
        Ty::Plain(wit, rust)
    };
    if depth == 0 {
        return plain(random);
    }
    let part = |random: &mut Generator| Box::new(ty(random, known, depth - 1));
    let maybe = |random: &mut Generator| (random.below(3) > 0).then(|| part(random));
    match random.below(9) {
        0 | 1 => plain(random),
        2 => Ty::List(part(random)),
        3 => Ty::Option(part(random)),
        4 => Ty::Result(maybe(random), maybe(random)),
        5 => {
            let count = 1 + random.below(4);
            Ty::Tuple((0..count).map(|_| ty(random, known, depth - 1)).collect())
        }
        6 => {
            let (wit, rust) = loop {
                // WIT doesn't allow floats.
                match PLAIN[random.below(PLAIN.len())] {
                    ("f32" | "f64", _) => {}
                    found => break found,
                }
            };
            Ty::Map(Box::new(Ty::Plain(wit, rust)), part(random))
        }
        _ => Ty::Named(random.below(known)),
    }
}

fn join(all: impl Iterator<Item = String>) -> String {
    all.collect::<Vec<_>>().join(", ")
}

impl Ty {
    fn wit(&self) -> String {
        let part = |ty: &Option<Box<Ty>>| ty.as_ref().map_or("_".into(), |ty| ty.wit());
        match self {
            Ty::Plain(name, _) => name.to_string(),
            Ty::List(item) => format!("list<{}>", item.wit()),
            Ty::Option(some) => format!("option<{}>", some.wit()),
            Ty::Map(key, value) => format!("map<{}, {}>", key.wit(), value.wit()),
            Ty::Result(None, None) => "result".into(),
            Ty::Result(Some(ok), None) => format!("result<{}>", ok.wit()),
            Ty::Result(ok, err) => format!("result<{}, {}>", part(ok), part(err)),
            Ty::Tuple(parts) => format!("tuple<{}>", join(parts.iter().map(Ty::wit))),
            Ty::Named(index) => format!("t{index}"),
        }
    }

    fn rust(&self) -> String {
        let part = |ty: &Option<Box<Ty>>| ty.as_ref().map_or("()".into(), |ty| ty.rust());
        match self {
            Ty::Plain(_, name) => name.to_string(),
            Ty::List(item) => format!("Vec<{}>", item.rust()),
            Ty::Option(some) => format!("Option<{}>", some.rust()),
            Ty::Map(key, value) => {
                format!("wit_bindgen::rt::Map<{}, {}>", key.rust(), value.rust())
            }
            Ty::Result(ok, err) => format!("Result<{}, {}>", part(ok), part(err)),
            Ty::Tuple(parts) => {
                format!("({})", parts.iter().map(|ty| ty.rust() + ",").collect::<String>())
            }
            Ty::Named(index) => format!("T{index}"),
        }
    }

    /// Writes a value of this type as Abel does.
    fn write(&self, value: &Val) -> String {
        let payload = |ty: &Option<Box<Ty>>, value: &Option<Box<Val>>| match (ty, value) {
            (Some(ty), Some(value)) => ty.write(value),
            _ => "unit".into(),
        };
        match (self, value) {
            (Ty::Plain(..), _) => plain(value),
            (Ty::List(item), Val::List(items)) => {
                format!("(array{})", spaced(items.iter().map(|value| item.write(value))))
            }
            (Ty::Map(key, item), Val::Map(entries)) => {
                let entries = entries.iter();
                let entries = entries.map(|(k, v)| format!("{} {}", key.write(k), item.write(v)));
                format!("{{{}}}", entries.collect::<Vec<_>>().join(" "))
            }
            (Ty::Option(_), Val::Option(None)) => "(none)".into(),
            (Ty::Option(ty), Val::Option(Some(value))) => format!("(some {})", ty.write(value)),
            (Ty::Result(ty, _), Val::Result(Ok(value))) => format!("(ok {})", payload(ty, value)),
            (Ty::Result(_, ty), Val::Result(Err(value))) => format!("(err {})", payload(ty, value)),
            (Ty::Tuple(types), Val::Tuple(values)) => {
                let parts = types.iter().zip(values).map(|(ty, value)| ty.write(value));
                format!("(tuple{})", spaced(parts))
            }
            (Ty::Named(index), _) => match (&PROGRAM.defs[*index], value) {
                (Def::Record(types), Val::Record(fields)) => {
                    let parts = types.iter().zip(fields).map(|(ty, (_, value))| ty.write(value));
                    format!("(g/->t{index}{})", spaced(parts))
                }
                (Def::Variant(types), Val::Variant(name, value)) => {
                    let case: usize = name.rsplit_once('c').unwrap().1.parse().unwrap();
                    let parts = types[case].iter().zip(value);
                    let parts = parts.map(|(ty, value)| ty.write(value));
                    format!("(g/{name}{})", spaced(parts))
                }
                (Def::Enum(_), Val::Enum(name)) => format!("(g/{name})"),
                (Def::Flags(_), Val::Flags(names)) => {
                    let names = names.iter().map(|name| format!(":{name}"));
                    format!("(g/->t{index}{})", spaced(names))
                }
                _ => panic!("unexpected value {value:?}"),
            },
            _ => panic!("unexpected value {value:?}"),
        }
    }
}

fn spaced(parts: impl Iterator<Item = String>) -> String {
    parts.map(|part| format!(" {part}")).collect()
}

fn plain(value: &Val) -> String {
    let kind = match value {
        Val::Bool(v) => return v.to_string(),
        Val::S8(v) => return v.to_string(),
        Val::U8(v) => return v.to_string(),
        Val::S16(v) => return v.to_string(),
        Val::U16(v) => return v.to_string(),
        Val::S32(v) => return v.to_string(),
        Val::U32(v) => return v.to_string(),
        Val::S64(v) => return v.to_string(),
        Val::U64(v) => return v.to_string(),
        Val::Float32(v) => return format!("{v:?}"),
        Val::Float64(v) => return format!("{v:?}"),
        Val::Char(c) => abel_syntax::Kind::Char(*c),
        Val::String(text) => abel_syntax::Kind::String(text.as_str().into()),
        _ => panic!("unexpected value {value:?}"),
    };
    let file = abel_syntax::Sources::default().add("", "");
    let span = abel_syntax::Span { file, start: 0, end: 0 };
    abel_syntax::Form::new(kind, span).to_string()
}

/// The names of the parameters of a function, their types, and the type of its result.
fn signature(params: &[Ty], show: fn(&Ty) -> String, tuple: [&str; 2]) -> (String, String) {
    let all = join(params.iter().enumerate().map(|(i, ty)| format!("p{i}: {}", show(ty))));
    let types = join(params.iter().map(show));
    let ret = if params.len() == 1 { types } else { format!("{}{types}{}", tuple[0], tuple[1]) };
    (all, ret)
}

fn wit() -> String {
    let mut types = String::new();
    for (index, def) in PROGRAM.defs.iter().enumerate() {
        let names = |count| join((0..count).map(|i| format!("t{index}c{i}")));
        let text = match def {
            Def::Record(fields) => {
                let fields = fields.iter().enumerate().map(|(i, ty)| format!("f{i}: {}", ty.wit()));
                format!("record t{index} {{ {} }}", join(fields))
            }
            Def::Variant(cases) => {
                let cases = cases.iter().enumerate().map(|(i, ty)| match ty {
                    Some(ty) => format!("t{index}c{i}({})", ty.wit()),
                    None => format!("t{index}c{i}"),
                });
                format!("variant t{index} {{ {} }}", join(cases))
            }
            Def::Enum(count) => format!("enum t{index} {{ {} }}", names(*count)),
            Def::Flags(count) => format!("flags t{index} {{ {} }}", names(*count)),
        };
        writeln!(types, "  {text}").unwrap();
    }
    let mut functions = String::new();
    for (index, params) in PROGRAM.functions.iter().enumerate() {
        let (params, ret) = signature(params, Ty::wit, ["tuple<", ">"]);
        writeln!(functions, "  same{index}: func({params}) -> {ret};").unwrap();
    }
    let names = join((0..PROGRAM.defs.len()).map(|i| format!("t{i}")));
    format!(
        "package demo:generated;
interface source {{
{types}{functions}}}
interface relay {{
  use source.{{{names}}};
{functions}}}
world rust {{ export source; }}
world abel {{ import source; export relay; }}
"
    )
}

/// Every function returns its arguments.
static RUST: LazyLock<Vec<u8>> = LazyLock::new(|| {
    let mut functions = String::new();
    for (index, params) in PROGRAM.functions.iter().enumerate() {
        let names = join((0..params.len()).map(|i| format!("p{i}")));
        let (params, ret) = signature(params, Ty::rust, ["(", ")"]);
        writeln!(functions, "    fn same{index}({params}) -> {ret} {{ ({names}) }}").unwrap();
    }
    let source = format!(
        "#![allow(unused_parens)]
use exports::demo::generated::source::*;
wit_bindgen::generate!({{ path: \"wit\", world: \"rust\" }});
struct Component;
export!(Component);
impl Guest for Component {{
{functions}}}
"
    );
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let (target, echo) = (root.join("target/components"), root.join("tests/components/echo"));
    let directory = target.join("generated-source");
    // Cargo compares times, so files that are the same stay.
    let write = |name: &str, text: String| {
        let path = directory.join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        if std::fs::read_to_string(&path).ok().as_ref() != Some(&text) {
            std::fs::write(path, text).unwrap();
        }
    };
    for name in ["Cargo.toml", "Cargo.lock"] {
        let text = std::fs::read_to_string(echo.join(name)).unwrap();
        write(name, text.replace("name = \"echo\"", "name = \"generated\""));
    }
    write("wit/generated.wit", wit());
    write("src/lib.rs", source);
    let status = Command::new(env!("CARGO"))
        .args(["build", "--quiet", "--release", "--locked", "--target", "wasm32-unknown-unknown"])
        .current_dir(&directory)
        .env("CARGO_TARGET_DIR", &target)
        .env_remove("RUSTFLAGS")
        .status()
        .unwrap();
    assert!(status.success(), "try `rustup target add wasm32-unknown-unknown`");
    let module = target.join("wasm32-unknown-unknown/release/generated.wasm");
    let module = std::fs::read(module).unwrap();
    ComponentEncoder::default().validate(true).module(&module).unwrap().encode().unwrap()
});

/// A component in Abel that passes everything on to the one in Rust.
fn relay() -> Vec<u8> {
    let packages = Packages::parse(&wit(), Some("abel")).unwrap();
    let mut text = format!("(ns relay (:require [\"{SOURCE}\" :as g]))\n");
    for (index, params) in PROGRAM.functions.iter().enumerate() {
        let names = spaced((0..params.len()).map(|i| format!("p{i}")));
        writeln!(text, "(defn ^:export same{index} [{names}] (g/same{index}{names}))").unwrap();
    }
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(packages.clone()));
    let built = compiler.load_file("relay.abel", &text).and_then(|_| packages.build(&compiler));
    let show = |errors| Error::Compile(errors).render(&compiler.sources, false);
    built.map_err(show).unwrap_or_else(|e| panic!("{e}")).bytes
}

fn functions(engine: &Engine, bytes: &[u8], interface: &str) -> Vec<ComponentFunc> {
    let ty = Component::new(engine, bytes).unwrap().component_type();
    let found = ty.get_export(engine, interface).map(|item| item.ty);
    let Some(ComponentItem::ComponentInstance(instance)) = found else { panic!("no {interface}") };
    let function = |index| match instance.get_export(engine, &format!("same{index}")) {
        Some(item) => match item.ty {
            ComponentItem::ComponentFunc(ty) => ty,
            other => panic!("same{index} is {other:?}"),
        },
        None => panic!("no same{index}"),
    };
    (0..PROGRAM.functions.len()).map(function).collect()
}

/// Starts the components together.
fn start(host: &Host) -> (Store<Wasi>, Instance) {
    let mut store = host.store();
    let instance = host.instantiate(&mut store, &host.join(None).unwrap()).unwrap();
    (store, instance)
}

fn export(store: &mut Store<Wasi>, instance: &Instance, interface: &str, name: &str) -> Func {
    let interface = instance.get_export_index(&mut *store, None, interface).unwrap();
    let index = instance.get_export_index(&mut *store, Some(&interface), name).unwrap();
    instance.get_func(store, index).unwrap()
}

#[test]
fn components_pass_generated_types() {
    let engine = Engine::default();
    let relay = relay();
    let mut host = Host::new(&engine);
    host.add("rust", &RUST).unwrap();
    host.add("abel", &relay).unwrap();
    let (mut store, instance) = start(&host);
    let mut random = Generator(0x2545_f491_4f6c_dd1d);
    for (index, ty) in functions(&engine, &relay, RELAY).into_iter().enumerate() {
        let func = export(&mut store, &instance, RELAY, &format!("same{index}"));
        for _ in 0..40 {
            let args: Vec<_> = ty.params().map(|(_, ty)| random.value(&ty)).collect();
            let mut results = [Val::Bool(false)];
            func.call(&mut store, &args, &mut results)
                .unwrap_or_else(|e| panic!("same{index} {args:?}: {e:?}"));
            let expected = if args.len() == 1 { args[0].clone() } else { Val::Tuple(args.clone()) };
            assert_eq!(sorted(&results[0]), sorted(&expected), "same{index}");
        }
    }
}

/// The same in a session, where values are also written, read and compared.
#[test]
fn a_session_passes_generated_types() {
    let engine = Engine::default();
    let options =
        abel_compiler::emit::Options { checked: true, fault: None, names: false, naive: false };
    let packages = Packages::parse(&wit(), None).unwrap();
    let mut session = Session::with_options(Box::new(NoLoader), packages, options).unwrap();
    session.host().add("rust", &RUST).unwrap();
    let mut eval = |text: &str| {
        let file = session.compiler.sources.add("test", text);
        let mut last = String::new();
        for form in read_all(file, text).unwrap() {
            let result = session.eval(&form);
            session.check_memory().unwrap_or_else(|e| panic!("{text}: {e}"));
            let show = |e: Error| panic!("{text}: {}", e.render(&session.compiler.sources, false));
            last = result.unwrap_or_else(show).typed();
        }
        last
    };
    eval(&format!("(ns user (:require [\"{SOURCE}\" :as g]))"));
    let flags = "(let [f (g/->t3 :t3c0 :t3c8)]
                   (str (:t3c0 f) (:t3c1 f) (assoc f :t3c0 false :t3c1 (:t3c8 f)) (= f f)))";
    let expected = "\"truefalse(->t3 :t3c1 :t3c8)true\" : string";
    assert_eq!(eval(flags), expected);
    let error = "(match (read-string \"(->t3 :t3c0 :x)\")
                   (ok f) (:message (->ReadError (str (= f (g/->t3))) 0 0))
                   (err e) (:message e))";
    assert_eq!(eval(error), "\"there is no flag `:x`\" : string");
    let mut random = Generator(0x9e37_79b9_7f4a_7c15);
    for (index, ty) in functions(&engine, &RUST, SOURCE).into_iter().enumerate() {
        let types = &PROGRAM.functions[index];
        for _ in 0..4 {
            let args: Vec<_> = ty.params().map(|(_, ty)| random.value(&ty)).collect();
            let args = types.iter().zip(&args).map(|(ty, value)| ty.write(value));
            let args = spaced(args);
            let expected =
                if types.len() == 1 { args.trim().into() } else { format!("(tuple{args})") };
            let found = eval(&format!("(def x (g/same{index}{args})) x"));
            let (value, _) = found.rsplit_once(" : ").unwrap();
            // Printing may leave out some of a long value, and maps have no order.
            if value.contains("#<") || value.contains('{') {
                assert_eq!(eval(&format!("(= x {expected})")), "true : bool", "same{index}");
            } else {
                assert_eq!(value, expected, "same{index}");
            }
            let same = "(match (read-string (pr-str x)) (ok y) (= x y) (err _) false)";
            assert_eq!(eval(same), "true : bool", "same{index}{args}");
        }
    }
}
