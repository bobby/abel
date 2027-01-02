//! Runs each file in `tests/corpus` in several ways: form by form in a session, and
//! compiled as a whole to a module, with and without borrowing, and, if all results are scalars, to a component.
//! All must give the expected results, and leave nothing behind in memory.
//!
//! A line that starts with `;=>` says what the form above it gives: a value with its
//! type, `error: ...` or `trap: ...`. Forms without one are definitions that must work.

mod cases;

use abel_compiler::emit::{self, Options};
use abel_compiler::{Compiler, NoLoader, State, Type, TypeKind, runtime};
use abel_session::{Error, Evaluated, MacroHost, Outcome, Program, Session, Value, explain, heap};
use abel_syntax::Sources;
use abel_wit::Packages;
use cases::{Case, describe, is_definition, parse, read};
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::{AtomicI32, Ordering::SeqCst};
use wasmtime::{Engine, Instance, Linker, Module, Store, Val, component};

const CHECKED: Options = Options { checked: true, fault: None, names: false, naive: false };

fn session_results(cases: &[Case]) -> Vec<String> {
    let mut session =
        Session::with_options(Box::new(NoLoader), Packages::default(), CHECKED).unwrap();
    (cases.iter())
        .map(|case| {
            let form = read(&mut session.compiler.sources, &case.source);
            let result = match session.eval(&form) {
                Ok(_) if is_definition(case) => "defined".to_owned(),
                Ok(evaluated) => {
                    check_readable(&evaluated);
                    evaluated.typed()
                }
                Err(error) => describe(&error),
            };
            match session.check_memory() {
                Ok(()) => result,
                Err(problems) => format!("{result}, but in memory: {problems}"),
            }
        })
        .collect()
}

/// The same, but each form is first tried in ways that fail at their very end. That must leave no
/// trace, except for what expressions did to atoms, arrays and lazy values. Those that change what
/// later ones give aren't tried.
fn results_after_failures(cases: &[Case]) -> Vec<String> {
    let mut session =
        Session::with_options(Box::new(NoLoader), Packages::default(), CHECKED).unwrap();
    let eval = |session: &mut Session, text: &str| {
        let form = read(&mut session.compiler.sources, text);
        session.eval(&form)
    };
    let macros = "(defmacro fail-after [form] (ok `(do ~form (quot 1 0))))
        (defmacro fail-with [form] (ok `(do ~form (def failing (quot 1 0)))))";
    for text in macros.lines() {
        eval(&mut session, text).unwrap_or_else(|e| panic!("{}", describe(&e)));
    }
    let definitions = |session: &Session| -> Vec<String> {
        let state = session.compiler.state();
        let named = state.defs().filter(|(_, def)| def.is_written());
        named.map(|(id, def)| format!("{}: {}", def.name, state.show_definition(id))).collect()
    };
    let changes =
        |case: &Case| ["swap!", "reset!", "(hit)"].iter().any(|name| case.source.contains(name));
    (cases.iter())
        .map(|case| {
            let source = &case.source;
            let failing = match is_definition(case) {
                true => vec![format!("(fail-after {source})"), format!("(fail-with {source})")],
                false if changes(case) => Vec::new(),
                false => vec![format!("(let [result {source}] (quot 1 0))")],
            };
            let snapshot = |session: &mut Session| {
                // An expression can compute a lazy value, which stays.
                let memory = is_definition(case).then(|| session.memory());
                (definitions(session), memory)
            };
            let before = snapshot(&mut session);
            for text in failing {
                if eval(&mut session, &text).is_ok() {
                    return format!("`{text}` works");
                }
                if let Err(problems) = session.check_memory() {
                    return format!("`{text}` leaves in memory: {problems}");
                }
                let after = snapshot(&mut session);
                if before != after {
                    return format!("`{text}` changes {before:?} to {after:?}");
                }
            }
            match eval(&mut session, source) {
                Ok(_) if is_definition(case) => "defined".to_owned(),
                Ok(evaluated) => evaluated.typed(),
                Err(error) => describe(&error),
            }
        })
        .collect()
}

/// What the prompt shows for a value is one form. If it has something that can't be read, the
/// reader says so.
fn check_readable(evaluated: &Evaluated) {
    let shown = evaluated.to_string();
    let read = abel_syntax::read_all(Sources::default().add("shown", &*shown), &shown);
    match (&evaluated.outcome, read) {
        (Outcome::Value(_), Ok(forms)) => assert_eq!(forms.len(), 1, "{shown}"),
        (Outcome::Value(_), Err(_)) => assert!(shown.contains("#<"), "{shown}"),
        (_, forms) => assert!(forms.unwrap().is_empty(), "{shown}"),
    }
}

fn compile(text: &str) -> Result<Compiler, Error> {
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(Packages::wasi()));
    compiler.macros = Box::new(MacroHost::new().unwrap());
    compiler.load_file("corpus", text).map_err(Error::Compile)?;
    Ok(compiler)
}

/// The program with a function `case-N` for each case that isn't a definition, and the
/// results of the cases that must not compile.
fn whole_program(cases: &[Case]) -> (String, Vec<String>) {
    let wrap = |i: usize, case: &Case| format!("(defn ^:export case-{i} [] {})\n", case.source);
    let mut program = String::new();
    let mut results = vec![String::new(); cases.len()];
    for (i, case) in cases.iter().enumerate() {
        if fails(case) {
            // Compile it with the definitions before it.
            let text = match is_definition(case) {
                true => program.clone() + &case.source,
                false => program.clone() + &wrap(i, case),
            };
            results[i] = match compile(&text) {
                Ok(_) => "compiled".to_owned(),
                Err(error) => describe(&error),
            };
        } else if is_definition(case) {
            results[i] = "defined".to_owned();
            program += &case.source;
            program.push('\n');
        } else {
            program += &wrap(i, case);
        }
    }
    (program, results)
}

fn fails(case: &Case) -> bool {
    case.expected.as_ref().is_some_and(|e| e.starts_with("error:"))
}

fn runs(case: &Case) -> bool {
    !fails(case) && !is_definition(case)
}

/// Calls the cases of a program's core module, checking memory after each.
fn module_results(cases: &[Case], compiler: &Compiler, options: Options, results: &mut [String]) {
    let state = compiler.state();
    let exports: Vec<_> = (state.defs())
        .filter(|(_, def)| def.export.is_some())
        .map(|(id, def)| (def.name.clone(), id))
        .collect();
    let output = emit::module(state, &exports, options);
    let engine = Engine::default();
    let module = Module::new(&engine, &output.wasm).unwrap();
    let mut store = Store::new(&engine, ());
    // Tasks need these even if nothing waits for the host.
    let mut linker = Linker::new(&engine);
    let context = Arc::new(AtomicI32::new(0));
    let known = context.clone();
    linker.func_wrap("$root", "[context-get-0]", move || known.load(SeqCst)).unwrap();
    let known = context.clone();
    linker.func_wrap("$root", "[context-set-0]", move |to| known.store(to, SeqCst)).unwrap();
    linker.func_wrap("$root", "[waitable-set-new]", || 1).unwrap();
    linker.func_wrap("$root", "[waitable-set-drop]", |_: i32| ()).unwrap();
    linker.define_unknown_imports_as_traps(&module).unwrap();
    let start = |store: &mut Store<()>| {
        context.store(0, SeqCst);
        let instance = linker.instantiate(&mut *store, &module).unwrap();
        if let Some(initialize) = instance.get_func(&mut *store, "_initialize") {
            initialize.call(&mut *store, &[], &mut []).unwrap();
        }
        instance
    };
    let mut instance = start(&mut store);
    let blocks = |store: &mut Store<()>, instance: &Instance| match instance
        .get_memory(&mut *store, emit::MEMORY)
    {
        Some(memory) => {
            // Everything before the first allocation is static.
            let memory = memory.data(&store);
            runtime::blocks(memory, output.heap_start).unwrap()
        }
        None => Vec::new(),
    };
    // What a lazy value keeps isn't a leak. The session's check knows that.
    let keeps_more = cases.iter().any(|case| case.source.starts_with("(deflazy"));
    for (i, _) in cases.iter().enumerate().filter(|(_, case)| runs(case)) {
        let name = format!("case-{i}");
        let id = exports.iter().find(|(n, _)| *n == name).unwrap().1;
        let ret = &state.signature(id).ret;
        let before = blocks(&mut store, &instance);
        let function = instance.get_func(&mut store, &name).unwrap();
        let mut flat = vec![Val::I32(0); function.ty(&store).results().len()];
        if let Err(error) = function.call(&mut store, &[], &mut flat) {
            let diagnostic = explain(&error, state, &compiler.sources, |_| Some(&output.sites[..]));
            results[i] = describe(&Error::Trap(diagnostic));
            instance = start(&mut store);
            continue;
        }
        let memory = instance.get_memory(&mut store, emit::MEMORY);
        let value = Value::read(state, "user", ret, &flat, memory.map_or(&[], |m| m.data(&store)));
        results[i] = format!("{value} : {}", state.show_result(id));
        if let Some(release) = instance.get_func(&mut store, &format!("release-{name}")) {
            release.call(&mut store, &flat, &mut []).unwrap();
        }
        let after = blocks(&mut store, &instance);
        if let Err(problems) = heap::difference(&before, &after, &output.tags)
            && !keeps_more
        {
            results[i] += &format!(", but in memory: {problems}");
        }
    }
}

/// Runs the cases as exports of a component. Those with results that WIT can't express
/// aren't exported, and get the expected result.
fn component_results(cases: &[Case], program: &str, results: &mut [String]) {
    let render =
        |compiler: &Compiler, errors| Error::Compile(errors).render(&compiler.sources, false);
    let mut compiler = compile(program).unwrap();
    let mut built = Packages::default().build(&compiler);
    if let Err(errors) = &built {
        let mut program = program.to_owned();
        for error in errors {
            let message = &error.message;
            let reasons = [
                "functions can't be",
                "atoms can't be",
                "weak references can't be",
                "tasks can't be",
                "buffers can't be",
                "contains itself",
                "no `unit` values",
                "is empty",
                "it holds functions",
                "use an `Array`",
                "WIT only allows maps",
            ];
            assert!(reasons.iter().any(|reason| message.contains(reason)), "{message}");
            let name = message.split('`').nth(1).unwrap();
            let index: usize = name.strip_prefix("case-").unwrap().parse().unwrap();
            results[index] = cases[index].expected.clone().unwrap();
            program = program.replace(&format!("^:export {name} "), &format!("{name} "));
        }
        compiler = compile(&program).unwrap();
        built = Packages::default().build(&compiler);
    }
    let component = built.unwrap_or_else(|e| panic!("{}", render(&compiler, e)));
    let state = compiler.state();
    let mut running = Program::new(&component.bytes).unwrap();
    // Sessions have the same key for hashes, and so the same order in maps.
    running.host.grants.change = Some(Box::new(|builder| _ = builder.insecure_random_seed(0)));
    let source = Some((state, &compiler.sources, &component.sites[..]));
    for (i, _) in cases.iter().enumerate().filter(|(_, case)| runs(case)) {
        let name = format!("case-{i}");
        let (id, def) = state.defs().find(|(_, def)| def.name == name).unwrap();
        if def.export.is_none() {
            continue;
        }
        let ret = &state.signature(id).ret;
        results[i] = match running.invoke(&name, &[], source) {
            Ok(None) => "unit : unit".to_owned(),
            Ok(Some(value)) => format!("{} : {ret}", show(state, ret, Some(&value))),
            Err(error) => describe(&error),
        };
    }
}

/// Writes a component's value as Abel does, for a type that WIT can express.
fn show(state: &State, ty: &Type, value: Option<&component::Val>) -> String {
    use component::Val as V;
    let scalar = |val: Val| Value::read(state, "", ty, &[val], &[]).to_string();
    let call = |name: &str, args: Vec<String>| {
        format!("({name}{})", args.iter().map(|arg| format!(" {arg}")).collect::<String>())
    };
    let Some(value) = value else { return "unit".to_owned() };
    let val = match value {
        V::Bool(v) => Val::I32((*v).into()),
        V::Char(v) => Val::I32(*v as i32),
        V::S8(v) => Val::I32((*v).into()),
        V::S16(v) => Val::I32((*v).into()),
        V::S32(v) => Val::I32(*v),
        V::S64(v) => Val::I64(*v),
        V::U8(v) => Val::I32((*v).into()),
        V::U16(v) => Val::I32((*v).into()),
        V::U32(v) => Val::I32(*v as i32),
        V::U64(v) => Val::I64(*v as i64),
        V::Float32(v) => Val::F32(v.to_bits()),
        V::Float64(v) => Val::F64(v.to_bits()),
        V::String(text) => {
            let flat = [Val::I32(0), Val::I32(text.len() as i32)];
            return Value::read(state, "", ty, &flat, text.as_bytes()).to_string();
        }
        _ => {
            let Type::Con(con, parts) = ty else { panic!("{value:?} isn't `{ty}`") };
            let tuple = |types: &[Type], values: &[V]| -> Vec<String> {
                types.iter().zip(values).map(|(ty, v)| show(state, ty, Some(v))).collect()
            };
            return match value {
                V::List(items) if items.len() > 100 => panic!("too long to compare"),
                V::List(items) => {
                    call("array", items.iter().map(|v| show(state, &parts[0], Some(v))).collect())
                }
                V::Tuple(values) => call("tuple", tuple(parts, values)),
                V::Map(entries) if entries.len() > 100 => panic!("too long to compare"),
                V::Map(entries) => {
                    let show =
                        |(key, v): &(V, V)| tuple(parts, &[key.clone(), v.clone()]).join(" ");
                    format!("{{{}}}", entries.iter().map(show).collect::<Vec<_>>().join(" "))
                }
                V::Option(None) => call("none", vec![]),
                V::Option(some) => call("some", vec![show(state, &parts[0], some.as_deref())]),
                V::Result(Ok(v)) => call("ok", vec![show(state, &parts[0], v.as_deref())]),
                V::Result(Err(v)) => call("err", vec![show(state, &parts[1], v.as_deref())]),
                V::Record(values) => {
                    let record = state.record(ty).unwrap();
                    let fields = record.iter().zip(values);
                    let args = fields.map(|(field, (_, v))| show(state, &field.ty, Some(v)));
                    call(&state.case_name(con, 0), args.collect())
                }
                V::Enum(name) => call(name, vec![]),
                V::Variant(name, payload) => {
                    let TypeKind::Variant(cases) = &state.type_def(ty.named().unwrap().id).kind
                    else {
                        panic!("`{ty}` isn't a variant")
                    };
                    let case = cases.iter().find(|case| case.name == *name).unwrap();
                    let types: Vec<_> =
                        case.fields.iter().map(|f| f.ty.substitute(parts)).collect();
                    call(
                        name,
                        match (&types[..], payload.as_deref()) {
                            (types @ [_, _, ..], Some(V::Tuple(values))) => tuple(types, values),
                            (types, payload) => {
                                types.iter().map(|ty| show(state, ty, payload)).collect()
                            }
                        },
                    )
                }
                _ => panic!("unexpected value {value:?}"),
            };
        }
    };
    scalar(val)
}

/// The results for each way of running the cases, with its name.
fn run(cases: &[Case]) -> Vec<(&'static str, Vec<String>)> {
    let mut all = vec![
        ("session", session_results(cases)),
        ("session with failures", results_after_failures(cases)),
    ];
    let (program, results) = whole_program(cases);
    let compiler = match compile(&program) {
        Ok(compiler) => compiler,
        Err(error) => {
            all.push(("module", vec![format!("whole program: {}", describe(&error)); cases.len()]));
            return all;
        }
    };
    for (name, naive) in [("module", false), ("naive module", true)] {
        let mut module = results.clone();
        module_results(cases, &compiler, Options { naive, ..CHECKED }, &mut module);
        all.push((name, module));
    }
    let mut component = results;
    component_results(cases, &program, &mut component);
    all.push(("component", component));
    all
}

/// Explains every case with a result that differs from what is expected.
fn failures(name: &str, cases: &[Case], results: &[(&str, Vec<String>)]) -> String {
    let mut report = String::new();
    for (i, case) in cases.iter().enumerate() {
        let expected = case.expected.as_deref().unwrap_or("defined");
        if results.iter().any(|(_, all)| all[i] != expected) {
            report += &format!("{name}:{}: {}\n  expected: {expected}\n", case.line, case.source);
            for (way, all) in results {
                report += &format!("  {way}: {}\n", all[i]);
            }
        }
    }
    report
}

fn check(name: &str, text: &str) -> String {
    let cases = parse(text);
    failures(name, &cases, &run(&cases))
}

#[test]
fn corpus() {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/corpus");
    let mut files: Vec<_> = directory.read_dir().unwrap().map(|e| e.unwrap().path()).collect();
    files.sort();
    assert!(!files.is_empty());
    let check_file = |path: std::path::PathBuf| {
        let name = path.file_name().unwrap().to_str().unwrap();
        check(name, &std::fs::read_to_string(&path).unwrap())
    };
    let report: String = std::thread::scope(|scope| {
        let threads: Vec<_> =
            files.into_iter().map(|path| scope.spawn(|| check_file(path))).collect();
        threads.into_iter().map(|thread| thread.join().unwrap()).collect()
    });
    assert!(report.is_empty(), "\n{report}");
}

/// Components have copies of the library's functions, and their code in place of calls. What goes
/// wrong there is still the fault of the program's own code.
#[test]
fn failures_in_copies_are_explained() {
    let cases = [
        ("(reduce (fn [a b] (+ a b)) items)", "(reduce (fn [a b] (+ a b)) items)"),
        ("(count (map (fn [i] (nth items i)) [0]))", "(nth items i)"),
        ("(transduce (comp (map (fn [i] (nth items i))) (filter even?)) + 0 [1])", "(nth items i)"),
        ("(count (filter (comp even? (fn [x] (quot x 0))) [1]))", "(quot x 0)"),
        ("(count (map (partial-nth items) [0]))", "(nth items i)"),
    ];
    for (body, blamed) in cases {
        let text = format!(
            "(defn partial-nth [^(Vec s64) items] (fn [i] (nth items i)))
             (defn ^:export run ^s64 [] (let [^(Vec s64) items []] {body}))"
        );
        let compiler = compile(&text).unwrap_or_else(|e| panic!("{}", describe(&e)));
        let component = Packages::default().build(&compiler).unwrap();
        let running = Program::new(&component.bytes).unwrap();
        let source = Some((compiler.state(), &compiler.sources, &component.sites[..]));
        let Err(Error::Trap(diagnostic)) = running.invoke("run", &[], source) else {
            panic!("{body} works")
        };
        let span = diagnostic.labels.first().unwrap_or_else(|| panic!("{diagnostic:?}")).span;
        assert_eq!(&text[span.start as usize..span.end as usize], blamed, "{body}");
    }
}

#[test]
fn the_harness_detects_failures() {
    assert_eq!(
        check("ok", "(def x 1)\n(+ x 1)\n;=> 2 : s64\n(quot x 0)\n;=> trap: division by zero"),
        ""
    );
    assert!(check("wrong", "(+ 1 1)\n;=> 3 : s64").contains("session: 2 : s64"));
    assert!(check("unexpected", "(+ 1 true)\n;=> 1 : s64").contains("error: expected a number"));
    // A difference between the paths shows both, even if one of them is as expected.
    let cases = parse("(f)\n;=> 1 : s64");
    let results = [("session", vec!["1 : s64".into()]), ("module", vec!["2 : s64".into()])];
    let report = failures("paths", &cases, &results);
    assert!(report.contains("session: 1 : s64") && report.contains("module: 2 : s64"));
}

/// Everything that a program can use without requiring it says what it does, and is used
/// in a test.
#[test]
fn the_library_is_documented_and_tested() {
    let compiler = compile(
        "(ns user (:require [abel.string] [abel.cli] [abel.time] [abel.random] [abel.http] [abel.fs] [abel.json] [abel.net]))",
    )
    .unwrap_or_else(|_| panic!());
    let tests = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests");
    let files = ["corpus", "library"].map(|name| std::fs::read_dir(tests.join(name)).unwrap());
    let files = files.into_iter().flatten();
    let mut texts: Vec<_> =
        files.map(|file| std::fs::read_to_string(file.unwrap().path()).unwrap()).collect();
    let tests = [
        include_str!("programs.rs"),
        include_str!("time.rs"),
        include_str!("http.rs"),
        include_str!("fs.rs"),
        include_str!("net.rs"),
    ];
    texts.extend(tests.map(str::to_owned));
    let is_part = |c: char| !c.is_whitespace() && !"()[]{};\"`^".contains(c);
    let words: std::collections::HashSet<_> = texts
        .iter()
        .flat_map(|text| text.lines().filter(|line| !line.starts_with(';')))
        .flat_map(|line| line.split(|c| !is_part(c)))
        // A name of another namespace has a prefix.
        .flat_map(|word| [Some(word), word.split_once('/').map(|(_, name)| name)])
        .flatten()
        .collect();
    let state = compiler.state();
    let (mut count, mut missing) = (0, Vec::new());
    let namespaces = [
        "abel.core",
        "abel.string",
        "abel.cli",
        "abel.time",
        "abel.random",
        "abel.http",
        "abel.fs",
        "abel.json",
        "abel.net",
    ];
    for def in namespaces.iter().flat_map(|ns| state.public_library(ns)) {
        count += 1;
        if def.docs.is_none() {
            missing.push(format!("`{}` has no documentation", def.name));
        }
        if !words.contains(&*def.name) {
            missing.push(format!("`{}` has no test", def.name));
        }
    }
    assert!(missing.is_empty(), "{missing:#?}");
    // It found them at all.
    assert!(count > 80, "{count}");
}
