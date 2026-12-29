//! Runs each file in `tests/corpus` in several ways: form by form in a session, and
//! compiled as a whole to a module and, if all results are scalars, to a component.
//! All must give the expected results, and leave nothing behind in memory.
//!
//! A line that starts with `;=>` says what the form above it gives: a value with its
//! type, `error: ...` or `trap: ...`. Forms without one are definitions that must work.

use abel_compiler::emit::{self, Options};
use abel_compiler::{Compiler, NoExports, NoLoader, Type, runtime};
use abel_session::{Error, Program, Session, Value, explain, heap};
use abel_syntax::{Form, read_one};
use abel_wit::World;
use std::path::Path;
use wasmtime::{Engine, Instance, Module, Store, Val, component};

const CHECKED: Options = Options { checked: true, fault: None };

struct Case {
    source: String,
    line: usize,
    expected: Option<String>,
}

fn parse(text: &str) -> Vec<Case> {
    let mut cases: Vec<Case> = Vec::new();
    let mut offset = 0;
    let file = abel_syntax::Sources::default().add("corpus", text);
    while let Some((form, end)) = read_one(file, text, offset).expect("the corpus can be read") {
        // A form's span leaves out its metadata.
        let start = form.meta.first().map_or(form.span.start, |m| m.span.start - 1) as usize;
        let after = &text[end..];
        let after = after.split_once('\n').map_or("", |(_, rest)| rest);
        let expected = after.lines().next().and_then(|l| l.trim().strip_prefix(";=>"));
        cases.push(Case {
            source: text[start..end].to_owned(),
            line: text[..start].lines().count() + 1,
            expected: expected.map(|e| e.trim().to_owned()),
        });
        offset = end;
    }
    cases
}

fn is_definition(case: &Case) -> bool {
    let head = case.source.trim_start_matches('(').split_whitespace().next();
    matches!(head, Some("def" | "defn" | "defrecord" | "defvariant"))
}

fn describe(error: &Error) -> String {
    match error {
        Error::Compile(all) => format!("error: {}", all[0].message),
        Error::Trap(diagnostic) => format!("trap: {}", diagnostic.message),
    }
}

fn read(sources: &mut abel_syntax::Sources, text: &str) -> Form {
    let file = sources.add("case", text);
    read_one(file, text, 0).unwrap().unwrap().0
}

fn session_results(cases: &[Case]) -> Vec<String> {
    let mut session =
        Session::with_options(Box::new(NoLoader), Box::new(NoExports), CHECKED).unwrap();
    (cases.iter())
        .map(|case| {
            let form = read(&mut session.compiler.sources, &case.source);
            let result = match session.eval(&form) {
                Ok(_) if is_definition(case) => "defined".to_owned(),
                Ok(evaluated) => evaluated.to_string(),
                Err(error) => describe(&error),
            };
            match session.check_memory() {
                Ok(()) => result,
                Err(problems) => format!("{result}, but in memory: {problems}"),
            }
        })
        .collect()
}

fn compile(text: &str) -> Result<Compiler, Error> {
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(NoExports));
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
fn module_results(cases: &[Case], compiler: &Compiler, results: &mut [String]) {
    let state = compiler.state();
    let exports: Vec<_> = (state.defs())
        .filter(|(_, def)| def.export.is_some())
        .map(|(id, def)| (def.name.clone(), id))
        .collect();
    let output = emit::module(state, &exports, CHECKED);
    let engine = Engine::default();
    let module = Module::new(&engine, &output.wasm).unwrap();
    let mut store = Store::new(&engine, ());
    let start = |store: &mut Store<()>| {
        let instance = Instance::new(&mut *store, &module, &[]).unwrap();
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
    for (i, _) in cases.iter().enumerate().filter(|(_, case)| runs(case)) {
        let name = format!("case-{i}");
        let id = exports.iter().find(|(n, _)| *n == name).unwrap().1;
        let ret = &state.signature(id).ret;
        let before = blocks(&mut store, &instance);
        let function = instance.get_func(&mut store, &name).unwrap();
        let mut flat = vec![Val::I32(0); function.ty(&store).results().len()];
        if let Err(error) = function.call(&mut store, &[], &mut flat) {
            let diagnostic = explain(&error, state, |_| Some(&output.sites[..]));
            results[i] = describe(&Error::Trap(diagnostic));
            instance = start(&mut store);
            continue;
        }
        let memory = instance.get_memory(&mut store, emit::MEMORY);
        let value = Value::read(state, "user", ret, &flat, memory.map_or(&[], |m| m.data(&store)));
        results[i] = format!("{value} : {}", value.shown_type());
        if let Some(release) = instance.get_func(&mut store, &format!("release-{name}")) {
            release.call(&mut store, &flat, &mut []).unwrap();
        }
        let after = blocks(&mut store, &instance);
        if let Err(problems) = heap::difference(&before, &after, &output.tags) {
            results[i] += &format!(", but in memory: {problems}");
        }
    }
}

fn component_results(cases: &[Case], compiler: &Compiler, results: &mut [String]) {
    let component = World::for_exports(compiler.state())
        .and_then(|world| world.build(compiler))
        .unwrap_or_else(|e| panic!("{}", Error::Compile(e).render(&compiler.sources, false)));
    let running = Program::new(&component.bytes).unwrap();
    for (i, _) in cases.iter().enumerate().filter(|(_, case)| runs(case)) {
        let source = Some((compiler.state(), &component.sites[..]));
        results[i] = match running.invoke(&format!("case-{i}"), &[], source) {
            Ok(value) => scalar(value),
            Err(error) => describe(&error),
        };
    }
}

fn scalar(value: Option<component::Val>) -> String {
    use abel_compiler::Prim;
    use component::Val as V;
    let (prim, val) = match value {
        None => return "() : unit".to_owned(),
        Some(V::Bool(v)) => (Prim::Bool, Val::I32(v.into())),
        Some(V::Char(v)) => (Prim::Char, Val::I32(v as i32)),
        Some(V::S8(v)) => (Prim::S8, Val::I32(v.into())),
        Some(V::S16(v)) => (Prim::S16, Val::I32(v.into())),
        Some(V::S32(v)) => (Prim::S32, Val::I32(v)),
        Some(V::S64(v)) => (Prim::S64, Val::I64(v)),
        Some(V::U8(v)) => (Prim::U8, Val::I32(v.into())),
        Some(V::U16(v)) => (Prim::U16, Val::I32(v.into())),
        Some(V::U32(v)) => (Prim::U32, Val::I32(v as i32)),
        Some(V::U64(v)) => (Prim::U64, Val::I64(v as i64)),
        Some(V::Float32(v)) => (Prim::F32, Val::F32(v.to_bits())),
        Some(V::Float64(v)) => (Prim::F64, Val::F64(v.to_bits())),
        Some(other) => panic!("{other:?} isn't a scalar"),
    };
    let value = Value::read(&Default::default(), "", &prim.into(), &[val], &[]);
    format!("{value} : {}", value.shown_type())
}

/// The results for each way of running the cases, with its name.
fn run(cases: &[Case]) -> Vec<(&'static str, Vec<String>)> {
    let mut all = vec![("session", session_results(cases))];
    let (program, results) = whole_program(cases);
    let compiler = match compile(&program) {
        Ok(compiler) => compiler,
        Err(error) => {
            all.push(("module", vec![format!("whole program: {}", describe(&error)); cases.len()]));
            return all;
        }
    };
    let mut module = results.clone();
    module_results(cases, &compiler, &mut module);
    all.push(("module", module));
    let exports = compiler.state().defs().filter(|(_, def)| def.export.is_some());
    let mut types = exports.map(|(id, _)| &compiler.state().signature(id).ret);
    if types.all(|ty| matches!(ty, Type::Prim(_))) {
        let mut component = results;
        component_results(cases, &compiler, &mut component);
        all.push(("component", component));
    }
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
    let mut report = String::new();
    for path in files {
        let name = path.file_name().unwrap().to_str().unwrap();
        report += &check(name, &std::fs::read_to_string(&path).unwrap());
    }
    assert!(report.is_empty(), "\n{report}");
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
