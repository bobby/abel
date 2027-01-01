//! Compares what compiled programs cost with `tests/performance/measured.txt`: their size, and
//! the instructions, allocations and changes of reference counts that they need, and those
//! changes also without borrowing ("naive"). All of these are the same on every computer. `cargo bench -p abel-cli` measures time.
//!
//! Run with `UPDATE_EXPECTED=1` to accept what is found.

use abel_compiler::emit::{self, Options};
use abel_compiler::{Compiler, NoLoader};
use abel_session::MacroHost;
use abel_wit::Packages;
use std::fmt::Write;
use std::path::PathBuf;
use wasmtime::{Config, Engine, Linker, Module, Store, Val};

/// How much a measure can differ, in percent. Changes that aren't about performance often cause
/// a small difference.
const TOLERANCE: f64 = 3.0;

fn file(name: &str) -> PathBuf {
    [env!("CARGO_MANIFEST_DIR"), "../../tests/performance", name].iter().collect()
}

fn compile(text: &str) -> Compiler {
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(Packages::wasi()));
    compiler.macros = Box::new(MacroHost::new().unwrap());
    if let Err(errors) = compiler.load_file("performance", text) {
        panic!("{}", abel_session::Error::Compile(errors).render(&compiler.sources, false));
    }
    compiler
}

fn core_size(name: &str) -> u64 {
    let compiler = compile(&std::fs::read_to_string(file(name)).unwrap());
    Packages::wasi().build(&compiler).unwrap().core_size as u64
}

/// Makes some functions of a module count their calls, in exported globals.
fn count_calls(wasm: &[u8], names: &[&str]) -> Vec<u8> {
    let text = wasmprinter::print_bytes(wasm).unwrap();
    let mut counting = String::new();
    let mut counted = None;
    let mut found = 0;
    for line in text.lines() {
        let is_locals = line.trim_start().starts_with("(local ");
        if let Some(name) = counted
            && !is_locals
        {
            let count = format!("global.get $calls-{name} i64.const 1 i64.add");
            writeln!(counting, "{count} global.set $calls-{name}").unwrap();
            counted = None;
            found += 1;
        }
        let function = line.trim_start().strip_prefix("(func $").and_then(|l| l.split(' ').next());
        counted = counted.or(names.iter().copied().find(|name| function == Some(*name)));
        writeln!(counting, "{line}").unwrap();
    }
    assert_eq!(found, names.len(), "some of {names:?} are missing");
    let end = counting.trim_end().len() - 1;
    let mut globals = String::new();
    for name in names {
        let global = format!("(global $calls-{name} (export \"calls-{name}\") (mut i64)");
        writeln!(globals, "{global} (i64.const 0))").unwrap();
    }
    counting.insert_str(end, &globals);
    wat::parse_str(&counting).unwrap()
}

/// A program, its result, and what a call of it costs.
type Costs = (String, Vec<Val>, Vec<(&'static str, u64)>);

/// Runs each exported function.
fn costs(naive: bool) -> (usize, Vec<Costs>) {
    const COUNTED: [&str; 3] = ["alloc", "retain", "release"];
    let compiler = compile(&std::fs::read_to_string(file("programs.abel")).unwrap());
    let state = compiler.state();
    let exports: Vec<_> = (state.defs())
        .filter(|(_, def)| def.export.is_some())
        .map(|(id, def)| (def.name.clone(), id))
        .collect();
    let output =
        emit::module(state, &exports, Options { names: true, naive, ..Options::default() });
    let engine = Engine::new(Config::new().consume_fuel(true)).unwrap();
    let mut linker = Linker::new(&engine);
    let plain = Module::new(&engine, &output.wasm).unwrap();
    let counting = Module::new(&engine, count_calls(&output.wasm, &COUNTED)).unwrap();
    linker.define_unknown_imports_as_traps(&plain).unwrap();
    let start = |module: &Module| {
        let mut store = Store::new(&engine, ());
        store.set_fuel(u64::MAX).unwrap();
        let instance = linker.instantiate(&mut store, module).unwrap();
        if let Some(initialize) = instance.get_func(&mut store, "_initialize") {
            initialize.call(&mut store, &[], &mut []).unwrap();
        }
        (store, instance)
    };
    let mut all = Vec::new();
    for (name, _) in &exports {
        let (mut store, instance) = start(&plain);
        let mut result = vec![Val::I64(0)];
        let before = store.get_fuel().unwrap();
        let function = instance.get_func(&mut store, name).unwrap();
        function.call(&mut store, &[], &mut result).unwrap();
        let mut costs = vec![("instructions", before - store.get_fuel().unwrap())];
        let (mut store, instance) = start(&counting);
        let read = |store: &mut Store<()>| {
            COUNTED.map(|name| {
                let global = instance.get_global(&mut *store, &format!("calls-{name}")).unwrap();
                global.get(&mut *store).unwrap_i64() as u64
            })
        };
        let before = read(&mut store);
        let function = instance.get_func(&mut store, name).unwrap();
        function.call(&mut store, &[], &mut [Val::I64(0)]).unwrap();
        for ((name, after), before) in COUNTED.iter().zip(read(&mut store)).zip(before) {
            costs.push((name, after - before));
        }
        all.push((name.clone(), result, costs));
    }
    (output.wasm.len(), all)
}

#[test]
fn costs_stay_as_they_were() {
    // There are goals for these sizes in DESIGN.md.
    let ((size, optimized), (naive_size, naive)) = (costs(false), costs(true));
    let mut measured = vec![
        ("size scalars".to_owned(), core_size("scalars.abel")),
        ("size http".to_owned(), core_size("http.abel")),
        // Something else that takes a text, and the same with `parse-long`.
        ("size text".to_owned(), core_size("text.abel")),
        ("size parse".to_owned(), core_size("parse.abel")),
        // With names. Copies of functions for others add to it.
        ("size programs".to_owned(), size as u64),
        ("size programs naive".to_owned(), naive_size as u64),
    ];
    assert!(measured[3].1 - measured[2].1 < 1024, "{measured:?}");
    let results: Vec<_> = optimized
        .into_iter()
        .zip(naive)
        .map(|((name, result, costs), (_, naive_result, naive))| {
            assert_eq!(format!("{result:?}"), format!("{naive_result:?}"));
            measured.extend(costs.iter().map(|(what, n)| (format!("{name} {what}"), *n)));
            let counts = naive.iter().filter(|(what, _)| matches!(*what, "retain" | "release"));
            measured.extend(counts.map(|(what, n)| (format!("{name} naive {what}"), *n)));
            format!("{name} {}", result[0].unwrap_i64())
        })
        .collect();
    let expected = [
        "calls 6765",
        "reduce-once 25005000",
        "pipeline 25005000",
        "eager 25005000",
        "vector-updates 2001000",
        "map-updates 2664669000",
        "shared-versions 490050",
        "atoms 2000",
        "sorted 0",
        "records 5002",
        "trees 505669",
        "words 70",
        "dynamic-one 1666670000",
        "dynamic-five 7540000",
        "dynamic-grow 2002",
        "dynamic-known 2664667000",
        "bound-never 30000",
        "bound-elsewhere 30000",
        "bound-read 40000",
        "bound-second 40000",
        "bound-often 1999000",
    ];
    let mut sorted = results.clone();
    sorted.sort();
    let mut known = expected.map(str::to_owned);
    known.sort();
    assert_eq!(sorted, known);

    let path = file("measured.txt");
    if std::env::var_os("UPDATE_EXPECTED").is_some() {
        let lines = measured.iter().map(|(name, value)| format!("{name} {value}\n"));
        std::fs::write(&path, lines.collect::<String>()).unwrap();
        return;
    }
    let text = std::fs::read_to_string(&path).unwrap();
    let known: Vec<(&str, u64)> = (text.lines())
        .map(|line| line.rsplit_once(' ').unwrap())
        .map(|(name, value)| (name, value.parse().unwrap()))
        .collect();
    let mut different = String::new();
    for (name, value) in &measured {
        let Some((_, before)) = known.iter().find(|(known, _)| known == name) else {
            writeln!(different, "{name}: {value}, which is new").unwrap();
            continue;
        };
        let change = (*value as f64 - *before as f64) / (*before as f64).max(1.0) * 100.0;
        if change.abs() > TOLERANCE {
            writeln!(different, "{name}: {value} instead of {before} ({change:+.1}%)").unwrap();
        }
    }
    for (name, _) in known.iter().filter(|(name, _)| measured.iter().all(|(n, _)| n != name)) {
        writeln!(different, "{name} is missing").unwrap();
    }
    assert!(
        different.is_empty(),
        "costs have changed. UPDATE_EXPECTED=1 accepts them:\n{different}"
    );
}
