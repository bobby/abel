//! Compiles two synthetic libraries to native code, to be embedded in the program.

use std::fmt::Write;
use std::{env, fs, path::Path};

include!("config.rs");

/// A library of `count` functions that loop, branch, use memory and call each other,
/// each reachable through the table as session functions are.
fn library(count: usize) -> String {
    let mut wat = format!(
        "(module (memory (export \"memory\") 1) (table (export \"table\") {0} funcref)
         (type $f (func (param i32 i32) (result i32)))\n",
        count + 16
    );
    for i in 0..count {
        let callee = if i == 0 { 0 } else { (i * 7) % i };
        let call = match i % 3 {
            _ if i == 0 => "(i32.const 1)".to_owned(),
            0 => format!("(call $f{callee} (local.get 1) (i32.const {i}))"),
            _ => format!(
                "(call_indirect (type $f) (local.get 1) (i32.const {i}) (i32.const {callee}))"
            ),
        };
        writeln!(
            wat,
            "(func $f{i} (type $f) (local $n i32) (local $sum i32)
               (local.set $n (i32.and (local.get 0) (i32.const 15)))
               (block $done (loop $next
                 (br_if $done (i32.eqz (local.get $n)))
                 (local.set $sum (i32.add (local.get $sum)
                   (i32.load offset={0} (i32.shl (local.get $n) (i32.const 2)))))
                 (i32.store offset={1} (i32.shl (local.get $n) (i32.const 2)) (local.get $sum))
                 (local.set $n (i32.sub (local.get $n) (i32.const 1)))
                 (br $next)))
               (if (result i32) (i32.gt_s (local.get 0) (i32.const {i}))
                 (then {call})
                 (else (i32.xor (local.get $sum) (i32.mul (local.get 1) (i32.const {i}))))))",
            (i % 64) * 4,
            ((i * 3) % 64) * 4,
        )
        .unwrap();
    }
    let names: Vec<_> = (0..count).map(|i| format!("$f{i}")).collect();
    writeln!(wat, "(elem (i32.const 0) {}))", names.join(" ")).unwrap();
    wat
}

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    println!("cargo::rerun-if-changed=config.rs");
    let out = env::var("OUT_DIR").unwrap();
    // Naming the target avoids using features of the build machine's processor that
    // the user's might lack.
    let mut config = config();
    let target = env::var("TARGET").unwrap();
    println!("cargo::rustc-env=TARGET={target}");
    config.target(&target).unwrap();
    let engine = wasmtime::Engine::new(&config).unwrap();
    for (name, count) in [("small", 500), ("large", 4000)] {
        let wasm = wat::parse_str(library(count)).unwrap();
        let native = engine.precompile_module(&wasm).unwrap();
        fs::write(Path::new(&out).join(format!("{name}.wasm")), wasm).unwrap();
        fs::write(Path::new(&out).join(format!("{name}.cwasm")), native).unwrap();
    }
}
