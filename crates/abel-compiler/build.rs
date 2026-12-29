//! Assembles the runtime.

use std::path::Path;

fn main() {
    let source = "src/runtime.wat";
    println!("cargo::rerun-if-changed={source}");
    let wasm = wat::parse_file(source).unwrap_or_else(|e| panic!("{e}"));
    let output = Path::new(&std::env::var_os("OUT_DIR").unwrap()).join("runtime.wasm");
    std::fs::write(output, wasm).unwrap();
}
