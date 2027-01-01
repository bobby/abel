//! Assembles the runtime, with the constants that the compiler also uses.

use std::path::Path;

#[path = "src/runtime/layout.rs"]
mod layout;

fn main() {
    let source = "src/runtime.wat";
    println!("cargo::rerun-if-changed={source}");
    println!("cargo::rerun-if-changed=src/runtime/layout.rs");
    let text = std::fs::read_to_string(source).unwrap_or_else(|e| panic!("{source}: {e}"));
    let wasm = wat::parse_str(with_constants(&text)).unwrap_or_else(|e| panic!("{e}"));
    let output = Path::new(&std::env::var_os("OUT_DIR").unwrap()).join("runtime.wasm");
    std::fs::write(output, wasm).unwrap();
}

/// Replaces names such as `%fiber.leaf` by their numbers, but not in comments.
fn with_constants(text: &str) -> String {
    let mut all = String::new();
    for (number, line) in (1..).zip(text.lines()) {
        let code = line.split(";;").next().unwrap();
        let mut parts = code.split('%');
        all.push_str(parts.next().unwrap());
        for part in parts {
            let is_name = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '.';
            let end = part.find(|c| !is_name(c)).unwrap_or(part.len());
            let (name, rest) = part.split_at(end);
            let is_it = |(module, constant, _): &&(&str, &str, u32)| {
                name.split_once('.') == Some((module, &constant.to_lowercase()))
            };
            let Some((.., value)) = layout::ALL.iter().find(is_it) else {
                panic!("src/runtime.wat:{number}: there is no constant `%{name}`");
            };
            all.push_str(&value.to_string());
            all.push_str(rest);
        }
        all.push('\n');
    }
    all
}
