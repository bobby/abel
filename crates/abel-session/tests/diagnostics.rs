//! Compares the errors for each file in `tests/diagnostics` with the text file next to
//! it. Run with `UPDATE_EXPECTED=1` to accept what is printed.

use abel_compiler::{Compiler, NoLoader, NoWit};
use abel_session::Error;
use std::path::Path;

#[test]
fn diagnostics() {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/diagnostics");
    let mut different = Vec::new();
    for entry in directory.read_dir().unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_none_or(|e| e != "abel") {
            continue;
        }
        let name = path.file_name().unwrap().to_str().unwrap();
        let text = std::fs::read_to_string(&path).unwrap();
        let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(NoWit));
        let found = match compiler.load_file(name, &text) {
            Ok(unit) => unit.warnings,
            Err(errors) => errors,
        };
        assert!(!found.is_empty(), "{name} has neither errors nor warnings");
        let found = Error::Compile(found).render(&compiler.sources, false);
        let expected = path.with_extension("txt");
        if std::env::var_os("UPDATE_EXPECTED").is_some() {
            std::fs::write(&expected, &found).unwrap();
        } else if std::fs::read_to_string(&expected).unwrap_or_default() != found {
            different.push(format!("{name}:\n{found}"));
        }
    }
    assert!(different.is_empty(), "unexpected errors in {}", different.join("\n"));
}
