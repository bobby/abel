//! Checks what `editors/` has, with the programs that use it. Whatever isn't installed is
//! skipped, and the test says so.

use std::path::{Path, PathBuf};
use std::process::Command;

mod session;
use session::Session;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

/// Every file with Abel that is part of the library, an example or a test that has no mistakes.
fn files() -> Vec<PathBuf> {
    fn find(directory: &Path, all: &mut Vec<PathBuf>) {
        for entry in std::fs::read_dir(directory).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() && !path.ends_with("target") {
                find(&path, all);
            } else if path.extension().is_some_and(|extension| extension == "abel") {
                all.push(path);
            }
        }
    }
    let mut all = Vec::new();
    for directory in ["crates/abel-compiler/src/library", "examples", "tests/corpus"] {
        let before = all.len();
        find(&root().join(directory), &mut all);
        assert_ne!(all.len(), before, "{directory} has no files");
    }
    all.sort();
    all
}

fn is_installed(program: &str) -> bool {
    let version = Command::new(program).arg("--version").output();
    let is_there = version.is_ok_and(|output| output.status.success());
    if !is_there {
        eprintln!("skipped, because `{program}` isn't installed");
    }
    is_there
}

/// Runs a command that must work, and returns what it prints.
fn run(command: &mut Command) -> String {
    let output = command.output().unwrap();
    let text = String::from_utf8_lossy(&output.stdout).into_owned();
    let errors = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{:?} failed:\n{text}{errors}", command.get_program());
    text
}

/// A project whose code editors use.
fn project() -> Session {
    let main = "(ns main)\n\n(defn twice\n  \"Two times as much.\"\n  [^s64 n]\n  (* n 2))\n\n\
                (def count-of (atom 0))\n";
    Session::new(&[("main.abel", main)], &[])
}

#[test]
fn the_grammar_reads_every_file() {
    if !is_installed("tree-sitter") {
        return;
    }
    let directory = tempfile::tempdir().unwrap();
    let grammar = root().join("editors/tree-sitter-abel");
    let tree_sitter = |arguments: &[&str]| {
        // It keeps what it compiles there.
        let mut command = Command::new("tree-sitter");
        command.args(arguments).env("XDG_CACHE_HOME", directory.path()).current_dir(&grammar);
        command
    };
    run(&mut tree_sitter(&["test"]));
    let list = directory.path().join("files");
    let files: Vec<_> = files().iter().map(|file| file.display().to_string()).collect();
    std::fs::write(&list, files.join("\n")).unwrap();
    // This fails if there is an error in any of them.
    run(&mut tree_sitter(&["parse", "--quiet", "--paths", list.to_str().unwrap()]));
}

#[test]
fn emacs_can_use_a_session() {
    if !is_installed("emacs") {
        return;
    }
    let session = project();
    let emacs = root().join("editors/emacs");
    run(Command::new("emacs")
        .args(["--batch", "-l"])
        .arg(emacs.join("abel-mode.el"))
        .arg("-l")
        .arg(emacs.join("test.el"))
        .args(["-f", "abel-test"])
        .args(files())
        .current_dir(session.directory.path()));
}

#[test]
fn emacs_can_use_the_language_server() {
    if !is_installed("emacs") {
        return;
    }
    let directory = tempfile::tempdir().unwrap();
    let file = directory.path().join("main.abel");
    std::fs::write(&file, "(ns main)\n\n(defn twice [^s64 n] (* n 2))\n").unwrap();
    let emacs = root().join("editors/emacs");
    run(Command::new("emacs")
        .args(["--batch", "-l"])
        .arg(emacs.join("abel-mode.el"))
        .arg("-l")
        .arg(emacs.join("test.el"))
        .args(["--eval", &format!("(setq abel-program {:?})", env!("CARGO_BIN_EXE_abel"))])
        .args(["-f", "abel-test-server"])
        .arg(file)
        .env("XDG_CACHE_HOME", directory.path())
        .current_dir(directory.path()));
}

/// Zed only reads queries that are next to its settings.
#[test]
fn zed_has_the_same_queries() {
    let read = |path: &str| std::fs::read_to_string(root().join("editors").join(path)).unwrap();
    let all = read("tree-sitter-abel/queries/highlights.scm");
    assert_eq!(read("zed/languages/abel/highlights.scm"), all);
}

#[test]
fn vscode_can_use_a_session() {
    if !is_installed("node") {
        return;
    }
    let session = project();
    let test = root().join("editors/vscode/test.js");
    run(Command::new("node").arg(test).args(files()).current_dir(session.directory.path()));
}

/// The rules of `abel fmt` are written again for each editor.
#[test]
fn editors_indent_like_the_formatter() {
    let directory = tempfile::tempdir().unwrap();
    let mut formatted = String::new();
    let mut names = Vec::new();
    for (i, file) in files().iter().enumerate() {
        let text = abel_syntax::format(&std::fs::read_to_string(file).unwrap()).unwrap();
        let name = directory.path().join(format!("{i}.abel"));
        std::fs::write(&name, &text).unwrap();
        formatted += &text;
        names.push(name);
    }
    let check = |editor: &str, text: String| {
        for (number, (found, expected)) in text.lines().zip(formatted.lines()).enumerate() {
            assert_eq!(found, expected, "{editor}, line {number}");
        }
        assert_eq!(text.len(), formatted.len());
    };
    if is_installed("emacs") {
        let emacs = root().join("editors/emacs");
        let text = run(Command::new("emacs")
            .args(["--batch", "-l"])
            .arg(emacs.join("abel-mode.el"))
            .arg("-l")
            .arg(emacs.join("test.el"))
            .args(["-f", "abel-test-indentation"])
            .args(&names));
        check("emacs", text);
    }
    if is_installed("node") {
        let test = root().join("editors/vscode/test.js");
        check("node", run(Command::new("node").arg(test).arg("--indentation").args(&names)));
    }
}
