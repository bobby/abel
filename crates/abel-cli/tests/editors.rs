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
fn vscode_can_use_a_session() {
    if !is_installed("node") {
        return;
    }
    let session = project();
    let test = root().join("editors/vscode/test.js");
    run(Command::new("node").arg(test).args(files()).current_dir(session.directory.path()));
}

/// Both have the same rules, written twice.
#[test]
fn editors_indent_alike() {
    if !is_installed("emacs") || !is_installed("node") {
        return;
    }
    let emacs = root().join("editors/emacs");
    let from_emacs = run(Command::new("emacs")
        .args(["--batch", "-l"])
        .arg(emacs.join("abel-mode.el"))
        .arg("-l")
        .arg(emacs.join("test.el"))
        .args(["-f", "abel-test-indentation"])
        .args(files()));
    let from_node = run(Command::new("node")
        .arg(root().join("editors/vscode/test.js"))
        .arg("--indentation")
        .args(files()));
    assert!(from_emacs.lines().count() > 1000);
    for (number, (a, b)) in from_emacs.lines().zip(from_node.lines()).enumerate() {
        assert_eq!(a, b, "line {number}");
    }
    assert_eq!(from_emacs.len(), from_node.len());
}
