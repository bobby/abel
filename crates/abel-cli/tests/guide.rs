//! Runs every example of `docs/guide.md`, and compares what it prints.
//!
//! Each `##` section has a directory of its own. In that,
//!
//! - a block with a name, as in "```clojure shop.abel", is a file,
//! - in a block with `console`, each line after `$ ` is a command,
//! - in a block with `clojure repl`, what follows `namespace=> ` is entered at the prompt. All of
//!   a section's blocks are one session, which starts once all of its files are there.
//!
//! What follows is what must be printed. `UPDATE_EXPECTED=1` writes that into the guide instead.
//! The sizes of components aren't compared.
//! There is no other kind of block, except `text` for what isn't an example.

use std::collections::VecDeque;
use std::fmt::Write as _;
use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};

/// Prints an error, and does nothing else.
const SEPARATOR: &str = ":repl/separator";

/// Runs a command, and returns all that it prints, in the order of a terminal.
fn run(command: &str, directory: &Path, input: &str) -> String {
    let own = Path::new(env!("CARGO_BIN_EXE_abel")).parent().unwrap().display().to_string();
    let path = format!("{own}:{}", std::env::var("PATH").unwrap());
    let mut child = Command::new("sh")
        .args(["-c", &format!("exec 2>&1; {command}")])
        .current_dir(directory)
        .env("PATH", path)
        .env("NO_COLOR", "1")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(input.as_bytes()).unwrap();
    String::from_utf8(child.wait_with_output().unwrap().stdout).unwrap()
}

fn is_prompt(line: &str) -> bool {
    line.split_once("=> ").is_some_and(|(name, _)| {
        !name.is_empty() && name.chars().all(|c| c.is_alphanumeric() || ".-".contains(c))
    })
}

/// Changes the places in errors to those that a user sees, who enters one form after another.
/// `first_lines` says where each form starts.
fn at_the_prompt(output: &str, first_lines: &[usize]) -> String {
    let Some(place) = output.lines().find(|line| line.trim_start().starts_with("--> stdin:"))
    else {
        return output.to_owned();
    };
    let mut form = 0;
    let mut own = |number: &str, is_place: bool| {
        let number: usize = number.parse().unwrap();
        let start = *first_lines.iter().rev().find(|start| **start <= number).unwrap();
        // At the prompt, forms don't share a file, so this would look different.
        assert!(is_place || start == form, "an error in the guide shows two forms:\n{output}");
        form = start;
        let own = number - start + 1;
        assert!(own < 10, "a form in the guide is too long");
        own
    };
    // Numbers are aligned, and now they have one digit.
    let width = place.len() - place.trim_start().len();
    let mut all = String::new();
    for line in output.lines() {
        let trimmed = line.trim_start();
        let number: String = trimmed.chars().take_while(char::is_ascii_digit).collect();
        if let Some(place) = trimmed.strip_prefix("--> stdin:") {
            let (number, column) = place.split_once(':').unwrap();
            writeln!(all, " --> repl:{}:{column}", own(number, true)).unwrap();
        } else if !number.is_empty() && trimmed[number.len()..].starts_with(" |") {
            writeln!(all, "{}{}", own(&number, false), &trimmed[number.len()..]).unwrap();
        } else {
            let is_inside = line.starts_with(&" ".repeat(width + 1));
            writeln!(all, "{}", if is_inside { &line[width - 1..] } else { line }).unwrap();
        }
    }
    all
}

/// The example with what it prints, given its lines and what a session prints for each form.
fn repl(block: &[&str], outputs: &mut VecDeque<String>) -> String {
    let mut all = String::new();
    for form in forms(block) {
        all += &form;
        all += &outputs.pop_front().expect("there is one for each form");
    }
    all
}

/// What is entered in a transcript: a line with a prompt, and those that finish its form.
fn forms(block: &[&str]) -> Vec<String> {
    let mut all: Vec<String> = Vec::new();
    let mut is_open = false;
    for line in block {
        if is_prompt(line) {
            all.push(format!("{line}\n"));
        } else if is_open {
            writeln!(all.last_mut().unwrap(), "{line}").unwrap();
        } else {
            assert!(!all.is_empty(), "`{line}` has no prompt before it");
            continue;
        }
        let text = all.last().unwrap().split_once("=> ").unwrap().1;
        let file = abel_syntax::Sources::default().add("", text);
        is_open = abel_syntax::read_all(file, text).is_err_and(|error| error.incomplete);
    }
    all
}

fn blocks(section: &str) -> Vec<(&str, Vec<&str>)> {
    let mut all = Vec::new();
    let mut lines = section.lines();
    while let Some(line) = lines.next() {
        if let Some(info) = line.strip_prefix("```") {
            all.push((info, lines.by_ref().take_while(|line| *line != "```").collect()));
        }
    }
    all
}

/// Runs the examples of a section. Returns it with what they really print.
fn check(section: &str) -> String {
    let directory = tempfile::tempdir().unwrap();
    let root = directory.path();
    let mut results: Vec<Option<String>> = Vec::new();
    let mut entered = Vec::new();
    let version = Command::new("wasmtime").arg("--version").output();
    let has_wasmtime = version.is_ok_and(|output| output.status.success());
    let all = blocks(section);
    for (info, lines) in &all {
        results.push(None);
        let text = lines.iter().map(|line| format!("{line}\n")).collect::<String>();
        match info.split_once(' ') {
            Some(("clojure", "repl")) => entered.extend(forms(lines)),
            Some((_, name)) => {
                let path = root.join(name);
                std::fs::create_dir_all(path.parent().unwrap()).unwrap();
                std::fs::write(path, text).unwrap();
            }
            None if *info == "console" => {
                let commands: Vec<_> = lines.iter().filter_map(|l| l.strip_prefix("$ ")).collect();
                if !has_wasmtime && commands.iter().any(|command| command.contains("wasmtime")) {
                    eprintln!("skipped, because `wasmtime` isn't installed: {commands:?}");
                    continue;
                }
                let run = |command: &&str| format!("$ {command}\n{}", run(command, root, ""));
                results.pop();
                results.push(Some(commands.iter().map(run).collect()));
            }
            None => assert_eq!(*info, "text", "every other block needs a test"),
        }
    }
    let mut outputs = VecDeque::new();
    if !entered.is_empty() {
        let (mut input, mut first_lines) = (String::new(), Vec::new());
        for form in &entered {
            first_lines.push(1 + input.lines().count());
            writeln!(input, "{}{SEPARATOR}", form.split_once("=> ").unwrap().1).unwrap();
        }
        let printed = run("abel repl --dir .", root, &input);
        let separator = format!("error: unknown command `{SEPARATOR}`\n");
        let parts: Vec<_> = printed.split(&separator).collect();
        assert_eq!(parts.len(), entered.len() + 1, "{printed}");
        assert!(parts.last().unwrap().trim().is_empty(), "this came late: {printed}");
        outputs.extend(parts[..entered.len()].iter().map(|output| {
            let output = at_the_prompt(output, &first_lines);
            let output = output.trim_end();
            if output.is_empty() { String::new() } else { format!("{output}\n") }
        }));
    }
    let mut found = String::new();
    let mut lines = section.lines();
    for ((info, block), result) in all.iter().zip(results) {
        for line in lines.by_ref().take_while(|line| !line.starts_with("```")) {
            writeln!(found, "{line}").unwrap();
        }
        let own = || block.iter().map(|line| format!("{line}\n")).collect();
        let text = match *info {
            "clojure repl" => repl(block, &mut outputs),
            _ => result.unwrap_or_else(own),
        };
        let blank_ends: String =
            text.lines().map(|line| format!("{}\n", line.trim_end())).collect();
        write!(found, "```{info}\n{blank_ends}```\n").unwrap();
        lines.by_ref().take(block.len() + 1).for_each(drop);
    }
    lines.for_each(|line| writeln!(found, "{line}").unwrap());
    found
}

/// The line without what changes whenever the compiler does: how large a component is.
fn lasting(line: &str) -> String {
    let is_size = line.starts_with("wrote ");
    line.chars().filter(|c| !is_size || !c.is_ascii_digit()).collect()
}

#[test]
fn every_example_works() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/guide.md");
    let guide = std::fs::read_to_string(&path).unwrap();
    let sections: Vec<_> = guide.split("\n## ").collect();
    let found: Vec<_> = std::thread::scope(|scope| {
        let threads: Vec<_> =
            sections.iter().map(|section| scope.spawn(|| check(section))).collect();
        threads.into_iter().map(|thread| thread.join().unwrap()).collect()
    });
    let found = found.join("\n## ");
    if std::env::var_os("UPDATE_EXPECTED").is_some() {
        std::fs::write(&path, found).unwrap();
        return;
    }
    for (number, (expected, found)) in guide.lines().zip(found.lines()).enumerate() {
        assert_eq!(lasting(expected), lasting(found), "in line {} of the guide", number + 1);
    }
    assert_eq!(guide.lines().count(), found.lines().count());
}
