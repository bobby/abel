//! The interactive session.

use crate::{Access, Result, hints, plain, use_color};
use abel_compiler::NoLoader;
use abel_session::{Evaluated, Project, Session};
use abel_syntax::{Kind, Sources, read_all, read_one};
use abel_wit::Packages;
use rustyline::error::ReadlineError;
use rustyline::history::DefaultHistory;
use rustyline::validate::{ValidationContext, ValidationResult, Validator};
use rustyline::{Completer, Editor, Helper, Highlighter, Hinter};
use std::io::{IsTerminal, Read};
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::atomic::{AtomicBool, Ordering};

const HELP: &str = "\
Type an expression or a definition to evaluate it.

  (ns user (:require [shop.pricing :as p]))   use a namespace of the project
  :repl/cancel                                cancel all tasks that `spawn` started
  :repl/help                                  show this
  :repl/quit                                  leave, as Ctrl-D does

Ctrl-C clears the line, or stops a running evaluation. Tasks go on while you type, and
are cancelled when you leave.";

/// Keeps reading lines while a form is unfinished.
#[derive(Completer, Helper, Highlighter, Hinter)]
struct Unfinished;

impl Validator for Unfinished {
    fn validate(&self, context: &mut ValidationContext) -> rustyline::Result<ValidationResult> {
        let text = context.input();
        let file = Sources::default().add("", text);
        Ok(match read_all(file, text) {
            Err(error) if error.incomplete => ValidationResult::Incomplete,
            _ => ValidationResult::Valid(None),
        })
    }
}

fn open_session(color: bool) -> Result<Session> {
    let error = |e| plain(format!("{e:#}"));
    let current = std::env::current_dir().map_err(plain)?;
    let Some(root) = Project::find(&current) else {
        return Session::new(Box::new(NoLoader), Packages::wasi()).map_err(error);
    };
    let mut project = Project::open(&root, color)?;
    project.finds_tests = true;
    let mut session = project.session().map_err(error)?;
    // A broken project is no reason not to start: the session can help to fix it.
    for namespace in project.namespaces().map_err(plain)? {
        if let Err(error) = session.require(&namespace) {
            eprintln!("{}", error.render(&session.compiler.sources, color));
        }
    }
    Ok(session)
}

pub fn run(access: &Access) -> Result<ExitCode> {
    let interactive = std::io::stdin().is_terminal();
    let color = use_color(std::io::stdout());
    let mut session = open_session(color)?;
    access.grant(session.host())?;
    session.compiler.keep_last = true;
    let interrupter = session.interrupter();
    // While a line is being edited, the terminal doesn't send this signal.
    ctrlc::set_handler(move || {
        if interactive {
            interrupter.interrupt();
        } else {
            std::process::exit(130);
        }
    })
    .map_err(plain)?;
    if !interactive {
        let mut text = String::new();
        std::io::stdin().read_to_string(&mut text).map_err(plain)?;
        let mut ok = evaluate(&mut session, "stdin", &text, color) != Some(false);
        // As in a component, tasks can take longer than the code that starts them.
        session.run_tasks(&AtomicBool::new(false));
        session.cancel_tasks();
        ok &= !show_failures(&mut session, color);
        return Ok(if ok { ExitCode::SUCCESS } else { ExitCode::FAILURE });
    }

    println!("Abel {}. Type :repl/help for help.", env!("CARGO_PKG_VERSION"));
    let mut editor = Editor::<Unfinished, DefaultHistory>::new().map_err(plain)?;
    editor.set_helper(Some(Unfinished));
    let history = history_file();
    if let Some(path) = &history {
        // There is none on the first run.
        let _ = editor.load_history(path);
    }
    loop {
        let prompt = format!("{}=> ", session.compiler.namespace());
        show_failures(&mut session, color);
        match read_line(&mut session, &mut editor, &prompt) {
            Ok(text) if text.trim().is_empty() => {}
            Ok(text) => {
                let _ = editor.add_history_entry(&text);
                if evaluate(&mut session, "repl", &text, color).is_none() {
                    break;
                }
            }
            Err(ReadlineError::Interrupted) => {}
            Err(ReadlineError::Eof) => break,
            Err(error) => return Err(plain(error)),
        }
    }
    if let Some(path) = history {
        let saved =
            path.parent().map_or(Ok(()), std::fs::create_dir_all).map_err(|e| e.to_string());
        if let Err(e) = saved.and_then(|()| editor.save_history(&path).map_err(|e| e.to_string())) {
            eprintln!("{}", plain(format!("can't save history: {e}")));
        }
    }
    Ok(ExitCode::SUCCESS)
}

/// Reads a line, while tasks go on.
fn read_line(
    session: &mut Session,
    editor: &mut Editor<Unfinished, DefaultHistory>,
    prompt: &str,
) -> rustyline::Result<String> {
    if !session.has_tasks() {
        return editor.readline(prompt);
    }
    let (is_read, interrupter) = (AtomicBool::new(false), session.interrupter());
    std::thread::scope(|scope| {
        let line = scope.spawn(|| {
            let line = editor.readline(prompt);
            is_read.store(true, Ordering::SeqCst);
            interrupter.wake();
            line
        });
        session.run_tasks(&is_read);
        line.join().unwrap()
    })
}

/// Shows the problems that no form reports. Returns whether there are any.
fn show_failures(session: &mut Session, color: bool) -> bool {
    let mut failures = session.take_failures();
    failures.extend(session.take_task_failures());
    for failure in &failures {
        println!("{}", failure.render(&session.compiler.sources, color));
    }
    !failures.is_empty()
}

fn history_file() -> Option<PathBuf> {
    let state = match std::env::var_os("XDG_STATE_HOME").filter(|v| !v.is_empty()) {
        Some(directory) => PathBuf::from(directory),
        None => PathBuf::from(std::env::var_os("HOME")?).join(".local/state"),
    };
    Some(state.join("abel/history"))
}

/// Evaluates each form and prints its result. Returns whether all of them worked, or
/// `None` if one asked to leave.
fn evaluate(session: &mut Session, name: &str, text: &str, color: bool) -> Option<bool> {
    let file = session.compiler.sources.add(name, text);
    let (mut offset, mut ok) = (0, true);
    loop {
        let form = match read_one(file, text, offset) {
            Ok(Some((form, end))) => {
                offset = end;
                form
            }
            Ok(None) => return Some(ok),
            Err(error) => {
                println!("{}", error.diagnostic.render(&session.compiler.sources, color));
                return Some(false);
            }
        };
        if let Kind::Keyword(keyword) = &form.kind
            && keyword.namespace.as_deref() == Some("repl")
        {
            match &*keyword.name {
                "quit" => return None,
                "help" => println!("{HELP}"),
                "cancel" if session.has_tasks() => {
                    session.cancel_tasks();
                    println!("All tasks are cancelled.");
                }
                "cancel" => println!("There are no tasks."),
                _ => println!("{}", plain(format!("unknown command `{form}`"))),
            }
            continue;
        }
        let result = session.eval(&form);
        ok &= !show_failures(session, color);
        match result {
            Ok(evaluated) => print(session, &evaluated, color),
            Err(error) => {
                ok = false;
                println!("{}", error.render(&session.compiler.sources, color));
            }
        }
        for hint in hints(session.host()) {
            println!("{hint}");
        }
    }
}

fn print(session: &Session, evaluated: &Evaluated, color: bool) {
    println!("{evaluated}");
    if evaluated.broken.is_empty() {
        return;
    }
    let names: Vec<_> = evaluated.broken.iter().map(|(name, _)| format!("`{name}`")).collect();
    println!(
        "\nThis change breaks {}. Calling them will fail until they are fixed.\n",
        names.join(", ")
    );
    for (_, diagnostics) in &evaluated.broken {
        for diagnostic in diagnostics {
            println!("{}", diagnostic.render(&session.compiler.sources, color));
        }
    }
}
