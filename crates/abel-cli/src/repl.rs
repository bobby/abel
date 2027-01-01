//! The interactive session.

use crate::events::{Bell, Event, Events};
use crate::listen::Server;
use crate::{Access, Result, hints, plain, use_color, warn};
use abel_compiler::NoLoader;
use abel_session::heap::{Memory, Usage};
use abel_session::{Evaluated, Project, Session};
use abel_syntax::{Diagnostic, Kind, Sources, read_all, read_one};
use abel_wit::Packages;
use rustyline::error::ReadlineError;
use rustyline::history::DefaultHistory;
use rustyline::validate::{ValidationContext, ValidationResult, Validator};
use rustyline::{Completer, Editor, Helper, Highlighter, Hinter};
use std::collections::BTreeMap;
use std::fmt::Write;
use std::io::{IsTerminal, Read};
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::atomic::AtomicBool;
use std::sync::mpsc::{Receiver, Sender, channel};

const HELP: &str = "\
Type an expression or a definition to evaluate it.

  (ns user (:require [shop.pricing :as p]))   use a namespace of the project
  (type form)                                 show a type, without evaluating the form
  :repl/cancel                                cancel all tasks that `spawn` started
  :repl/help                                  show this
  :repl/mark                                  remember what is in memory now
  :repl/memory                                list what is in memory, and changes since then
  :repl/quit                                  leave, as Ctrl-D does

With `abel repl --serve`, requests are answered by the last function with `^:http-handler`.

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
    let warnings = session.take_warnings();
    warn(&session.compiler.sources, warnings);
    Ok(session)
}

/// Starts a session. With `listen`, editors can connect to that address, and with `web`, the
/// session's handler answers HTTP requests there.
pub fn run(access: &Access, listen: Option<&str>, web: Option<&str>) -> Result<ExitCode> {
    let interactive = std::io::stdin().is_terminal();
    let color = use_color(std::io::stdout());
    let mut session = open_session(color)?;
    access.grant(session.host())?;
    session.compiler.keep_last = true;
    let events = Events::new(session.interrupter());
    let mut server = match listen {
        Some(address) => {
            let current = std::env::current_dir().map_err(plain)?;
            let directory = Project::find(&current).unwrap_or(current);
            Some(Server::new(address, &directory, &events, session.interrupter())?)
        }
        None => None,
    };
    let interrupter = session.interrupter();
    let remover = server.as_ref().map(Server::remover);
    let leave = move || remover.iter().for_each(|remove| remove());
    let leave_at_signal = leave.clone();
    // While a line is being edited, the terminal doesn't send this signal.
    ctrlc::set_handler(move || {
        if interactive {
            interrupter.interrupt();
        } else {
            leave_at_signal();
            std::process::exit(130);
        }
    })
    .map_err(plain)?;
    if let Some(address) = web {
        let listener = crate::serve::listen(address)?;
        session.serve(listener).map_err(plain)?;
    }
    if !interactive && server.is_none() && web.is_none() {
        let mut text = String::new();
        std::io::stdin().read_to_string(&mut text).map_err(plain)?;
        let mut ok = evaluate(&mut session, "stdin", &text, color, &mut None) != Some(false);
        // As in a component, tasks can take longer than the code that starts them.
        session.run_tasks(&AtomicBool::new(false));
        session.cancel_tasks();
        ok &= !show_failures(&mut session, color);
        return Ok(if ok { ExitCode::SUCCESS } else { ExitCode::FAILURE });
    }

    println!("Abel {}. Type :repl/help for help.", env!("CARGO_PKG_VERSION"));
    if let Some(server) = &server {
        let (address, file) = (server.address, server.file.display());
        println!("Editors can connect to {address}, as {file} tells them.");
        if !address.ip().is_loopback() {
            println!("Other computers can too. Nothing that they send or receive is encrypted.");
        }
    }
    let result = match interactive {
        true => std::thread::scope(|scope| {
            // This ends once nothing asks for another line.
            let (ask, prompts) = channel();
            let bell = events.bell();
            let lines = scope.spawn(move || read_lines(&prompts, &bell));
            let server = server.as_mut();
            let result = serve(&mut session, &events, server, Some(ask), web.is_some(), color);
            lines.join().unwrap();
            result
        }),
        false => serve(&mut session, &events, server.as_mut(), None, web.is_some(), color),
    };
    leave();
    result.map(|()| ExitCode::SUCCESS)
}

/// Does what the user and editors ask for, until the user leaves. `ask` starts reading a line
/// at the terminal, if there is one.
fn serve(
    session: &mut Session,
    events: &Events,
    mut server: Option<&mut Server>,
    ask: Option<Sender<String>>,
    answers_requests: bool,
    color: bool,
) -> Result<()> {
    let (mut mark, mut is_reading) = (None, false);
    // Why requests can't be answered, and whether the user knows that there is no handler.
    let (mut broken, mut is_told) = (String::new(), false);
    // Failures that the user hasn't seen, because that would disturb what they type.
    let mut unseen = Vec::new();
    loop {
        if answers_requests {
            let problem = match session.keep_serving() {
                Ok(true) => String::new(),
                Ok(false) if is_told => String::new(),
                Ok(false) => {
                    is_told = true;
                    "note: requests wait until there is a function with `^:http-handler`".into()
                }
                Err(error) => error.render(&session.compiler.sources, color),
            };
            // The same problem is there after each form.
            if problem != broken && !problem.is_empty() {
                unseen.push(problem.clone());
            }
            broken = problem;
            for failure in session.take_handler_failures() {
                let message = format!("the handler returned the error `{failure}`");
                unseen.push(plain(message));
            }
        }
        for failure in failures(session) {
            unseen.push(failure.render(&session.compiler.sources, color));
            if let Some(server) = &server {
                server.tell(&session.compiler.sources, &failure);
            }
        }
        if !is_reading {
            unseen.drain(..).for_each(|failure| println!("{failure}"));
        }
        if let Some(ask) = ask.as_ref().filter(|_| !is_reading) {
            is_reading = ask.send(format!("{}=> ", session.compiler.namespace())).is_ok();
        }
        match (events.next(session), &mut server) {
            (Event::Line(line), _) => {
                is_reading = false;
                match line {
                    Ok(text) => {
                        if evaluate(session, "repl", &text, color, &mut mark).is_none() {
                            return Ok(());
                        }
                    }
                    Err(ReadlineError::Interrupted) => {}
                    Err(ReadlineError::Eof) => return Ok(()),
                    Err(error) => return Err(plain(error)),
                }
            }
            (Event::Connected(client, stream), Some(server)) => {
                server.connected(client, stream, session.compiler.namespace());
            }
            (Event::Request(client, request), Some(server)) => {
                server.handle(session, client, &request);
            }
            (Event::Gone(client), Some(server)) => server.gone(client),
            (Event::Failure, _) => {}
            _ => unreachable!("only a server has clients"),
        }
    }
}

/// Reads a line for each prompt.
fn read_lines(prompts: &Receiver<String>, bell: &Bell) {
    let mut editor = match Editor::<Unfinished, DefaultHistory>::new() {
        Ok(editor) => editor,
        Err(error) => return bell.ring(Event::Line(Err(error))),
    };
    editor.set_helper(Some(Unfinished));
    let history = history_file();
    if let Some(path) = &history {
        // There is none on the first run.
        let _ = editor.load_history(path);
    }
    for prompt in prompts {
        let line = editor.readline(&prompt);
        if let Ok(text) = &line
            && !text.trim().is_empty()
        {
            let _ = editor.add_history_entry(text);
        }
        bell.ring(Event::Line(line));
    }
    if let Some(path) = history {
        let saved =
            path.parent().map_or(Ok(()), std::fs::create_dir_all).map_err(|e| e.to_string());
        if let Err(e) = saved.and_then(|()| editor.save_history(&path).map_err(|e| e.to_string())) {
            eprintln!("{}", plain(format!("can't save history: {e}")));
        }
    }
}

/// The problems that no form reports.
fn failures(session: &mut Session) -> Vec<Diagnostic> {
    let mut failures = session.take_failures();
    failures.extend(session.take_task_failures());
    failures
}

/// Shows the problems that no form reports. Returns whether there are any.
fn show_failures(session: &mut Session, color: bool) -> bool {
    let failures = failures(session);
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
/// `None` if one asked to leave. `mark` is what was in memory when that was last remembered.
fn evaluate(
    session: &mut Session,
    name: &str,
    text: &str,
    color: bool,
    mark: &mut Option<Memory>,
) -> Option<bool> {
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
                "mark" | "memory" => match session.memory() {
                    Ok(memory) if &*keyword.name == "mark" => {
                        *mark = Some(memory);
                        println!("`:repl/memory` will show what changes from now on.");
                    }
                    Ok(memory) => print!("{}", describe_memory(&memory, mark.as_ref())),
                    Err(error) => println!("{}", plain(error)),
                },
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
            Ok(evaluated) => {
                print(session, &evaluated, color);
                for warning in session.take_warnings() {
                    println!("\n{}", warning.render(&session.compiler.sources, color));
                }
            }
            Err(error) => {
                ok = false;
                println!("{}", error.render(&session.compiler.sources, color));
            }
        }
        for hint in hints(session.grants()) {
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

/// Lists what is in memory, the largest first, with what changed since `mark`.
fn describe_memory(memory: &Memory, mark: Option<&Memory>) -> String {
    let mut out = String::new();
    let heading = if mark.is_some() { "since mark" } else { "" };
    let mut list = |title: &str,
                    now: &BTreeMap<String, Usage>,
                    before: Option<&BTreeMap<String, Usage>>| {
        let mut rows: Vec<(&String, Usage)> = now.iter().map(|(ty, usage)| (ty, *usage)).collect();
        let gone = before.into_iter().flatten().filter(|(ty, _)| !now.contains_key(*ty));
        rows.extend(gone.map(|(ty, _)| (ty, Usage::default())));
        rows.sort_by_key(|(_, usage)| std::cmp::Reverse(usage.bytes));
        if rows.is_empty() {
            return;
        }
        writeln!(out, "{:>10} {:>10} {heading:>10}  {title}", "count", "bytes").unwrap();
        for (ty, usage) in rows {
            let old = before.map(|all| all.get(ty).map_or(0, |usage| usage.count));
            let change = match old.map(|old| usage.count as i64 - old as i64) {
                None | Some(0) => String::new(),
                Some(change) => format!("{change:+}"),
            };
            let Usage { count, bytes } = usage;
            writeln!(out, "{count:>10} {bytes:>10} {change:>10}  {ty}").unwrap();
        }
    };
    list("values", &memory.values, mark.map(|mark| &mark.values));
    list("resources and streams", &memory.handles, mark.map(|mark| &mark.handles));
    if out.is_empty() {
        out.push_str("There is nothing in memory.\n");
    }
    let count = |count: usize, what: &str| match count {
        1 => format!("1 {what}"),
        _ => format!("{count} {what}s"),
    };
    let Usage { count: lost, bytes } = memory.lost;
    if lost > 0 {
        let lost = count(lost, "value");
        let what = format!("Nothing refers to {lost} with {bytes} bytes, and nothing frees them");
        writeln!(out, "\n{what}.").unwrap();
    }
    for circles in &memory.circles {
        let types: Vec<_> = circles.types.iter().map(|ty| format!("`{ty}`")).collect();
        let state = if circles.in_use { "in use" } else { "lost" };
        let number = count(circles.count, "circle");
        writeln!(out, "{number} of references {state}, through {}", types.join(", ")).unwrap();
    }
    if !memory.circles.is_empty() {
        out.push_str("A `Weak` reference in each would let it be freed.\n");
    }
    out
}
