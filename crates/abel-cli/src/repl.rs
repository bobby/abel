//! The prompt: shows what the engine does, and turns what the user types into requests.

use crate::listen::Server;
use crate::{Access, Result, hint, plain, use_color, warn};
use abel_compiler::NoLoader;
use abel_repl::{
    Action, Answer, Broken, Client, Code, Command, Engine, Event, Listener, Outcome, Request, Role,
    What, is_unfinished,
};
use abel_session::heap::{Memory, Usage};
use abel_session::{Project, Session};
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
use std::sync::mpsc::{Receiver, Sender, channel};
use std::sync::{Arc, Mutex};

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
        Ok(match is_unfinished(context.input()) {
            true => ValidationResult::Incomplete,
            false => ValidationResult::Valid(None),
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
    let interrupter = session.interrupter();
    let mut engine = Engine::new(session);
    let server = match listen {
        Some(address) => {
            let current = std::env::current_dir().map_err(plain)?;
            let directory = Project::find(&current).unwrap_or(current);
            Some(Server::new(address, &directory)?)
        }
        None => None,
    };
    let remover = server.as_ref().map(Server::remover);
    let leave = move || remover.iter().for_each(|remove| remove());
    let leave_at_signal = leave.clone();
    // While a line is being edited, the terminal doesn't send this signal. Otherwise the user waits,
    // maybe for something that an editor started.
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
        engine.serve(crate::serve::listen(address)?).map_err(plain)?;
    }

    let (signals, answers) = channel();
    let screen = Arc::new(Mutex::new(Screen { color, ..Screen::default() }));
    let printer = Printer { screen: screen.clone(), signals };
    let client = engine.door().join(Role::Owner, printer);
    let mut terminal = Terminal { client, answers, screen, mark: None };
    if !interactive && server.is_none() && web.is_none() {
        let mut text = String::new();
        std::io::stdin().read_to_string(&mut text).map_err(plain)?;
        let ok = std::thread::scope(|scope| {
            let evaluates = scope.spawn(move || {
                let ok = terminal.evaluate("stdin", text) != Some(false);
                // As in a component, tasks can take longer than the code that starts them.
                let finished = terminal.ask(Action::Finish);
                let had_failures = terminal.screen.lock().unwrap().has_failures;
                ok && !had_failures && matches!(finished, Ok(Answer::Finished(true)))
            });
            engine.run();
            evaluates.join().unwrap()
        });
        return Ok(if ok { ExitCode::SUCCESS } else { ExitCode::FAILURE });
    }

    println!("Abel {}. Type :repl/help for help.", env!("CARGO_PKG_VERSION"));
    if let Some(server) = server {
        let (address, file) = (server.address, server.file.display());
        println!("Editors can connect to {address}, as {file} tells them.");
        if !address.ip().is_loopback() {
            println!("Other computers can too. Nothing that they send or receive is encrypted.");
        }
        server.start(engine.door());
    }
    let result = match interactive {
        true => std::thread::scope(|scope| {
            let lines = scope.spawn(move || terminal.read_lines());
            engine.run();
            lines.join().unwrap()
        }),
        false => {
            // Nothing is typed, so the terminal never leaves.
            engine.run();
            Ok(())
        }
    };
    leave();
    result.map(|()| ExitCode::SUCCESS)
}

/// What is shown, and what waits for that.
#[derive(Default)]
struct Screen {
    color: bool,
    /// Whether the user types, or waits for something that they typed.
    is_busy: bool,
    /// What no request led to, while showing it would disturb the user.
    unseen: Vec<String>,
    /// Warnings about a form, which come after its result.
    warnings: Vec<String>,
    /// Whether a task failed that no request waited for.
    has_failures: bool,
}

impl Screen {
    fn show_unseen(&mut self) {
        self.unseen.drain(..).for_each(|text| println!("{text}"));
    }

    /// Shows what a request of the terminal led to.
    fn show(&mut self, what: What) {
        match what {
            What::Evaluated { outcome, broken } => {
                match outcome {
                    Outcome::Value { text, .. } | Outcome::Type(text) => println!("{text}"),
                    Outcome::Defined { name, ty, .. } => println!("; {name} : {ty}"),
                    Outcome::Namespace(name) => println!("; in {name}"),
                    Outcome::Loaded => {}
                }
                self.show_broken(&broken);
                self.warnings.drain(..).for_each(|text| println!("\n{text}"));
            }
            What::Diagnostic(one) if one.is_warning => self.warnings.push(one.render(self.color)),
            what => self.describe(&what).iter().for_each(|text| println!("{text}")),
        }
    }

    fn show_broken(&self, broken: &[Broken]) {
        if broken.is_empty() {
            return;
        }
        let names: Vec<_> = broken.iter().map(|one| format!("`{}`", one.name)).collect();
        println!(
            "\nThis change breaks {}. Calling them will fail until they are fixed.\n",
            names.join(", ")
        );
        for reason in broken.iter().flat_map(|one| &one.reasons) {
            println!("{}", reason.render(self.color));
        }
    }

    /// What goes wrong, with or without a request.
    fn describe(&self, what: &What) -> Option<String> {
        Some(match what {
            What::Diagnostic(one) => one.render(self.color),
            What::Denied(access) => hint(*access).to_owned(),
            What::NoHandler => {
                "note: requests wait until there is a function with `^:http-handler`".to_owned()
            }
            What::HandlerBroken(all) => {
                all.iter().map(|one| one.render(self.color)).collect::<Vec<_>>().join("\n")
            }
            What::HandlerFailed(error) => {
                plain(format!("the handler returned the error `{error}`"))
            }
            What::Evaluated { .. } | What::Output(..) | What::Done(_) => return None,
        })
    }
}

/// What the terminal waits for.
enum Signal {
    Done(Box<std::result::Result<Answer, String>>),
    /// Everything was shown, and the next prompt can have this namespace.
    Rest(String),
}

/// Shows events at once, so that they are in order with what programs write.
struct Printer {
    screen: Arc<Mutex<Screen>>,
    signals: Sender<Signal>,
}

impl Listener for Printer {
    fn hear(&mut self, event: Event) -> bool {
        let mut screen = self.screen.lock().unwrap();
        match (event.what, event.request) {
            (What::Done(result), _) => {
                return self.signals.send(Signal::Done(Box::new(result))).is_ok();
            }
            (what, Some(_)) => screen.show(what),
            (what, None) => {
                screen.has_failures |= matches!(&what, What::Diagnostic(one) if !one.is_warning);
                let text = screen.describe(&what);
                screen.unseen.extend(text);
                if !screen.is_busy {
                    screen.show_unseen();
                }
            }
        }
        true
    }

    fn rest(&mut self, namespace: &str) {
        let _ = self.signals.send(Signal::Rest(namespace.to_owned()));
    }
}

struct Terminal {
    client: Client,
    answers: Receiver<Signal>,
    screen: Arc<Mutex<Screen>>,
    /// What was in memory when that was last remembered.
    mark: Option<Memory>,
}

impl Terminal {
    /// Sends a request and waits until it is done.
    fn ask(&self, action: Action) -> std::result::Result<Answer, String> {
        self.client.send(Request::new("", action));
        loop {
            match self.answers.recv() {
                Ok(Signal::Done(result)) => return *result,
                Ok(Signal::Rest(_)) => {}
                Err(_) => return Err("the session ended".into()),
            }
        }
    }

    /// Evaluates each form and does what commands say. Returns whether all of that worked, or `None`
    /// if one asked to leave.
    fn evaluate(&mut self, name: &str, text: String) -> Option<bool> {
        let (mut code, mut all_ok) = (Code::new(name, text), true);
        loop {
            let action = Action::Eval { code: code.clone(), goes_on: true, has_commands: true };
            match self.ask(action) {
                Ok(Answer::Evaluated { ok, command, .. }) => {
                    all_ok &= ok;
                    let Some(Command { name, end }) = command else { return Some(all_ok) };
                    if name == "quit" {
                        return None;
                    }
                    self.command(&name);
                    code.start = end;
                }
                Ok(_) => unreachable!("that is no answer to this"),
                Err(problem) => {
                    println!("{}", plain(problem));
                    return Some(false);
                }
            }
        }
    }

    fn command(&mut self, name: &str) {
        match name {
            "help" => println!("{HELP}"),
            "mark" | "memory" => match self.ask(Action::Memory) {
                Ok(Answer::Memory(memory)) if name == "mark" => {
                    self.mark = Some(memory);
                    println!("`:repl/memory` will show what changes from now on.");
                }
                Ok(Answer::Memory(memory)) => {
                    print!("{}", describe_memory(&memory, self.mark.as_ref()));
                }
                Ok(_) => unreachable!("that is no answer to this"),
                Err(problem) => println!("{}", plain(problem)),
            },
            "cancel" => match self.ask(Action::Cancel) {
                Ok(Answer::Cancelled(true)) => println!("All tasks are cancelled."),
                _ => println!("There are no tasks."),
            },
            _ => println!("{}", plain(format!("unknown command `:repl/{name}`"))),
        }
    }

    /// Waits until everything was shown. Returns the namespace.
    fn rest(&self) -> String {
        loop {
            match self.answers.recv() {
                Ok(Signal::Rest(namespace)) => return namespace,
                Ok(Signal::Done(_)) => {}
                // Reading the next line will lead to the same.
                Err(_) => return String::new(),
            }
        }
    }

    /// Evaluates what the user types, until they leave.
    fn read_lines(mut self) -> Result<()> {
        let mut editor = Editor::<Unfinished, DefaultHistory>::new().map_err(plain)?;
        editor.set_helper(Some(Unfinished));
        let history = history_file();
        if let Some(path) = &history {
            // There is none on the first run.
            let _ = editor.load_history(path);
        }
        let mut namespace = self.rest();
        let result = loop {
            {
                let mut screen = self.screen.lock().unwrap();
                screen.show_unseen();
                screen.is_busy = true;
            }
            match editor.readline(&format!("{namespace}=> ")) {
                Ok(text) => {
                    if !text.trim().is_empty() {
                        let _ = editor.add_history_entry(&text);
                    }
                    if self.evaluate("repl", text).is_none() {
                        break Ok(());
                    }
                    namespace = self.rest();
                }
                Err(ReadlineError::Interrupted) => {}
                Err(ReadlineError::Eof) => break Ok(()),
                Err(error) => break Err(plain(error)),
            }
        };
        if let Some(path) = history {
            let saved =
                path.parent().map_or(Ok(()), std::fs::create_dir_all).map_err(|e| e.to_string());
            let saved = saved.and_then(|()| editor.save_history(&path).map_err(|e| e.to_string()));
            if let Err(e) = saved {
                eprintln!("{}", plain(format!("can't save history: {e}")));
            }
        }
        result
    }
}

fn history_file() -> Option<PathBuf> {
    let state = match std::env::var_os("XDG_STATE_HOME").filter(|v| !v.is_empty()) {
        Some(directory) => PathBuf::from(directory),
        None => PathBuf::from(std::env::var_os("HOME")?).join(".local/state"),
    };
    Some(state.join("abel/history"))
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
