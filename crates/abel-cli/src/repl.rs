//! The prompt: shows what the engine does, and turns what the user types into requests.

use crate::listen::Server;
use crate::{Access, Result, hint, plain, use_color, warn};
use abel_compiler::NoLoader;
use abel_repl::{
    Action, Answer, BranchInfo, Broken, Built, Client, Code, Command, Engine, Event, Listener,
    Moved, Outcome, Recording, Replayed, Request, Role, Size, Stream, What, is_unfinished,
};
use abel_session::heap::{Memory, Usage};
use abel_session::standard::{Process, Source};
use abel_session::{Project, Session};
use abel_syntax::{Kind, Located, Sources, read_one};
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
  :repl/branches                              list the branches of this session
  :repl/build                                 say what component this makes, and what no file has
  :repl/build \"shop.wasm\"                     also write it
  :repl/cancel                                cancel all tasks that `spawn` started
  :repl/close 2                               forget a branch
  :repl/fork                                  try something in a new branch, and go back with switch
  :repl/help                                  show this
  :repl/mark                                  remember what is in memory now
  :repl/memory                                list what is in memory, and changes since then
  :repl/quit                                  leave, as Ctrl-D does
  :repl/shadow off                            don't say what works here but not in a file
  :repl/switch 2                              go on in another branch
  :repl/undo                                  go back to before the last form, also in memory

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

/// What the files of a log have.
#[derive(Clone, Copy, PartialEq, Eq, clap::ValueEnum)]
pub enum Log {
    /// What is typed and printed
    Events,
    /// Also all that came from outside, so that `abel replay` can do the same again
    Effects,
}

/// Opens the project in this directory. With `records`, the session keeps what it gets from outside.
pub fn open_session(color: bool, records: bool) -> Result<(Session, Option<Project>)> {
    let error = |e| plain(format!("{e:#}"));
    let current = std::env::current_dir().map_err(plain)?;
    let Some(root) = Project::find(&current) else {
        let mut session = Session::new(Box::new(NoLoader), Packages::wasi()).map_err(error)?;
        if records {
            session.record();
        }
        return Ok((session, None));
    };
    let mut project = Project::open(&root, color)?;
    project.finds_tests = true;
    let mut session = project.session().map_err(error)?;
    if records {
        session.record();
    }
    // A broken project is no reason not to start: the session can help to fix it.
    for namespace in project.namespaces().map_err(plain)? {
        if let Err(error) = session.require(&namespace) {
            eprintln!("{}", error.render(&session.compiler.sources, color));
        }
    }
    let warnings = session.take_warnings();
    warn(&session.compiler.sources, warnings);
    Ok((session, Some(project)))
}

/// Starts a session. With `listen`, editors can connect to that address, and with `web`, the
/// session's handler answers HTTP requests there. With `log`, all that happens is written to files.
pub fn run(
    access: &Access,
    listen: Option<&str>,
    web: Option<&str>,
    log: Option<Log>,
) -> Result<ExitCode> {
    let interactive = std::io::stdin().is_terminal();
    let color = use_color(std::io::stdout());
    let (mut session, project) = open_session(color, log == Some(Log::Effects))?;
    let packed = project.as_ref().map(Project::pack).transpose().map_err(plain)?;
    access.grant(session.host())?;
    let interrupter = session.interrupter();
    let mut engine = Engine::new(session);
    engine.shadow(project, interactive);
    if let Some(log) = log {
        let project = project_directory()?;
        let directory = match log {
            Log::Events => engine.record(&project),
            Log::Effects => engine.record_effects(&project, &packed.unwrap_or_default()),
        };
        let directory = directory.map_err(|e| plain(format!("can't write a log: {e}")))?;
        let what = match log {
            Log::Events => "All that is typed and printed",
            Log::Effects => "All that is typed, printed and received from outside",
        };
        eprintln!("{what} is written to {}, also passwords.", directory.display());
    }
    let server = match listen {
        Some(address) => Some(Server::new(address, &project_directory()?)?),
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

/// Does again what a session did whose log has effects, and compares the results. At a terminal, a
/// prompt follows that has the values of then. Without a directory, it is the last session of this
/// project.
pub fn replay(directory: Option<PathBuf>) -> Result<ExitCode> {
    let (interactive, color) = (std::io::stdin().is_terminal(), use_color(std::io::stdout()));
    let mut recording = Recording::read(&find_log(directory)?).map_err(plain)?;
    if !recording.is_of_this_version() {
        eprintln!(
            "This log is from Abel {}, and this is {}, which can do something else.",
            recording.abel,
            env!("CARGO_PKG_VERSION")
        );
    }
    let session = recording.session().map_err(plain)?;
    let interrupter = session.interrupter();
    let mut engine = Engine::new(session);
    ctrlc::set_handler(move || interrupter.interrupt()).map_err(plain)?;
    let replayed = engine.replay(&recording);
    drop(recording);
    println!("{}", describe_replayed(&replayed));
    if interactive {
        println!("The prompt goes on from there. Nothing outside of the session can be reached.");
        let (signals, answers) = channel();
        let screen = Arc::new(Mutex::new(Screen { color, ..Screen::default() }));
        let printer = Printer { screen: screen.clone(), signals };
        let client = engine.door().join(Role::Owner, printer);
        let terminal = Terminal { client, answers, screen, mark: None };
        std::thread::scope(|scope| {
            let lines = scope.spawn(move || terminal.read_lines());
            engine.run();
            lines.join().unwrap()
        })?;
    }
    Ok(if replayed.problem.is_none() { ExitCode::SUCCESS } else { ExitCode::FAILURE })
}

fn describe_replayed(replayed: &Replayed) -> String {
    let Replayed { forms, skipped, problem, unfinished, is_cut_off } = replayed;
    let forms = if *forms == 1 { "1 form".to_owned() } else { format!("{forms} forms") };
    let mut out = match problem {
        None => format!("Replayed {forms}, with the same results."),
        Some((form, problem)) => {
            let place = match form {
                Some(form) => format!("in `{}`", short(form)),
                None => "after that".to_owned(),
            };
            format!("Replayed {forms} with the same results. Then, {place}, {problem}.")
        }
    };
    if *skipped > 0 {
        write!(out, "\nLeft out, since a macro was interrupted in them: {skipped}.").unwrap();
    }
    if let Some(form) = unfinished {
        write!(out, "\nThe session ended while this ran, which is left out: {}", short(form))
            .unwrap();
    }
    if *is_cut_off {
        out += "\nThe session ended while tasks were busy, so these are stopped.";
    }
    out
}

/// The directory of the project, or else the current one.
pub fn project_directory() -> Result<PathBuf> {
    let current = std::env::current_dir().map_err(plain)?;
    Ok(Project::find(&current).unwrap_or(current))
}

/// The directory of a log, by default that of the last session of this project.
fn find_log(directory: Option<PathBuf>) -> Result<PathBuf> {
    match directory {
        Some(directory) => Ok(directory),
        None => abel_repl::last_log(&project_directory()?)
            .map_err(plain)?
            .ok_or_else(|| plain("no session has a log here; `abel repl --log` writes one")),
    }
}

/// Shows what happened in a session whose log is in a directory. Without one, it is the last session
/// of this project.
pub fn show_log(directory: Option<PathBuf>) -> Result<ExitCode> {
    let directory = find_log(directory)?;
    let events = abel_repl::read_log(&directory)
        .map_err(|e| plain(format!("can't read the log in {}: {e}", directory.display())))?;
    let mut screen = Screen { color: use_color(std::io::stdout()), ..Screen::default() };
    for event in &events {
        match &event.what {
            What::Submitted(form) if form.is_file => println!("; loads {}", form.file),
            What::Submitted(form) => println!("{}=> {}", form.namespace, form.text),
            what => _ = screen.show(what.clone()),
        }
    }
    if abel_repl::unfinished(&events).is_some() {
        println!("; The session ended while this ran. It may have had effects.");
    }
    Ok(ExitCode::SUCCESS)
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

    /// Shows what a request of the terminal led to. Returns whether that is still possible.
    fn show(&mut self, what: What) -> bool {
        match what {
            What::Output(stream, text) => {
                let result = match stream {
                    Stream::Output => print(std::io::stdout().lock(), &text),
                    Stream::Error => print(std::io::stderr().lock(), &text),
                };
                return result.is_ok();
            }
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
            // The answer says more.
            What::Switched { .. } | What::Undone { .. } => {}
            what => self.describe(&what).iter().for_each(|text| println!("{text}")),
        }
        true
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
            What::Unbuildable(one) => {
                let message = format!("this works here, but not in a file: {}", one.message);
                Located { message, is_warning: true, ..one.clone() }.render(self.color)
            }
            What::Denied(access) => hint(*access).to_owned(),
            What::Restarted(all) => format!("note: {all}"),
            What::NoHandler => {
                "note: requests wait until there is a function with `^:http-handler`".to_owned()
            }
            What::HandlerBroken(all) | What::Rejected(all) | What::Failed(all) => {
                all.iter().map(|one| one.render(self.color)).collect::<Vec<_>>().join("\n")
            }
            What::HandlerFailed(error) => {
                plain(format!("the handler returned the error `{error}`"))
            }
            What::LogFailed(problem) => plain(problem),
            What::Switched { branch, .. } => {
                format!("note: another client switched to branch {branch}, and this prompt with it")
            }
            What::Undone { branch, from, forms } => {
                let forms: Vec<_> = forms.iter().map(|form| format!("`{}`", short(form))).collect();
                format!(
                    "note: another client undid {}; this is branch {branch} now, and \
                     `:repl/switch {from}` goes back",
                    forms.join(", ")
                )
            }
            What::Started { .. }
            | What::Submitted(_)
            | What::Read { .. }
            | What::Prepared { .. }
            | What::Evaluated { .. }
            | What::Output(..)
            | What::Forked { .. }
            | What::Closed(_)
            | What::Done(_) => return None,
        })
    }
}

fn print(mut to: impl std::io::Write, text: &str) -> std::io::Result<()> {
    to.write_all(text.as_bytes())?;
    to.flush()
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
            // What a task writes doesn't wait, as if it were a program of its own.
            (what, Some(_)) | (what @ What::Output(..), None) => return screen.show(what),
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

    fn input(&mut self, count: usize) -> Option<std::io::Result<Vec<u8>>> {
        Process.read(count)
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
                    let (value, end) = match &*name {
                        "build" | "close" | "shadow" | "switch" | "undo" => {
                            argument(&code.text, end)
                        }
                        _ => (None, end),
                    };
                    all_ok &= self.command(&name, value);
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

    /// Returns whether it worked.
    fn command(&mut self, name: &str, value: Option<Kind>) -> bool {
        match name {
            "build" => {
                let path = match value {
                    Some(Kind::String(path)) => Some(PathBuf::from(&*path)),
                    _ => None,
                };
                match self.ask(Action::Build { path }) {
                    Ok(Answer::Built(built)) => {
                        let color = self.screen.lock().unwrap().color;
                        print!("{}", describe_built(&built, color));
                        return built.problems.is_empty();
                    }
                    Ok(_) => unreachable!("that is no answer to this"),
                    Err(problem) => println!("{}", plain(problem)),
                }
                return false;
            }
            "shadow" => {
                let has_notes = match value {
                    Some(Kind::Symbol(word)) if *word.name == *"off" => false,
                    Some(Kind::Symbol(word)) if *word.name == *"on" => true,
                    _ => {
                        println!("{}", plain("`:repl/shadow` needs `on` or `off`"));
                        return false;
                    }
                };
                match self.ask(Action::Notes(has_notes)) {
                    Ok(_) if has_notes => println!("What works here but not in a file is shown."),
                    Ok(_) => println!("`:repl/build` still says what wouldn't work in a file."),
                    Err(problem) => println!("{}", plain(problem)),
                }
            }
            "fork" => return self.change_branch(Action::Fork { at: None }),
            "undo" => {
                let nearest = match &value {
                    None => false,
                    Some(Kind::Symbol(word)) if *word.name == *"nearest" => true,
                    _ => {
                        println!("{}", plain("only `nearest` can follow `:repl/undo`"));
                        return false;
                    }
                };
                return self.change_branch(Action::Undo { nearest });
            }
            "close" | "switch" => {
                let number = match &value {
                    Some(Kind::Int(text)) => text.to_string().parse().ok(),
                    _ => None,
                };
                let Some(number) = number else {
                    println!("{}", plain(format!("`:repl/{name}` needs the number of a branch")));
                    return false;
                };
                return self.change_branch(match name {
                    "close" => Action::Close(number),
                    _ => Action::Switch(number),
                });
            }
            "branches" => return self.change_branch(Action::Branches),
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
        true
    }

    /// Returns whether it worked.
    fn change_branch(&mut self, action: Action) -> bool {
        match self.ask(action) {
            Ok(Answer::Moved(moved)) => print!("{}", describe_moved(&moved)),
            Ok(Answer::Branches(all)) => print!("{}", describe_branches(&all)),
            Ok(_) => println!("It is closed."),
            Err(problem) => {
                println!("{}", plain(problem));
                return false;
            }
        }
        true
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

/// What follows a command on its line, if it is a string, a word or a number. Returns where that ends, too.
fn argument(text: &str, start: usize) -> (Option<Kind>, usize) {
    let line = text[start..].lines().next().unwrap_or_default();
    let file = Sources::default().add("", text);
    match read_one(file, &text[..start + line.len()], start) {
        Ok(Some((form, end)))
            if matches!(form.kind, Kind::String(_) | Kind::Symbol(_) | Kind::Int(_)) =>
        {
            (Some(form.kind), end)
        }
        _ => (None, start),
    }
}

fn describe_built(built: &Built, color: bool) -> String {
    let mut out = String::new();
    built.problems.iter().for_each(|one| writeln!(out, "{}", one.render(color)).unwrap());
    match &built.size {
        _ if !built.problems.is_empty() => out.push_str("This makes no component yet.\n"),
        None => out.push_str(
            "All of this could be in files. Nothing is exported, so there is no component.\n",
        ),
        Some(Size { component, code, before }) => {
            let change = match before.map(|before| *component as i64 - before as i64) {
                None | Some(0) => String::new(),
                Some(change) => format!(", {change:+} since the last time"),
            };
            let what = format!("component of {component} bytes, of which {code} are code{change}");
            match &built.file {
                Some(file) => writeln!(out, "wrote {file}, a {what}").unwrap(),
                None => writeln!(out, "This makes a {what}.").unwrap(),
            }
        }
    }
    for (title, names) in [
        ("No file has", &built.only_here),
        ("Different in a file:", &built.changed),
        ("Only in a file:", &built.only_in_files),
    ] {
        if !names.is_empty() {
            writeln!(out, "{title} {}.", names.join(", ")).unwrap();
        }
    }
    out
}

/// The first line of a form.
fn short(text: &str) -> String {
    let line = text.lines().next().unwrap_or_default();
    match line.char_indices().nth(60) {
        Some((end, _)) => format!("{} ...", &line[..end]),
        None if line.len() < text.len() => format!("{line} ..."),
        None => line.to_owned(),
    }
}

fn describe_moved(moved: &Moved) -> String {
    let Moved { branch, undone, back, tasks, handles, .. } = moved;
    let mut out = String::new();
    let count = |count: usize, one: &str, more: &str| match count {
        1 => format!("1 {one}"),
        _ => format!("{count} {more}"),
    };
    match back {
        Some(back) => {
            for text in undone {
                writeln!(out, "Undone: {}", short(text)).unwrap();
            }
            out.push_str("Files, requests, output and what components did stay as they are.\n");
            writeln!(out, "This is branch {branch} now. `:repl/switch {back}` goes back.").unwrap();
        }
        None => writeln!(out, "This is branch {branch} now.").unwrap(),
    }
    if back.is_some() {
        if *tasks > 0 {
            let tasks = count(*tasks, "task", "tasks");
            writeln!(out, "Left out, since tasks can't go back: {tasks}.").unwrap();
        }
        if *handles > 0 {
            let handles = count(*handles, "stream or resource", "streams or resources");
            writeln!(out, "Used or closed since then, and so gone: {handles}.").unwrap();
        }
        return out;
    }
    let mut lost = Vec::new();
    if *tasks > 0 {
        lost.push(count(*tasks, "task", "tasks"));
    }
    if *handles > 0 {
        lost.push(count(*handles, "stream or resource", "streams or resources"));
    }
    if !lost.is_empty() {
        writeln!(out, "Left out, since no copy can have it: {}.", lost.join(" and ")).unwrap();
    }
    out
}

fn describe_branches(all: &[BranchInfo]) -> String {
    let mut out = String::new();
    for BranchInfo { branch, forms, last, has_tasks, is_current, .. } in all {
        let mark = if *is_current { '*' } else { ' ' };
        let forms = if *forms == 1 { "1 form".to_owned() } else { format!("{forms} forms") };
        write!(out, "{mark} {branch:>3}  {forms}").unwrap();
        if let Some(last) = last {
            write!(out, ", last {}", short(last)).unwrap();
        }
        if *has_tasks && !is_current {
            out.push_str(", with paused tasks");
        }
        out.push('\n');
    }
    out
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
