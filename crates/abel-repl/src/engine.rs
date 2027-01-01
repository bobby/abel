use crate::client::{Door, Listener, Message, Role, Shared};
use crate::event::{Answer, Broken, Command, Event, Found, Outcome, Stream, What, locate};
use crate::request::{Action, Code, Request};
use abel_session::standard::{Input, Streams};
use abel_session::wasi::Access;
use abel_session::{Error, Evaluated, Interrupter, Session};
use abel_syntax::{Diagnostic, FileId, Kind, Sources, Symbol, read_one};
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::net::TcpListener;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{Receiver, channel};
use std::sync::{Arc, Mutex};

/// The largest line or column that code can start at.
const LAST: usize = 64 << 20;

/// Something can't be done, and this says why.
type Result<T> = std::result::Result<T, String>;

type Ear = Arc<Mutex<Box<dyn Listener>>>;

/// Owns a session, and does what its clients ask for, one request at a time. Tasks go on between
/// them.
pub struct Engine {
    session: Session,
    door: Door,
    messages: Receiver<Message>,
    clients: BTreeMap<u64, Member>,
    serving: Option<Serving>,
}

struct Member {
    role: Role,
    ear: Ear,
    namespace: String,
}

/// What clients know about the handler of HTTP requests.
#[derive(Default)]
struct Serving {
    knows_of_none: bool,
    problem: Vec<abel_syntax::Located>,
}

impl Engine {
    pub fn new(mut session: Session) -> Self {
        session.compiler.keep_last = true;
        let (sender, messages) = channel();
        let (shared, interrupter) = (Arc::<Shared>::default(), session.interrupter());
        let door = Door { sender, shared, interrupter };
        Self { session, door, messages, clients: BTreeMap::new(), serving: None }
    }

    pub fn door(&self) -> Door {
        self.door.clone()
    }

    /// Lets the session's handler answer the HTTP requests that come to a listener.
    pub fn serve(&mut self, listener: TcpListener) -> std::io::Result<()> {
        self.session.serve(listener)?;
        self.serving = Some(Serving::default());
        Ok(())
    }

    /// Does what clients ask for, until the owner leaves.
    pub fn run(&mut self) {
        // Nobody would hear what is wrong before the first has joined.
        let mut message = self.messages.recv().ok();
        loop {
            match message {
                Some(Message::Joined(id, role, listener)) => {
                    let namespace = self.session.compiler.namespace().to_owned();
                    let ear = Arc::new(Mutex::new(listener));
                    self.clients.insert(id, Member { role, ear, namespace });
                }
                Some(Message::Request(id, request)) => self.handle(id, request),
                Some(Message::Left(id)) => {
                    let left = self.clients.remove(&id);
                    if left.is_some_and(|client| client.role == Role::Owner) {
                        return;
                    }
                }
                None => {}
            }
            self.tell_news();
            for member in self.clients.values() {
                member.ear.lock().unwrap().rest(&member.namespace);
            }
            message = self.next();
        }
    }

    /// Waits for the next message, while tasks go on. Returns nothing if one of them failed.
    fn next(&mut self) -> Option<Message> {
        let (shared, session) = (&self.door.shared, &mut self.session);
        if session.has_tasks() {
            *shared.is_idle.lock().unwrap() = true;
            shared.is_ready.store(false, Ordering::SeqCst);
            // One that came before isn't announced any more.
            let message = self.messages.try_recv();
            if message.is_err() {
                session.run_tasks_until_failure(&shared.is_ready);
            }
            *shared.is_idle.lock().unwrap() = false;
            if let Ok(message) = message {
                return Some(message);
            }
        }
        if session.has_task_failures() {
            return None;
        }
        // There is one, or no task can go on until there is.
        Some(self.messages.recv().expect("this has a sender itself"))
    }

    /// Tells all clients what no request led to.
    fn tell_news(&mut self) {
        let mut news = Vec::new();
        if let Some(serving) = &mut self.serving {
            let problem = match self.session.keep_serving() {
                Ok(is_there) => {
                    if !is_there && !serving.knows_of_none {
                        serving.knows_of_none = true;
                        news.push(What::NoHandler);
                    }
                    Vec::new()
                }
                Err(error) => explain(&self.session.compiler.sources, &error),
            };
            // The same problem is there after each form.
            if problem != serving.problem && !problem.is_empty() {
                news.push(What::HandlerBroken(problem.clone()));
            }
            serving.problem = problem;
            news.extend(self.session.take_handler_failures().into_iter().map(What::HandlerFailed));
        }
        let failures = failures(&mut self.session);
        news.extend(
            locate(&self.session.compiler.sources, &failures).into_iter().map(What::Diagnostic),
        );
        for what in news {
            self.tell(None, what);
        }
    }

    /// Tells all clients except one.
    fn tell(&self, except: Option<u64>, what: What) {
        for (_, client) in self.clients.iter().filter(|(id, _)| Some(**id) != except) {
            client.ear.lock().unwrap().hear(Event { request: None, what: what.clone() });
        }
    }

    fn handle(&mut self, id: u64, request: Request) {
        let Some(member) = self.clients.get(&id) else { return };
        let before = self.session.compiler.namespace().to_owned();
        let mut reply = Reply {
            request: request.id,
            role: member.role,
            ear: member.ear.clone(),
            namespace: member.namespace.clone(),
            interrupter: self.door.interrupter.clone(),
            denied: BTreeSet::new(),
        };
        let namespace = request.namespace.unwrap_or_else(|| reply.namespace.clone());
        *self.door.shared.running.lock().unwrap() = Some(id);
        let result = reply.answer(&mut self.session, &namespace, request.action);
        *self.door.shared.running.lock().unwrap() = None;
        reply.show_denied(&self.session);
        for access in std::mem::take(&mut reply.denied) {
            self.tell(Some(id), What::Denied(access));
        }
        // New clients start in the owner's.
        let home = if reply.role == Role::Owner { &reply.namespace } else { &before };
        self.session.compiler.enter(home);
        reply.send(What::Done(result));
        if let Some(member) = self.clients.get_mut(&id) {
            member.namespace = reply.namespace;
        }
    }
}

/// Answers one request.
struct Reply {
    request: String,
    role: Role,
    ear: Ear,
    /// That of the client after the request.
    namespace: String,
    interrupter: Interrupter,
    /// What was used without being granted.
    denied: BTreeSet<Access>,
}

impl Reply {
    fn send(&self, what: What) {
        self.ear.lock().unwrap().hear(Event { request: Some(self.request.clone()), what });
    }

    fn diagnostics(&self, sources: &Sources, all: &[Diagnostic]) {
        locate(sources, all).into_iter().for_each(|one| self.send(What::Diagnostic(one)));
    }

    fn error(&self, session: &Session, error: &Error) {
        let all = explain(&session.compiler.sources, error);
        all.into_iter().for_each(|one| self.send(What::Diagnostic(one)));
    }

    /// Does what a request asks for.
    fn answer(&mut self, session: &mut Session, namespace: &str, action: Action) -> Result<Answer> {
        // `ns` is what makes a namespace, and a file starts with it.
        let makes_it = match &action {
            Action::Load { .. } => true,
            Action::Eval { code, .. } => starts_with_ns(&code.text),
            _ => false,
        };
        if !session.compiler.enter(namespace) && !makes_it {
            return Err(format!("the namespace `{namespace}` isn't loaded; load its file first"));
        }
        Ok(match action {
            Action::Eval { code, goes_on, has_commands } => {
                let (ok, command) = self.capture(session, |reply, session| {
                    reply.eval(session, &code, goes_on, has_commands)
                })?;
                Answer::Evaluated { ok, namespace: self.namespace.clone(), command }
            }
            Action::Load { file, text } => {
                let ok = self.capture(session, |reply, session| {
                    let result = session.reload_file(&file, &text);
                    reply.show_problems(session);
                    match &result {
                        Ok(all) => {
                            let broken = broken(&session.compiler.sources, all);
                            reply.send(What::Evaluated { outcome: Outcome::Loaded, broken });
                        }
                        Err(error) => reply.error(session, error),
                    }
                    result.is_ok()
                });
                if ok {
                    self.namespace = session.compiler.namespace().to_owned();
                }
                Answer::Evaluated { ok, namespace: self.namespace.clone(), command: None }
            }
            Action::Type(code) => {
                let (file, text, start) = add_source(session, &code)?;
                let form = match read_one(file, &text, start) {
                    Ok(Some((form, _))) => form,
                    Ok(None) => return Err("there is no code in `text`".into()),
                    Err(error) => {
                        self.diagnostics(&session.compiler.sources, &[error.diagnostic]);
                        return Ok(Answer::Nothing);
                    }
                };
                match session.compiler.type_of(&form) {
                    Ok(ty) => Answer::Type(ty),
                    Err(all) => {
                        self.diagnostics(&session.compiler.sources, &all);
                        Answer::Nothing
                    }
                }
            }
            Action::Describe(name) => {
                let state = session.compiler.state();
                let found = parse_name(&name).and_then(|name| state.describe(namespace, &name));
                Answer::Found(found.map(|found| Found::new(&session.compiler.sources, &found)))
            }
            Action::Complete(prefix) => {
                let all = session.compiler.state().complete(namespace, &prefix);
                let sources = &session.compiler.sources;
                let all = all.into_iter().map(|(text, found)| (text, Found::new(sources, &found)));
                Answer::Names(all.collect())
            }
            Action::Source(name) => {
                let compiler = &session.compiler;
                match compiler.state().library_source(&compiler.sources, &name) {
                    Some(text) => Answer::Source(text.to_string()),
                    None => return Err(format!("`{name}` isn't a file of Abel's library")),
                }
            }
            Action::Memory => Answer::Memory(session.memory()?),
            Action::Cancel => {
                let had_tasks = session.has_tasks();
                session.cancel_tasks();
                Answer::Cancelled(had_tasks)
            }
            Action::Finish => {
                session.run_tasks(&AtomicBool::new(false));
                session.cancel_tasks();
                Answer::Finished(!self.show_problems(session))
            }
            Action::Reject(problem) => return Err(problem),
        })
    }

    /// Lets the code of a guest use the client in place of the standard streams.
    fn capture<T>(
        &mut self,
        session: &mut Session,
        action: impl FnOnce(&mut Self, &mut Session) -> T,
    ) -> T {
        if self.role == Role::Owner {
            return action(self, session);
        }
        let output = |stream| {
            let (request, ear) = (self.request.clone(), self.ear.clone());
            let interrupter = self.interrupter.clone();
            Box::new(Output { request, ear, stream, rest: Vec::new(), interrupter })
        };
        let streams = Streams {
            output: output(Stream::Output),
            error: output(Stream::Error),
            input: Input::Other(Box::new(std::io::empty())),
        };
        let before = std::mem::replace(session.streams(), streams);
        let result = action(self, session);
        *session.streams() = before;
        result
    }

    /// Evaluates each form. Returns whether all of them worked, and the command that ended this.
    fn eval(
        &mut self,
        session: &mut Session,
        code: &Code,
        goes_on: bool,
        has_commands: bool,
    ) -> Result<(bool, Option<Command>)> {
        let (file, text, mut offset) = add_source(session, code)?;
        let before = text.len() - code.text.len();
        let mut ok = true;
        loop {
            let form = match read_one(file, &text, offset) {
                Ok(Some((form, end))) => {
                    offset = end;
                    form
                }
                Ok(None) => return Ok((ok, None)),
                Err(error) => {
                    self.diagnostics(&session.compiler.sources, &[error.diagnostic]);
                    return Ok((false, None));
                }
            };
            if let Kind::Keyword(keyword) = &form.kind
                && has_commands
                && keyword.namespace.as_deref() == Some("repl")
            {
                let (name, end) = (keyword.name.to_string(), offset - before);
                return Ok((ok, Some(Command { name, end })));
            }
            let result = session.eval(&form);
            let mut failed = self.show_problems(session);
            // `ns` changes it.
            self.namespace = session.compiler.namespace().to_owned();
            match result {
                Ok(evaluated) => {
                    let broken = broken(&session.compiler.sources, &evaluated.broken);
                    self.send(What::Evaluated { outcome: outcome(session, evaluated), broken });
                }
                Err(error) => {
                    self.error(session, &error);
                    failed = true;
                }
            }
            self.show_denied(session);
            ok &= !failed;
            if failed && !goes_on {
                return Ok((false, None));
            }
        }
    }

    fn show_denied(&mut self, session: &Session) {
        for access in session.grants().denied.take() {
            self.send(What::Denied(access));
            self.denied.insert(access);
        }
    }

    /// Shows warnings, and failures that no form reports. Returns whether there are any of these.
    fn show_problems(&self, session: &mut Session) -> bool {
        let (failures, warnings) = (failures(session), session.take_warnings());
        self.diagnostics(&session.compiler.sources, &failures);
        self.diagnostics(&session.compiler.sources, &warnings);
        !failures.is_empty()
    }
}

/// Sends what a program writes to the client that started it.
struct Output {
    request: String,
    ear: Ear,
    stream: Stream,
    /// The start of a character whose end hasn't been written.
    rest: Vec<u8>,
    interrupter: Interrupter,
}

impl Write for Output {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.rest.extend(bytes);
        let whole = match std::str::from_utf8(&self.rest) {
            Err(error) if error.error_len().is_none() => error.valid_up_to(),
            _ => self.rest.len(),
        };
        let text: Vec<u8> = self.rest.drain(..whole).collect();
        if !text.is_empty() {
            let text = String::from_utf8_lossy(&text).into_owned();
            let what = What::Output(self.stream, text);
            let event = Event { request: Some(self.request.clone()), what };
            if !self.ear.lock().unwrap().hear(event) {
                // Nobody could stop a program that writes forever.
                self.interrupter.interrupt();
            }
        }
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// The problems that no form reports.
fn failures(session: &mut Session) -> Vec<Diagnostic> {
    let mut failures = session.take_failures();
    failures.extend(session.take_task_failures());
    failures
}

fn explain(sources: &Sources, error: &Error) -> Vec<abel_syntax::Located> {
    match error {
        Error::Compile(all) => locate(sources, all),
        Error::Trap(diagnostic) => vec![diagnostic.locate(sources)],
        Error::Exit(status) => {
            let message = format!("the program ended with status {status}");
            vec![Diagnostic::new(message).locate(sources)]
        }
    }
}

fn broken(sources: &Sources, all: &abel_session::Broken) -> Vec<Broken> {
    let describe = |(name, reasons): &(String, Vec<Diagnostic>)| Broken {
        name: name.clone(),
        reasons: locate(sources, reasons),
    };
    all.iter().map(describe).collect()
}

fn outcome(session: &Session, evaluated: Evaluated) -> Outcome {
    use abel_session::Outcome as Found;
    let shown = evaluated.to_string();
    match evaluated.outcome {
        Found::Value(value) => Outcome::Value { text: shown, ty: value.shown_type().to_string() },
        Found::Defined(name, ty) => {
            let compiler = &session.compiler;
            let suspends = parse_name(&name)
                .and_then(|name| compiler.state().describe(compiler.namespace(), &name))
                .and_then(|found| found.suspends);
            Outcome::Defined { name, ty, suspends }
        }
        Found::Type(_) => Outcome::Type(shown),
        Found::Namespace(name) => Outcome::Namespace(name),
    }
}

/// Adds code to the sources, with empty lines and columns before it so that places are right.
/// Returns where reading starts in that text.
fn add_source(session: &mut Session, code: &Code) -> Result<(FileId, String, usize)> {
    let (line, column) = (code.line.max(1) - 1, code.column.max(1) - 1);
    if line.saturating_add(column) > LAST {
        return Err("there is no such place in a file".into());
    }
    let text = format!("{}{}{}", "\n".repeat(line), " ".repeat(column), code.text);
    Ok((session.compiler.sources.add(&code.file, &*text), text, line + column + code.start))
}

/// Whether the first form of some code is `(ns ...)`.
fn starts_with_ns(text: &str) -> bool {
    let form = read_one(Sources::default().add("", text), text, 0);
    let Ok(Some((form, _))) = form else { return false };
    form.list().and_then(|items| items.first()?.name()) == Some("ns")
}

fn parse_name(text: &str) -> Option<Symbol> {
    let (namespace, name) = match text.split_once('/') {
        Some((namespace, name)) if text != "/" => (Some(namespace.into()), name),
        _ => (None, text),
    };
    let symbol = Symbol { namespace, name: name.into() };
    symbol.is_valid().then_some(symbol)
}
