//! Lets editors use a session. `docs/editors.md` describes the messages.

use crate::events::{Bell, Event, Events};
use crate::{Result, plain};
use abel_compiler::{Description, Suspends};
use abel_session::heap::{Memory, Usage};
use abel_session::standard::{Input, Streams};
use abel_session::{Broken, Error, Interrupter, Outcome, Session};
use abel_syntax::{Diagnostic, Sources, Span, Symbol, read_one};
use serde_json::{Map, Value, json};
use std::collections::{BTreeMap, HashMap};
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::Duration;

/// The version of the messages. It changes if clients must.
const PROTOCOL: u32 = 1;
/// The file that tells editors where a session is, in the directory of its project.
pub const FILE: &str = ".abel-repl";
/// Longer requests are rejected.
const MAX_REQUEST: u64 = 64 << 20;
/// An editor that doesn't read for this long is dropped, because the session waits for it.
const PATIENCE: Duration = Duration::from_secs(10);

type Object = Map<String, Value>;

/// The connection of an editor, for writing.
#[derive(Clone)]
struct Client {
    stream: Arc<Mutex<TcpStream>>,
    /// The namespace that its code is in, unless a request says something else.
    namespace: String,
}

impl Client {
    /// Sends a message. If that fails, the reading side finds out.
    fn send(&self, message: &Value) {
        let mut stream = self.stream.lock().unwrap();
        if stream.write_all(format!("{message}\n").as_bytes()).is_err() {
            let _ = stream.shutdown(std::net::Shutdown::Both);
        }
    }
}

/// Sends what a program writes to the editor that started it.
struct Output {
    client: Client,
    id: Value,
    /// `out` or `err`.
    name: &'static str,
    /// The start of a character whose end hasn't been written.
    rest: Vec<u8>,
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
            let text = String::from_utf8_lossy(&text);
            self.client.send(&json!({"id": self.id, self.name: text}));
        }
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

pub struct Server {
    clients: HashMap<u64, Client>,
    /// The client whose request is running.
    running: Arc<Mutex<Option<u64>>>,
    pub address: SocketAddr,
    pub file: PathBuf,
    contents: String,
}

impl Server {
    /// Starts to listen, and writes a file that says where.
    pub fn new(
        address: &str,
        directory: &Path,
        events: &Events,
        interrupter: Interrupter,
    ) -> Result<Self> {
        let error = |e| plain(format!("can't listen on {address}: {e}"));
        let listener = TcpListener::bind(address).map_err(error)?;
        let address = listener.local_addr().map_err(plain)?;
        let mut secret = [0; 16];
        getrandom::fill(&mut secret).map_err(plain)?;
        let token: String = secret.iter().map(|byte| format!("{byte:02x}")).collect();
        let contents = format!("{}\n", json!({"address": address.to_string(), "token": token}));
        let file = directory.join(FILE);
        write_private(&file, &contents)
            .map_err(|e| plain(format!("can't write {}: {e}", file.display())))?;
        let running = Arc::new(Mutex::new(None));
        let (bell, now) = (events.bell(), running.clone());
        std::thread::spawn(move || {
            for (number, stream) in listener.incoming().enumerate() {
                let Ok(stream) = stream else { continue };
                let connection = Connection {
                    number: number as u64,
                    token: token.clone(),
                    bell: bell.clone(),
                    running: now.clone(),
                    interrupter: interrupter.clone(),
                };
                std::thread::spawn(move || connection.read(stream));
            }
        });
        Ok(Self { clients: HashMap::new(), running, address, file, contents })
    }

    /// What removes the file, unless another session has replaced it.
    pub fn remover(&self) -> impl Fn() + Clone + Send + use<> {
        let (file, contents) = (self.file.clone(), self.contents.clone());
        move || {
            if std::fs::read_to_string(&file).is_ok_and(|text| text == contents) {
                let _ = std::fs::remove_file(&file);
            }
        }
    }

    pub fn connected(&mut self, number: u64, stream: TcpStream, namespace: &str) {
        let stream = Arc::new(Mutex::new(stream));
        self.clients.insert(number, Client { stream, namespace: namespace.to_owned() });
    }

    pub fn gone(&mut self, number: u64) {
        self.clients.remove(&number);
    }

    /// Tells everyone about something that no request led to.
    pub fn tell(&self, sources: &Sources, diagnostic: &Diagnostic) {
        let message = json!({"diagnostic": describe(sources, diagnostic)});
        self.clients.values().for_each(|client| client.send(&message));
    }

    /// Does what a client asks for. The prompt's namespace stays the same.
    pub fn handle(&mut self, session: &mut Session, number: u64, request: &Object) {
        let Some(client) = self.clients.get(&number).cloned() else { return };
        let before = session.compiler.namespace().to_owned();
        *self.running.lock().unwrap() = Some(number);
        let mut reply = Reply { id: request.get("id").cloned().unwrap_or_default(), client };
        let result = reply.answer(session, request);
        *self.running.lock().unwrap() = None;
        session.compiler.enter(&before);
        let mut last = json!({"id": reply.id, "done": true});
        match result {
            Ok(fields) => last.as_object_mut().unwrap().extend(fields),
            Err(problem) => last["problem"] = problem.into(),
        }
        reply.client.send(&last);
        if let Some(client) = self.clients.get_mut(&number) {
            client.namespace = reply.client.namespace;
        }
    }
}

/// Writes a file that only this user can read.
fn write_private(path: &Path, text: &str) -> std::io::Result<()> {
    // Not through a link that somebody else made.
    match std::fs::remove_file(path) {
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(e),
        _ => {}
    }
    let mut options = std::fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
    options.open(path)?.write_all(text.as_bytes())
}

/// The reading side of a connection, which has its own thread.
struct Connection {
    number: u64,
    token: String,
    bell: Bell,
    running: Arc<Mutex<Option<u64>>>,
    interrupter: Interrupter,
}

impl Connection {
    fn read(self, stream: TcpStream) {
        let _ = stream.set_nodelay(true);
        let _ = stream.set_write_timeout(Some(PATIENCE));
        let Ok(mut writer) = stream.try_clone() else { return };
        let mut lines = BufReader::new(stream);
        let mut next = || -> Option<std::result::Result<Object, String>> {
            let mut line = Vec::new();
            let count = lines.by_ref().take(MAX_REQUEST).read_until(b'\n', &mut line).ok()?;
            if count == 0 {
                return None;
            }
            Some(serde_json::from_slice(&line).map_err(|e| format!("this isn't a request: {e}")))
        };
        // A web page can make a browser connect, but its first line is never this.
        let hello = match next() {
            Some(Ok(hello)) => hello,
            _ => return,
        };
        let id = hello.get("id").cloned().unwrap_or_default();
        let is_known = hello.get("token").and_then(Value::as_str) == Some(&self.token);
        if hello.get("op").and_then(Value::as_str) != Some("hello") || !is_known {
            let problem = format!("the first request must be `hello` with the token in {FILE}");
            let _ = writeln!(writer, "{}", json!({"id": id, "done": true, "problem": problem}));
            return;
        }
        let version = env!("CARGO_PKG_VERSION");
        let welcome = json!({"id": id, "done": true, "abel": version, "protocol": PROTOCOL});
        if writeln!(writer, "{welcome}").is_err() {
            return;
        }
        self.bell.ring(Event::Connected(self.number, writer));
        while let Some(request) = next() {
            match request {
                Ok(request) if request.get("op") == Some(&json!("interrupt")) => {
                    let running = self.running.lock().unwrap();
                    if *running == Some(self.number) {
                        self.interrupter.interrupt();
                    }
                }
                Ok(request) => self.bell.ring(Event::Request(self.number, request)),
                Err(_) => break,
            }
        }
        self.bell.ring(Event::Gone(self.number));
    }
}

/// The answer to one request.
struct Reply {
    id: Value,
    client: Client,
}

impl Reply {
    fn send(&self, mut message: Value) {
        message["id"] = self.id.clone();
        self.client.send(&message);
    }

    fn diagnostic(&self, sources: &Sources, diagnostic: &Diagnostic) {
        self.send(json!({"diagnostic": describe(sources, diagnostic)}));
    }

    fn error(&self, session: &Session, error: &Error) {
        let sources = &session.compiler.sources;
        match error {
            Error::Compile(all) => all.iter().for_each(|one| self.diagnostic(sources, one)),
            Error::Trap(diagnostic) => self.diagnostic(sources, diagnostic),
            Error::Exit(status) => {
                let message = format!("the program ended with status {status}");
                self.diagnostic(sources, &Diagnostic::new(message));
            }
        }
    }

    /// Does what a request asks for. Returns what the last message has, or why it can't be done.
    fn answer(&mut self, session: &mut Session, request: &Object) -> Result<Object> {
        let text = |name: &str| request.get(name).and_then(Value::as_str);
        let needed = |name: &str| text(name).ok_or_else(|| format!("`{name}` is missing"));
        let namespace = text("namespace").unwrap_or(&self.client.namespace).to_owned();
        let op = needed("op")?;
        // `ns` is what makes a namespace, and a file starts with it.
        let makes_it = op == "load" || (op == "eval" && starts_with_ns(text("text")));
        if !session.compiler.enter(&namespace) && !makes_it {
            return Err(format!("the namespace `{namespace}` isn't loaded; load its file first"));
        }
        let fields = match op {
            "eval" => {
                let ok = self.capture(session, |reply, session| reply.eval(session, request));
                json!({"ok": ok?, "namespace": self.client.namespace})
            }
            "load" => {
                let (file, code) = (needed("file")?, needed("text")?);
                let ok = self.capture(session, |reply, session| {
                    let result = session.reload_file(file, code);
                    reply.show_problems(session);
                    match &result {
                        Ok(broken) => reply.broken(session, broken),
                        Err(error) => reply.error(session, error),
                    }
                    result.is_ok()
                });
                if ok {
                    self.client.namespace = session.compiler.namespace().to_owned();
                }
                json!({"ok": ok, "namespace": self.client.namespace})
            }
            "type" => {
                let (file, code) = add_source(session, request)?;
                let form = match read_one(file, &code, 0) {
                    Ok(Some((form, _))) => form,
                    Ok(None) => return Err("there is no code in `text`".into()),
                    Err(error) => {
                        self.diagnostic(&session.compiler.sources, &error.diagnostic);
                        return Ok(Object::new());
                    }
                };
                match session.compiler.type_of(&form) {
                    Ok(ty) => json!({"type": ty}),
                    Err(all) => {
                        self.error(session, &Error::Compile(all));
                        json!({})
                    }
                }
            }
            "describe" => {
                let state = session.compiler.state();
                let found = parse_name(needed("name")?);
                match found.and_then(|name| state.describe(&namespace, &name)) {
                    Some(found) => json!({"found": show(&session.compiler.sources, &found)}),
                    None => json!({}),
                }
            }
            "complete" => {
                let all = session.compiler.state().complete(&namespace, needed("prefix")?);
                let sources = &session.compiler.sources;
                let show = |(text, found): &(String, Description)| {
                    let mut item = show(sources, found);
                    item["text"] = text.as_str().into();
                    item
                };
                json!({"all": all.iter().map(show).collect::<Vec<_>>()})
            }
            "source" => {
                let name = needed("file")?;
                match session.compiler.state().library_source(&session.compiler.sources, name) {
                    Some(text) => json!({"text": &*text}),
                    None => return Err(format!("`{name}` isn't a file of Abel's library")),
                }
            }
            "memory" => describe_memory(&session.memory()?),
            "cancel" => {
                session.cancel_tasks();
                json!({})
            }
            _ => return Err(format!("there is no operation `{op}`")),
        };
        let Value::Object(fields) = fields else { unreachable!() };
        Ok(fields)
    }

    /// Lets a program use the editor in place of the standard streams.
    fn capture<T>(
        &mut self,
        session: &mut Session,
        action: impl FnOnce(&mut Self, &mut Session) -> T,
    ) -> T {
        let output = |name| {
            let (client, id) = (self.client.clone(), self.id.clone());
            Box::new(Output { client, id, name, rest: Vec::new() })
        };
        let streams = Streams {
            output: output("out"),
            error: output("err"),
            input: Input::Other(Box::new(std::io::empty())),
        };
        let before = std::mem::replace(session.streams(), streams);
        let result = action(self, session);
        *session.streams() = before;
        result
    }

    /// Evaluates each form, until one fails. Returns whether all of them worked.
    fn eval(&mut self, session: &mut Session, request: &Object) -> Result<bool> {
        let (file, text) = add_source(session, request)?;
        let mut offset = 0;
        loop {
            let form = match read_one(file, &text, offset) {
                Ok(Some((form, end))) => {
                    offset = end;
                    form
                }
                Ok(None) => return Ok(true),
                Err(error) => {
                    self.diagnostic(&session.compiler.sources, &error.diagnostic);
                    return Ok(false);
                }
            };
            let result = session.eval(&form);
            let had_problems = self.show_problems(session);
            // `ns` changes it.
            self.client.namespace = session.compiler.namespace().to_owned();
            let evaluated = match result {
                Ok(evaluated) => evaluated,
                Err(error) => {
                    self.error(session, &error);
                    return Ok(false);
                }
            };
            self.send(match &evaluated.outcome {
                Outcome::Value(value) => {
                    json!({"value": value.to_string(), "type": value.shown_type().to_string()})
                }
                Outcome::Defined(name, ty) => {
                    let found = parse_name(name).and_then(|name| {
                        let state = session.compiler.state();
                        state.describe(session.compiler.namespace(), &name)
                    });
                    let suspends = found.and_then(|found| found.suspends).map(show_suspends);
                    let mut message = json!({"defined": name, "type": ty});
                    if let Some(suspends) = suspends {
                        message["suspends"] = suspends.into();
                    }
                    message
                }
                Outcome::Type(_) => json!({"value": evaluated.to_string()}),
                Outcome::Namespace(name) => json!({"namespace": name}),
            });
            self.broken(session, &evaluated.broken);
            if had_problems {
                return Ok(false);
            }
        }
    }

    fn broken(&self, session: &Session, broken: &Broken) {
        for (name, reasons) in broken {
            self.send(json!({"broken": name}));
            reasons.iter().for_each(|one| self.diagnostic(&session.compiler.sources, one));
        }
    }

    /// Shows warnings, and failures that no form reports. Returns whether there are any of these.
    fn show_problems(&self, session: &mut Session) -> bool {
        let mut failures = session.take_failures();
        failures.extend(session.take_task_failures());
        let warnings = session.take_warnings();
        for one in failures.iter().chain(&warnings) {
            self.diagnostic(&session.compiler.sources, one);
        }
        !failures.is_empty()
    }
}

/// Adds the code of a request to the sources, with the place in its file, if that is given.
fn add_source(session: &mut Session, request: &Object) -> Result<(abel_syntax::FileId, String)> {
    let text = request.get("text").and_then(Value::as_str).ok_or("`text` is missing")?;
    let number = |name: &str| request.get(name).and_then(Value::as_u64).unwrap_or(1).max(1) - 1;
    let (line, column) = (number("line") as usize, number("column") as usize);
    if line.saturating_add(column) > MAX_REQUEST as usize {
        return Err("there is no such place in a file".into());
    }
    let text = format!("{}{}{text}", "\n".repeat(line), " ".repeat(column));
    let name = request.get("file").and_then(Value::as_str).unwrap_or("editor");
    Ok((session.compiler.sources.add(name, &*text), text))
}

/// Whether the first form of some code is `(ns ...)`.
fn starts_with_ns(text: Option<&str>) -> bool {
    let mut sources = Sources::default();
    let Some(text) = text else { return false };
    let form = read_one(sources.add("", text), text, 0);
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

fn place(sources: &Sources, span: Span) -> Value {
    let [(line, column), (end_line, end_column)] =
        [span.start, span.end].map(|offset| sources.position(span.file, offset));
    json!({
        "file": sources.name(span.file),
        "line": line,
        "column": column,
        "end-line": end_line,
        "end-column": end_column,
    })
}

fn describe(sources: &Sources, diagnostic: &Diagnostic) -> Value {
    let labels = diagnostic.labels.iter().map(|label| {
        let mut place = place(sources, label.span);
        place["text"] = label.text.as_str().into();
        place
    });
    json!({
        "severity": if diagnostic.is_warning { "warning" } else { "error" },
        "message": diagnostic.message,
        "places": labels.collect::<Vec<_>>(),
        "notes": diagnostic.notes,
        "rendered": diagnostic.render(sources, false),
    })
}

fn show_suspends(suspends: Suspends) -> &'static str {
    match suspends {
        Suspends::Never => "never",
        Suspends::May => "may",
        Suspends::Depends => "depends",
    }
}

fn show(sources: &Sources, found: &Description) -> Value {
    let mut all = json!({
        "name": found.name,
        "namespace": found.namespace,
        "kind": found.kind,
        "type": found.ty,
        "suspends": found.suspends.map(show_suspends),
        "docs": found.docs.as_deref(),
        "place": found.span.map(|span| place(sources, span)),
    });
    if found.is_broken {
        all["broken"] = true.into();
    }
    // What doesn't apply is left out.
    all.as_object_mut().unwrap().retain(|_, value| !value.is_null());
    all
}

fn describe_memory(memory: &Memory) -> Value {
    let list = |all: &BTreeMap<String, Usage>| -> Vec<Value> {
        let row = |(ty, usage): (&String, &Usage)| json!({"type": ty, "count": usage.count, "bytes": usage.bytes});
        all.iter().map(row).collect()
    };
    let circles = memory.circles.iter().map(
        |circles| json!({"types": circles.types, "count": circles.count, "in-use": circles.in_use}),
    );
    json!({
        "values": list(&memory.values),
        "handles": list(&memory.handles),
        "circles": circles.collect::<Vec<_>>(),
        "lost": {"count": memory.lost.count, "bytes": memory.lost.bytes},
    })
}
