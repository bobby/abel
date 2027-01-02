//! Lets agents use a session over MCP, the Model Context Protocol. This translates its tools to the
//! messages of `docs/editors.md`, for a session that runs already or one of its own.
//!
//! MCP 2026-07-28 has no sessions: one process can serve several conversations, and what lasts between
//! calls must be named in each. That is what branches are for. Nothing else here remembers what a
//! conversation did, except for the namespace of each branch.

use crate::listen::{FILE, attend};
use crate::repl::{open_session, project_directory};
use crate::{Access, Result, plain};
use abel_repl::{Engine, LIMIT, Role, queue};
use serde_json::{Map, Value, json};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpStream};
use std::process::ExitCode;
use std::sync::mpsc::{Receiver, RecvTimeoutError, Sender, channel};
use std::time::{Duration, Instant};

/// The version without `initialize`, and those with it. The newest is first.
const MODERN: &str = "2026-07-28";
const LEGACY: [&str; 4] = ["2025-11-25", "2025-06-18", "2025-03-26", "2024-11-05"];
const VERSION: &str = "io.modelcontextprotocol/protocolVersion";

/// How much of a result is kept from its start and its end.
const HEAD: usize = 20_000;
const TAIL: usize = 10_000;
/// How many seconds an evaluation can take, by default and at most.
const TIME: u64 = 60;
const MOST_TIME: u64 = 3600;
/// How often something is stopped that must end. It can be waiting for its turn.
const AGAIN: Duration = Duration::from_millis(100);
/// How long the session has to forget the branches at the end.
const PATIENCE: Duration = Duration::from_secs(2);

const INSTRUCTIONS: &str = "\
Abel is a statically typed Lisp with Clojure's syntax that compiles to WebAssembly components. These \
tools use a running session with the definitions of the project in the current directory.

Work happens in branches of the session. `eval` and `load` without a `branch` start a new one from the \
user's and say its number: pass that in each later call to go on there. Branches share no definitions or \
values, so what you do in yours can't disturb the user. Files, requests and output are outside of \
branches, and no undo takes them back. `close` a branch that you no longer need. Work in the user's \
own branch only if the user wants that.

Types are written only as annotations before what they describe: `(defn area ^f64 [^f64 w ^f64 h] (* w h))`. \
Most can be left out. Names and macros often differ from Clojure's, so look them up with `describe` and \
`complete` instead of guessing. Definitions in a session are gone when it ends: write what should stay to \
the project's files, and then `load` them.";

enum Inbox {
    /// A line from the agent's side, or nothing at its end.
    Client(Option<String>),
    /// What a connection to a session says, or nothing at its end.
    Session(u64, Option<Value>),
}

/// A connection to a session.
struct Link {
    /// There can be another one later.
    number: u64,
    writer: Box<dyn Write + Send>,
    /// Where the session is, for the agent.
    about: String,
}

/// A text of which the middle is left out if it gets long.
#[derive(Default)]
struct Clip {
    head: String,
    tail: String,
    left_out: usize,
    /// Whether the last of it is what a program wrote.
    is_output: bool,
}

impl Clip {
    fn push(&mut self, text: &str) {
        let space = match self.tail.is_empty() {
            true => text.floor_char_boundary(HEAD.saturating_sub(self.head.len())),
            false => 0,
        };
        self.head += &text[..space];
        self.tail += &text[space..];
        if self.tail.len() > 2 * TAIL {
            self.shorten();
        }
    }

    fn shorten(&mut self) {
        let start = self.tail.ceil_char_boundary(self.tail.len().saturating_sub(TAIL));
        self.tail.drain(..start);
        self.left_out += start;
    }

    /// Adds what a program wrote.
    fn output(&mut self, text: &str) {
        if self.is_output {
            self.push(text);
        } else {
            self.line(text);
        }
        self.is_output = true;
    }

    /// Adds a text that starts on a line of its own.
    fn line(&mut self, text: &str) {
        self.is_output = false;
        let end = if self.tail.is_empty() { &self.head } else { &self.tail };
        if !end.is_empty() && !end.ends_with('\n') {
            self.push("\n");
        }
        self.push(text);
    }

    fn finish(mut self) -> String {
        if self.tail.len() > TAIL {
            self.shorten();
        }
        match self.left_out {
            0 => self.head + &self.tail,
            count => format!("{}\n[{count} bytes left out]\n{}", self.head, self.tail),
        }
    }
}

/// What a request to the session led to.
struct Reply {
    text: Clip,
    last: Value,
}

/// The call that is being answered.
struct Call {
    id: Value,
    is_cancelled: bool,
}

struct Server {
    access: Access,
    sender: Sender<Inbox>,
    inbox: Receiver<Inbox>,
    /// What came while something else was answered.
    waiting: VecDeque<Value>,
    call: Option<Call>,
    is_closed: bool,
    link: Option<Link>,
    links: u64,
    requests: u64,
    /// The namespace in which each branch goes on.
    namespaces: BTreeMap<u64, String>,
    /// The branches that were made here.
    forks: BTreeSet<u64>,
    /// Failures of tasks that no call waited for.
    news: VecDeque<String>,
}

pub fn run(access: Access) -> Result<ExitCode> {
    let (sender, inbox) = channel();
    let lines = sender.clone();
    std::thread::spawn(move || {
        for line in std::io::stdin().lock().split(b'\n').map_while(std::result::Result::ok) {
            let line = String::from_utf8_lossy(&line).into_owned();
            let _ = lines.send(Inbox::Client(Some(line)));
        }
        let _ = lines.send(Inbox::Client(None));
    });
    let mut server = Server {
        access,
        sender,
        inbox,
        waiting: VecDeque::new(),
        call: None,
        is_closed: false,
        link: None,
        links: 0,
        requests: 0,
        namespaces: BTreeMap::new(),
        forks: BTreeSet::new(),
        news: VecDeque::new(),
    };
    while !server.is_closed {
        match server.waiting.pop_front() {
            Some(message) => server.answer(&message),
            None => {
                let next = server.inbox.recv().expect("this has a sender itself");
                server.take(next);
            }
        }
    }
    server.leave();
    Ok(ExitCode::SUCCESS)
}

fn say(message: &Value) {
    // If nobody reads this, the input ends soon too.
    let mut out = std::io::stdout().lock();
    let _ = writeln!(out, "{message}").and_then(|()| out.flush());
}

fn fail(id: &Value, code: i32, message: &str, data: Option<Value>) {
    let mut error = json!({"code": code, "message": message});
    if let Some(data) = data {
        error["data"] = data;
    }
    say(&json!({"jsonrpc": "2.0", "id": id, "error": error}));
}

fn server_info() -> Value {
    json!({"name": "abel", "title": "Abel", "version": env!("CARGO_PKG_VERSION")})
}

impl Server {
    /// Keeps a message for later, unless it is about what is being done now.
    fn take(&mut self, next: Inbox) -> Option<Value> {
        match next {
            Inbox::Client(None) => self.is_closed = true,
            Inbox::Client(Some(line)) if line.trim().is_empty() => {}
            Inbox::Client(Some(line)) => match serde_json::from_str::<Value>(&line) {
                Ok(message) if message["method"] == "notifications/cancelled" => {
                    let id = &message["params"]["requestId"];
                    self.waiting.retain(|one| one.get("id") != Some(id));
                    if let Some(call) = self.call.as_mut().filter(|call| call.id == *id) {
                        call.is_cancelled = true;
                    }
                }
                // This can't wait for an evaluation.
                Ok(message) if message["method"] == "ping" => self.answer(&message),
                Ok(message) => self.waiting.push_back(message),
                Err(error) => {
                    fail(&Value::Null, -32700, &format!("this isn't JSON: {error}"), None)
                }
            },
            Inbox::Session(number, message) => {
                if self.link.as_ref().is_none_or(|link| link.number != number) {
                    return None;
                }
                match message {
                    None => self.link = None,
                    Some(message) if message.get("id").is_some() => return Some(message),
                    Some(message) => {
                        let text = message["diagnostic"]["rendered"].as_str();
                        if let Some(text) = text.or(message["note"].as_str()) {
                            self.news.push_back(text.to_owned());
                            self.news.truncate(10);
                        }
                    }
                }
            }
        }
        None
    }

    fn answer(&mut self, message: &Value) {
        let method = message["method"].as_str();
        let (id, method) = match (message.get("id"), method) {
            (Some(id), Some(method)) if id.is_string() || id.is_number() => (id, method),
            // Notifications need nothing, and this asks for nothing that could be answered.
            (None, Some(_)) => return,
            (_, None) if message.get("result").or(message.get("error")).is_some() => return,
            _ => return fail(&Value::Null, -32600, "this isn't a request", None),
        };
        let params = &message["params"];
        let version = params["_meta"][VERSION].as_str();
        let supported = || [MODERN].into_iter().chain(LEGACY).collect::<Vec<_>>();
        if let Some(version) = version.filter(|version| !supported().contains(version)) {
            let data = json!({"supported": supported(), "requested": version});
            return fail(id, -32022, "Unsupported protocol version", Some(data));
        }
        let mut result = match method {
            "initialize" => {
                let asked = params["protocolVersion"].as_str();
                let version = LEGACY.into_iter().find(|version| asked == Some(version));
                json!({
                    "protocolVersion": version.unwrap_or(LEGACY[0]),
                    "capabilities": {"tools": {}},
                    "serverInfo": server_info(),
                    "instructions": INSTRUCTIONS,
                })
            }
            "server/discover" => json!({
                "supportedVersions": supported(),
                "capabilities": {"tools": {}},
                "instructions": INSTRUCTIONS,
            }),
            "ping" => json!({}),
            "tools/list" => json!({"tools": tools()}),
            "tools/call" => {
                let name = params["name"].as_str().unwrap_or_default();
                if !tools().iter().any(|tool| tool["name"] == name) {
                    return fail(id, -32602, &format!("there is no tool `{name}`"), None);
                }
                let none = Map::new();
                let arguments = params["arguments"].as_object().unwrap_or(&none);
                self.call = Some(Call { id: id.clone(), is_cancelled: false });
                let result = self.call_tool(name, arguments);
                if self.call.take().is_none_or(|call| call.is_cancelled) {
                    return;
                }
                let (text, is_error) = match result {
                    Ok((text, ok)) => (text, !ok),
                    Err(problem) => (problem, true),
                };
                json!({"content": [{"type": "text", "text": text}], "isError": is_error})
            }
            _ => return fail(id, -32601, &format!("there is no method `{method}`"), None),
        };
        if version == Some(MODERN) || method == "server/discover" {
            result["resultType"] = "complete".into();
            result["_meta"] = json!({"io.modelcontextprotocol/serverInfo": server_info()});
            if method != "tools/call" {
                // These only change with the version of Abel.
                (result["ttlMs"], result["cacheScope"]) = (3_600_000.into(), "public".into());
            }
        }
        say(&json!({"jsonrpc": "2.0", "id": id, "result": result}));
    }

    /// Returns the result, and whether it worked.
    fn call_tool(&mut self, name: &str, arguments: &Map<String, Value>) -> Result<(String, bool)> {
        check(name, arguments)?;
        let text = |name: &str| arguments.get(name).and_then(Value::as_str);
        let given = |name: &str| text(name).unwrap_or_default();
        let number = |name: &str| arguments.get(name).and_then(Value::as_u64);
        self.connect()?;
        let mut notes = Clip::default();
        for text in self.news.drain(..) {
            notes.line(&format!("A task failed since the last call:\n{text}"));
        }
        let makes_fork = number("branch").is_none() && matches!(name, "eval" | "load" | "fork");
        let mut branch = match number("branch") {
            Some(branch) => branch,
            None => self.home()?,
        };
        if makes_fork || name == "fork" {
            let from = branch;
            let forked = self.ask(json!({"op": "fork", "branch": from}), None)?.last;
            branch = self.moved(&forked)?;
            let namespace = self.namespaces.get(&from).cloned();
            self.namespaces.extend(namespace.map(|namespace| (branch, namespace)));
            notes.line(&format!("Started branch {branch} from {from}."));
            notes.push(&lost(&forked));
            if name == "fork" {
                return Ok((notes.finish(), true));
            }
        }
        let request = match name {
            "eval" => json!({"op": "eval", "text": given("code"), "file": "agent"}),
            "load" => {
                let path = std::path::absolute(given("path")).map_err(plain)?;
                let text = std::fs::read_to_string(&path)
                    .map_err(|e| format!("can't read {}: {e}", path.display()))?;
                json!({"op": "load", "file": path.to_string_lossy(), "text": text})
            }
            "type" => json!({"op": "type", "text": given("code"), "file": "agent"}),
            "describe" => json!({"op": "describe", "name": given("name")}),
            "complete" => json!({"op": "complete", "prefix": given("prefix")}),
            "build" => {
                let path = text("path").map(std::path::absolute).transpose().map_err(plain)?;
                json!({"op": "build", "path": path})
            }
            "undo" => json!({"op": "undo", "nearest": arguments.get("nearest")}),
            "branches" => return self.branches(notes),
            "close" => {
                // Nobody can close the branch that they are in.
                let home = self.home()?;
                self.ask(json!({"op": "branches", "branch": home}), None)?;
                let target = number("branch");
                let done = self.ask(json!({"op": "close", "branch": target}), None)?.last;
                problem(&done)?;
                self.forks.remove(&branch);
                self.namespaces.remove(&branch);
                return Ok((format!("Branch {branch} is closed."), true));
            }
            _ => unreachable!("it is one of the tools"),
        };
        let mut request = request;
        request["branch"] = branch.into();
        let namespace = text("namespace").map(str::to_owned);
        let namespace = namespace.or_else(|| self.namespaces.get(&branch).cloned());
        request["namespace"] = namespace.unwrap_or_else(|| "user".to_owned()).into();
        if let Some(expected) = number("expected_revision") {
            request["expected"] = expected.into();
        }
        let time = matches!(name, "eval" | "load")
            .then(|| Duration::from_secs(number("timeout").unwrap_or(TIME).clamp(1, MOST_TIME)));
        let Reply { text: mut shown, last } = self.ask(request, time)?;
        if !notes.head.is_empty() {
            notes.push("\n");
            notes.push(&std::mem::take(&mut shown).finish());
            shown = notes;
        }
        let mut ok = last.get("problem").is_none() && last["ok"] != false;
        match name {
            _ if last.get("problem").is_some() => {
                shown.line(last["problem"].as_str().unwrap_or_default());
            }
            "undo" => {
                branch = self.moved(&last)?;
                for form in last["undone"].as_array().into_iter().flatten() {
                    shown.line(&format!("Undone: {}", form.as_str().unwrap_or_default()));
                }
                shown.line(&format!(
                    "This is branch {branch} now. Branch {} still has what was undone. Files, requests, \
                     output and what components did stay as they are.",
                    last["back"]
                ));
                shown.push(&lost(&last));
            }
            "type" => match last["type"].as_str() {
                Some(ty) => shown.line(ty),
                None => ok = false,
            },
            "describe" => match last.get("found") {
                Some(found) => shown.line(&describe(found)),
                None => {
                    shown.line(&format!("Nothing has the name `{}`.", given("name")));
                    ok = false;
                }
            },
            "complete" => {
                for one in last["all"].as_array().into_iter().flatten() {
                    let ty = one["type"].as_str().map(|ty| format!(" : {ty}")).unwrap_or_default();
                    shown.line(&format!("{}{ty}", one["text"].as_str().unwrap_or_default()));
                }
                if shown.head.is_empty() {
                    shown.line("No name starts so.");
                }
            }
            "build" => shown.line(&built(&last)),
            _ => {}
        }
        if let Some(namespace) = last["namespace"].as_str() {
            self.namespaces.insert(branch, namespace.to_owned());
        }
        // If it couldn't be done at all, it has none of this.
        if matches!(name, "eval" | "load") && last["revision"].is_u64() {
            let mut place = format!("[branch {branch}");
            if let Some(namespace) = self.namespaces.get(&branch) {
                place += &format!(", namespace {namespace}");
            }
            if let Some(revision) = last["revision"].as_u64() {
                place += &format!(", revision {revision}");
            }
            shown.line(&format!("{place}]"));
        }
        Ok((shown.finish(), ok))
    }

    /// Where the client is after a fork or an undo, in a branch that it made.
    fn moved(&mut self, last: &Value) -> Result<u64> {
        problem(last)?;
        let branch = last["branch"].as_u64().ok_or("the session didn't say where it is")?;
        self.forks.insert(branch);
        if let Some(namespace) = last["namespace"].as_str() {
            self.namespaces.insert(branch, namespace.to_owned());
        }
        Ok(branch)
    }

    fn list(&mut self) -> Result<Vec<Value>> {
        let last = self.ask(json!({"op": "branches"}), None)?.last;
        problem(&last)?;
        Ok(last["branches"].as_array().cloned().unwrap_or_default())
    }

    /// The branch of the user.
    fn home(&mut self) -> Result<u64> {
        let all = self.list()?;
        let home = all.iter().find(|one| one["home"] == true);
        home.and_then(|one| one["branch"].as_u64())
            .ok_or_else(|| "the session is of an older version of Abel; start it again".to_owned())
    }

    fn branches(&mut self, mut shown: Clip) -> Result<(String, bool)> {
        for one in self.list()? {
            let branch = one["branch"].as_u64().unwrap_or_default();
            let mut line =
                format!("{branch}: {} forms, revision {}", one["forms"], one["revision"]);
            if let Some(last) = one["last"].as_str() {
                let first = last.lines().next().unwrap_or_default();
                line += &format!(", last {}", &first[..first.floor_char_boundary(80)]);
            }
            if one["home"] == true {
                line += " (the user's)";
            } else if self.forks.contains(&branch) {
                line += " (made by an agent)";
            }
            shown.line(&line);
        }
        if let Some(link) = &self.link {
            shown.line(&link.about);
        }
        Ok((shown.finish(), true))
    }

    /// Sends a request and waits for its answer. It is stopped if it takes longer than `time`, if it is
    /// cancelled, or if the agent leaves.
    fn ask(&mut self, mut request: Value, time: Option<Duration>) -> Result<Reply> {
        self.requests += 1;
        let id = self.requests;
        request["id"] = id.into();
        let start = Instant::now();
        self.tell(&request);
        let mut text = Clip::default();
        let mut left = None;
        loop {
            if self.link.is_none() {
                return Err("The session has ended. The next call uses another one, in which \
                            nothing of this one is left."
                    .to_owned());
            }
            let is_late = time.is_some_and(|time| start.elapsed() >= time);
            if self.is_closed && left.get_or_insert_with(Instant::now).elapsed() > PATIENCE {
                return Err("the agent has left".to_owned());
            }
            let must_end = is_late || self.is_closed;
            let must_end = must_end || self.call.as_ref().is_some_and(|call| call.is_cancelled);
            if must_end {
                self.tell(&json!({"op": "interrupt"}));
            }
            let rest = time.map(|time| time.saturating_sub(start.elapsed()));
            let next = match (must_end, rest) {
                (true, _) => self.inbox.recv_timeout(AGAIN),
                (false, Some(rest)) => self.inbox.recv_timeout(rest),
                (false, None) => self.inbox.recv().map_err(|_| RecvTimeoutError::Disconnected),
            };
            let Ok(next) = next else { continue };
            let Some(message) = self.take(next).filter(|message| message["id"] == id) else {
                continue;
            };
            show(&message, &mut text);
            if message["done"] == true {
                if is_late && message["ok"] == false {
                    text.line(&format!(
                        "It was stopped after {} s. What it did until then stays.",
                        time.unwrap_or_default().as_secs()
                    ));
                }
                return Ok(Reply { text, last: message });
            }
        }
    }

    fn tell(&mut self, request: &Value) {
        if let Some(link) = &mut self.link
            && writeln!(link.writer, "{request}").and_then(|()| link.writer.flush()).is_err()
        {
            self.link = None;
        }
    }

    /// Finds the session of this project, or starts one, unless there is a connection already.
    fn connect(&mut self) -> Result<()> {
        // It can have ended since the last call.
        while let Ok(next) = self.inbox.try_recv() {
            self.take(next);
        }
        if self.link.is_some() {
            return Ok(());
        }
        self.namespaces.clear();
        self.forks.clear();
        self.news.clear();
        self.links += 1;
        let file = project_directory()?.join(FILE);
        if let Ok(text) = std::fs::read_to_string(&file)
            && self.join(&text).map_err(|e| format!("{}: {e}", file.display()))?
        {
            return Ok(());
        }
        self.start()
    }

    /// Returns whether a session is there.
    fn join(&mut self, details: &str) -> Result<bool> {
        let details: Value = serde_json::from_str(details).map_err(plain)?;
        let address: SocketAddr =
            details["address"].as_str().unwrap_or_default().parse().map_err(plain)?;
        // Whoever wrote the file could otherwise send the agent's code anywhere.
        if !address.ip().is_loopback() && !address.ip().is_unspecified() {
            return Err(plain(format!("{address} isn't on this computer")));
        }
        let Ok(stream) = TcpStream::connect_timeout(&address, PATIENCE) else {
            // It was killed.
            return Ok(false);
        };
        let _ = stream.set_nodelay(true);
        let (reader, whole) = (stream.try_clone().map_err(plain)?, stream.try_clone());
        self.listen(reader, move || _ = whole.map(|all| all.shutdown(Shutdown::Both)));
        let about = format!("This is the session of the user at {address}.");
        self.link = Some(Link { number: self.links, writer: Box::new(stream), about });
        self.greet(&details["token"])?;
        Ok(true)
    }

    /// Starts a session in this process.
    fn start(&mut self) -> Result<()> {
        let (requests, writer) = std::io::pipe().map_err(plain)?;
        let (reader, answers) = std::io::pipe().map_err(plain)?;
        let (access, (ready, is_ready)) = (self.access.clone(), channel());
        // Long expressions nest deeply.
        let thread = std::thread::Builder::new().stack_size(256 << 20);
        let session = move || {
            let opened = open_session(false, false).and_then(|(mut session, project)| {
                access.grant(session.host()).map(|()| (session, project))
            });
            let (session, project) = match opened {
                Ok(opened) => opened,
                Err(problem) => {
                    let _ = ready.send(Err(problem));
                    return;
                }
            };
            let mut engine = Engine::new(session);
            engine.shadow(project, false);
            let door = engine.door();
            // Nobody else uses this, but it has a branch of its own like that of a user.
            let owner = door.join(Role::Owner, queue(LIMIT).0);
            std::thread::spawn(move || {
                attend(requests, answers, None, &door, || {});
                drop(owner);
            });
            let _ = ready.send(Ok(()));
            engine.run();
        };
        thread.spawn(session).map_err(plain)?;
        is_ready.recv().map_err(|_| "the session couldn't start")??;
        self.listen(reader, || {});
        let about = "This session is only for agents, and ends with this process. In a terminal, \
                     `abel repl --listen` starts one that agents can join."
            .to_owned();
        self.link = Some(Link { number: self.links, writer: Box::new(writer), about });
        self.greet(&Value::Null)
    }

    fn greet(&mut self, token: &Value) -> Result<()> {
        let welcome = self.ask(json!({"op": "hello", "token": token}), None)?.last;
        problem(&welcome)
    }

    /// Passes on what a session says.
    fn listen(&self, reader: impl Read + Send + 'static, close: impl FnOnce() + Send + 'static) {
        let (sender, number) = (self.sender.clone(), self.links);
        std::thread::spawn(move || {
            for line in BufReader::new(reader).lines().map_while(std::result::Result::ok) {
                let Ok(message) = serde_json::from_str(&line) else { break };
                let _ = sender.send(Inbox::Session(number, Some(message)));
            }
            close();
            let _ = sender.send(Inbox::Session(number, None));
        });
    }

    /// Forgets the branches that were made here, unless somebody else uses them.
    fn leave(&mut self) {
        if self.link.is_none() || self.forks.is_empty() {
            return;
        }
        let Ok(home) = self.home() else { return };
        if self.ask(json!({"op": "branches", "branch": home}), None).is_err() {
            return;
        }
        for branch in std::mem::take(&mut self.forks) {
            if self.ask(json!({"op": "close", "branch": branch}), None).is_err() {
                return;
            }
        }
    }
}

fn problem(last: &Value) -> Result<()> {
    last["problem"].as_str().map_or(Ok(()), |problem| Err(problem.to_owned()))
}

/// What a new branch doesn't have.
fn lost(moved: &Value) -> String {
    let (tasks, handles) = (&moved["lost"]["tasks"], &moved["lost"]["handles"]);
    match (tasks.as_u64(), handles.as_u64()) {
        (Some(0) | None, Some(0) | None) => String::new(),
        _ => format!(" It doesn't have the {tasks} tasks, and {handles} streams and resources."),
    }
}

/// Adds what a message says to a result.
fn show(message: &Value, to: &mut Clip) {
    let text = |name: &str| message[name].as_str();
    if let Some(out) = text("out").or(text("err")) {
        to.output(out);
    } else if let Some(value) = text("value") {
        to.line(value);
        if let Some(ty) = text("type") {
            to.push(&format!(" : {ty}"));
        }
    } else if let Some(name) = text("defined") {
        to.line(&format!("; {name} : {}", text("type").unwrap_or_default()));
    } else if let Some(rendered) = message["diagnostic"]["rendered"].as_str() {
        to.line(rendered.trim_end());
    } else if let Some(name) = text("broken") {
        to.line(&format!("This breaks `{name}`. Calling it fails until it is fixed."));
    } else if let Some(note) = text("note") {
        to.line(&format!("Note: {note}."));
    } else if let Some(hint) = text("hint") {
        to.line(&format!("{hint}. Only the user can do that, when the session starts."));
    }
}

fn describe(found: &Value) -> String {
    let text = |name: &str| found[name].as_str();
    let mut all = format!("{}/", text("namespace").unwrap_or_default());
    if all.len() == 1 {
        all.clear();
    }
    all += text("name").unwrap_or_default();
    if let Some(ty) = text("type") {
        all += &format!(" : {ty}");
    }
    if let Some(kind) = text("kind") {
        all += &format!("\nkind: {kind}");
    }
    if let Some(suspends) = text("suspends").filter(|suspends| *suspends != "never") {
        all += &format!("\nsuspends: {suspends}");
    }
    if let Some(file) = found["place"]["file"].as_str() {
        all += &format!("\nplace: {file}:{}", found["place"]["line"]);
    }
    if found["broken"] == true {
        all += "\nIt is broken by a later change.";
    }
    if let Some(docs) = text("docs") {
        all += &format!("\n\n{docs}");
    }
    all
}

fn built(last: &Value) -> String {
    let mut all = Clip::default();
    for one in last["problems"].as_array().into_iter().flatten() {
        all.line(one["rendered"].as_str().unwrap_or_default().trim_end());
    }
    match (last["size"].as_u64(), last["ok"] == true) {
        (Some(size), _) => all.line(&format!("The component has {size} bytes.")),
        (None, true) => all.line("Nothing is exported, so there is no component."),
        (None, false) => all.line("This makes no component yet."),
    }
    if let Some(file) = last["file"].as_str() {
        all.line(&format!("It was written to {file}."));
    }
    let lists = [
        ("only-here", "No file has"),
        ("changed", "Different in a file"),
        ("only-in-files", "Only files have"),
    ];
    for (name, text) in lists {
        let names: Vec<_> =
            last[name].as_array().into_iter().flatten().filter_map(Value::as_str).collect();
        if !names.is_empty() {
            all.line(&format!("{text}: {}", names.join(", ")));
        }
    }
    all.finish()
}

/// The arguments of tools: the name, its type and what it is for.
type Argument = (&'static str, &'static str, &'static str);

const BRANCH: Argument =
    ("branch", "integer", "The branch to work in. Without it, a new one is made.");
const LOOKS: Argument =
    ("branch", "integer", "The branch to look at. Without it, it is the user's.");
const NAMESPACE: Argument = (
    "namespace",
    "string",
    "The namespace, which must be loaded. Without it, the branch goes on in the one it was in, which is \
     `user` at first.",
);
const TIMEOUT: Argument = ("timeout", "integer", "Stop after so many seconds, by default 60.");
const EXPECTED: Argument = (
    "expected_revision",
    "integer",
    "Do nothing if definitions have changed since this revision, which earlier results name.",
);

struct Tool {
    name: &'static str,
    title: &'static str,
    description: &'static str,
    needed: &'static [Argument],
    others: &'static [Argument],
    is_read_only: bool,
}

const TOOLS: [Tool; 10] = [
    Tool {
        name: "eval",
        title: "Evaluate code",
        description: "Evaluates forms of Abel in turn, until one fails. Returns what the program prints, \
                      and for each form its value and type, or errors with their places. Tasks go on only \
                      while something is evaluated in their branch.",
        needed: &[("code", "string", "One or more forms")],
        others: &[BRANCH, NAMESPACE, TIMEOUT, EXPECTED],
        is_read_only: false,
    },
    Tool {
        name: "load",
        title: "Load a file",
        description: "Loads an Abel file as it is on disk, also again after an edit. Only what differs \
                      is evaluated. If there is an error, nothing changes.",
        needed: &[("path", "string", "The path of the file")],
        others: &[BRANCH, TIMEOUT, EXPECTED],
        is_read_only: false,
    },
    Tool {
        name: "type",
        title: "Find a type",
        description: "Returns the type of an expression, without evaluating it.",
        needed: &[("code", "string", "One expression")],
        others: &[LOOKS, NAMESPACE],
        is_read_only: true,
    },
    Tool {
        name: "describe",
        title: "Describe a name",
        description: "Returns the type, documentation and place of a function, macro, type or namespace.",
        needed: &[(
            "name",
            "string",
            "The name as code would write it, such as `map` or `text/trim`",
        )],
        others: &[LOOKS, NAMESPACE],
        is_read_only: true,
    },
    Tool {
        name: "complete",
        title: "Find names",
        description: "Lists the names that start with a text, with their types.",
        needed: &[("prefix", "string", "How they start, such as `assoc` or `text/`")],
        others: &[LOOKS, NAMESPACE],
        is_read_only: true,
    },
    Tool {
        name: "build",
        title: "Build a component",
        description: "Compiles the definitions of a branch as if they were in files. Returns all problems \
                      or the size of the component, and which definitions differ from the project's files.",
        needed: &[],
        others: &[LOOKS, ("path", "string", "Also write the component to this file")],
        is_read_only: false,
    },
    Tool {
        name: "fork",
        title: "Start a branch",
        description: "Starts a branch that has the definitions and values of another one, for trying \
                      something. Returns its number.",
        needed: &[],
        others: &[(
            "branch",
            "integer",
            "Where to start from. Without it, it is the user's branch.",
        )],
        is_read_only: false,
    },
    Tool {
        name: "undo",
        title: "Undo the last form",
        description: "Goes back to before the last form or load of a branch, with all values in memory. \
                      The result is a new branch, and the old one still has what was undone. In the \
                      user's branch, this moves the user too.",
        needed: &[("branch", "integer", "The branch")],
        others: &[("nearest", "boolean", "Undo more than one form if only that is possible")],
        is_read_only: false,
    },
    Tool {
        name: "branches",
        title: "List branches",
        description: "Lists the branches of the session, and says which is the user's. There, \
                      `:repl/switch 3` goes to branch 3.",
        needed: &[],
        others: &[],
        is_read_only: true,
    },
    Tool {
        name: "close",
        title: "Forget a branch",
        description: "Forgets a branch with all that is in it. This fails if somebody else uses it.",
        needed: &[("branch", "integer", "The branch")],
        others: &[],
        is_read_only: false,
    },
];

/// The list of tools for agents, always in the same order.
fn tools() -> Vec<Value> {
    let show = |tool: &Tool| {
        let all = tool.needed.iter().chain(tool.others);
        let properties: Map<_, _> = all
            .map(|(name, ty, text)| ((*name).to_owned(), json!({"type": ty, "description": text})))
            .collect();
        let needed: Vec<_> = tool.needed.iter().map(|(name, ..)| *name).collect();
        let mut schema =
            json!({"type": "object", "properties": properties, "additionalProperties": false});
        if !needed.is_empty() {
            schema["required"] = needed.into();
        }
        json!({
            "name": tool.name,
            "title": tool.title,
            "description": tool.description,
            "inputSchema": schema,
            "annotations": {"readOnlyHint": tool.is_read_only},
        })
    };
    TOOLS.iter().map(show).collect()
}

/// Says what is wrong with arguments, so that an agent can correct them.
fn check(name: &str, arguments: &Map<String, Value>) -> Result<()> {
    let tool = TOOLS.iter().find(|tool| tool.name == name).expect("it was looked up before");
    if let Some((name, ..)) = tool.needed.iter().find(|(name, ..)| !arguments.contains_key(*name)) {
        return Err(format!("`{name}` is missing"));
    }
    for (name, value) in arguments {
        let mut all = tool.needed.iter().chain(tool.others);
        let Some((_, ty, _)) = all.find(|(known, ..)| known == name) else {
            return Err(format!("`{}` has no argument `{name}`", tool.name));
        };
        let fits = match *ty {
            "string" => value.is_string(),
            "integer" => value.is_u64(),
            _ => value.is_boolean(),
        };
        let ty = match *ty {
            "string" => "a string",
            "integer" => "a whole number that isn't negative",
            _ => "`true` or `false`",
        };
        if !fits {
            return Err(format!("`{name}` must be {ty}"));
        }
    }
    Ok(())
}
