//! Lets editors use a session. `docs/editors.md` describes the messages, which this translates to
//! requests of the engine, and from its events.

use crate::{Result, hint, plain};
use abel_compiler::Suspends;
use abel_repl::{
    Action, Answer, BranchInfo, Built, Client, Code, Door, Event, Events, Found, LIMIT, Outcome,
    Request, Role, Stream, What, queue,
};
use abel_session::heap::{Memory, Usage};
use abel_session::wasi::Access;
use abel_syntax::{Located, Place};
use serde_json::{Map, Value, json};
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener};
use std::path::{Path, PathBuf};

/// The version of the messages. It changes if clients must.
const PROTOCOL: u32 = 1;
/// The file that tells editors where a session is, in the directory of its project.
pub const FILE: &str = ".abel-repl";
/// Longer requests are rejected.
const MAX_REQUEST: u64 = 64 << 20;

type Object = Map<String, Value>;

pub struct Server {
    listener: TcpListener,
    token: String,
    pub address: SocketAddr,
    pub file: PathBuf,
    contents: String,
}

impl Server {
    /// Starts to listen, and writes a file that says where.
    pub fn new(address: &str, directory: &Path) -> Result<Self> {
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
        Ok(Self { listener, token, address, file, contents })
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

    /// Lets editors in.
    pub fn start(self, door: Door) {
        std::thread::spawn(move || {
            for stream in self.listener.incoming().flatten() {
                let (token, door) = (self.token.clone(), door.clone());
                std::thread::spawn(move || {
                    let _ = stream.set_nodelay(true);
                    let (Ok(writer), Ok(whole)) = (stream.try_clone(), stream.try_clone()) else {
                        return;
                    };
                    // The reading side finds out.
                    let close = move || _ = whole.shutdown(Shutdown::Both);
                    attend(stream, writer, Some(&token), &door, close);
                });
            }
        });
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

/// Passes on what a client asks for, until it leaves. This is the reading side of a connection, which
/// has a thread of its own. If there is a token, the client must know it. `close` ends the reading if
/// nothing can be written any more.
pub fn attend(
    reader: impl Read,
    mut writer: impl Write + Send + 'static,
    token: Option<&str>,
    door: &Door,
    close: impl FnOnce() + Send + 'static,
) {
    let mut lines = BufReader::new(reader);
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
    let is_known = hello.get("token").and_then(Value::as_str) == token;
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
    let (ear, events) = queue(LIMIT);
    let client: Client = door.join(Role::Guest, ear);
    let own = client.id();
    std::thread::spawn(move || {
        write(writer, events, own);
        close();
    });
    while let Some(Ok(request)) = next() {
        if request.get("op") == Some(&json!("interrupt")) {
            client.interrupt();
            continue;
        }
        let text = |name: &str| request.get(name).and_then(Value::as_str).map(str::to_owned);
        let number = |name: &str| request.get(name).and_then(Value::as_u64);
        let id = request.get("id").cloned().unwrap_or_default().to_string();
        // For these it is what they are about, and not where the client goes before.
        let names_target = matches!(text("op").as_deref(), Some("switch" | "close"));
        if request.get("op") == Some(&json!("subscribe")) {
            client.subscribe(id, number("after"));
            continue;
        }
        client.send(Request {
            id,
            namespace: text("namespace"),
            branch: number("branch")
                .filter(|_| !names_target)
                .map(|number| number.try_into().unwrap_or(u32::MAX)),
            // No session gets to a revision that is larger.
            expected: number("expected").map(|number| number.try_into().unwrap_or(u32::MAX)),
            action: action(&request).unwrap_or_else(Action::Reject),
        });
    }
}

/// Sends an editor what it should know, until it leaves or is too far behind.
fn write(mut stream: impl Write, events: Events, own: u64) {
    let mut is_subscribed = false;
    for event in events {
        is_subscribed |= matches!(event.what, What::Done(Ok(Answer::Subscribed { .. })));
        // Others don't expect it.
        let is_new = matches!(
            event.what,
            What::Output(..) | What::Unbuildable(_) | What::Switched { .. } | What::Undone { .. }
        );
        if !is_subscribed && event.client.is_none() && is_new {
            continue;
        }
        // The answer says the same to the one who asked.
        let is_move = matches!(event.what, What::Switched { .. } | What::Undone { .. });
        if is_move && event.client == Some(own) {
            continue;
        }
        let mut all = messages(&event);
        for message in &mut all {
            if let Some(client) = event.client.filter(|client| *client != own) {
                message["client"] = client.into();
            } else if let Some(id) = &event.request {
                message["id"] = serde_json::from_str(id).expect("it was written as JSON");
            }
        }
        // Who goes on after this position has all messages of the event.
        if is_subscribed
            && let Some(last) = all.last_mut()
            && let Some(position) = event.position
        {
            last["position"] = position.into();
        }
        let lines: String = all.iter().map(|message| format!("{message}\n")).collect();
        if stream.write_all(lines.as_bytes()).is_err() {
            break;
        }
    }
}

/// What a request asks for.
fn action(request: &Object) -> Result<Action> {
    let text = |name: &str| request.get(name).and_then(Value::as_str);
    let needed = |name: &str| match text(name) {
        Some(text) => Ok(text.to_owned()),
        None => Err(format!("`{name}` is missing")),
    };
    let code = || {
        let number = |name: &str| request.get(name).and_then(Value::as_u64).unwrap_or(1) as usize;
        let file = text("file").unwrap_or("editor");
        let (line, column) = (number("line"), number("column"));
        Ok::<_, String>(Code { line, column, ..Code::new(file, needed("text")?) })
    };
    let branch = || {
        let number = request.get("branch").and_then(Value::as_u64);
        number.and_then(|number| number.try_into().ok()).ok_or("`branch` must be a number")
    };
    Ok(match &*needed("op")? {
        "eval" => Action::Eval { code: code()?, goes_on: false, has_commands: false },
        "load" => Action::Load { file: needed("file")?, text: needed("text")? },
        "type" => Action::Type(code()?),
        "describe" => Action::Describe(needed("name")?),
        "complete" => Action::Complete(needed("prefix")?),
        "source" => Action::Source(needed("file")?),
        "memory" => Action::Memory,
        "cancel" => Action::Cancel,
        "build" => Action::Build { path: text("path").map(Into::into) },
        "branches" => Action::Branches,
        "fork" => Action::Fork { at: request.get("at").and_then(Value::as_u64) },
        "switch" => Action::Switch(branch()?),
        "close" => Action::Close(branch()?),
        "undo" => Action::Undo { nearest: request.get("nearest") == Some(&json!(true)) },
        op => return Err(format!("there is no operation `{op}`")),
    })
}

/// The messages for an event, without the id of its request.
fn messages(event: &Event) -> Vec<Value> {
    match &event.what {
        What::Evaluated { outcome, broken } => {
            let mut all: Vec<_> = show_outcome(outcome).into_iter().collect();
            for one in broken {
                all.push(json!({"broken": one.name}));
                all.extend(
                    one.reasons.iter().map(|one| json!({"diagnostic": show_diagnostic(one)})),
                );
            }
            all
        }
        What::Diagnostic(one) => vec![json!({"diagnostic": show_diagnostic(one)})],
        What::Unbuildable(one) => vec![json!({"unbuildable": show_diagnostic(one)})],
        What::Rejected(all) | What::Failed(all) => {
            all.iter().map(|one| json!({"diagnostic": show_diagnostic(one)})).collect()
        }
        What::Submitted(form) => vec![json!({
            "submitted": form.text,
            "namespace": form.namespace,
            "file": form.file,
            "line": form.line,
            "column": form.column,
            "load": form.is_file,
        })],
        What::Output(Stream::Output, text) => vec![json!({"out": text})],
        What::Output(Stream::Error, text) => vec![json!({"err": text})],
        What::Done(result) => {
            let mut last = match result {
                Ok(answer) => show_answer(answer),
                Err(problem) => json!({"problem": problem}),
            };
            last["done"] = true.into();
            vec![last]
        }
        What::Denied(access) if event.request.is_some() => {
            vec![json!({"denied": access_name(*access), "hint": hint(*access)})]
        }
        What::Restarted(all) => vec![json!({
            "restarted": all.module,
            "streams": all.streams,
            "futures": all.futures,
            "resources": all.resources,
            "tasks": all.tasks,
            "note": all.to_string(),
        })],
        // The prompt shows these.
        What::Denied(_)
        | What::NoHandler
        | What::HandlerBroken(_)
        | What::HandlerFailed(_)
        | What::LogFailed(_) => Vec::new(),
        What::Forked { branch, from, before } => {
            vec![json!({"branch": branch, "from": from, "forked": true, "before": before})]
        }
        What::Switched { branch, from } => vec![json!({"branch": branch, "from": from})],
        What::Undone { branch, from, forms } => {
            vec![json!({"branch": branch, "from": from, "undone": forms})]
        }
        What::Closed(branch) => vec![json!({"closed": branch})],
        // These are only for the log.
        What::Started { .. } | What::Read { .. } | What::Prepared { .. } => Vec::new(),
    }
}

/// The flag that allows it.
fn access_name(access: Access) -> &'static str {
    match access {
        Access::Http => "http",
        Access::Net => "net",
    }
}

fn show_outcome(outcome: &Outcome) -> Option<Value> {
    Some(match outcome {
        Outcome::Value { text, ty } => json!({"value": text, "type": ty}),
        Outcome::Defined { name, ty, suspends } => {
            let mut message = json!({"defined": name, "type": ty});
            if let Some(suspends) = suspends {
                message["suspends"] = show_suspends(*suspends).into();
            }
            message
        }
        Outcome::Type(text) => json!({"value": text}),
        Outcome::Namespace(name) => json!({"namespace": name}),
        Outcome::Loaded => return None,
    })
}

fn show_answer(answer: &Answer) -> Value {
    match answer {
        Answer::Evaluated { ok, namespace, revision, .. } => {
            json!({"ok": ok, "namespace": namespace, "revision": revision})
        }
        Answer::Stale(revision) => json!({
            "ok": false,
            "revision": revision,
            "problem": format!("definitions have changed; the session is at revision {revision}"),
        }),
        Answer::Subscribed { client, revision, last, is_complete } => json!({
            "client": client,
            "revision": revision,
            "last": last,
            "complete": is_complete,
        }),
        Answer::Built(built) => show_built(built),
        Answer::Moved(moved) => json!({
            "branch": moved.branch,
            "revision": moved.revision,
            "namespace": moved.namespace,
            "undone": moved.undone,
            "back": moved.back,
            "lost": {"tasks": moved.tasks, "handles": moved.handles},
        }),
        Answer::Branches(all) => {
            let show = |one: &BranchInfo| {
                json!({
                    "branch": one.branch,
                    "revision": one.revision,
                    "forms": one.forms,
                    "last": one.last,
                    "clients": one.clients,
                    "tasks": one.has_tasks,
                    "current": one.is_current,
                    "home": one.is_home,
                })
            };
            json!({"branches": all.iter().map(show).collect::<Vec<_>>()})
        }
        Answer::Type(ty) => json!({"type": ty}),
        Answer::Found(Some(found)) => json!({"found": show_found(found)}),
        Answer::Names(all) => {
            let show = |(text, found): &(String, Found)| {
                let mut item = show_found(found);
                item["text"] = text.as_str().into();
                item
            };
            json!({"all": all.iter().map(show).collect::<Vec<_>>()})
        }
        Answer::Source(text) => json!({"text": text}),
        Answer::Memory(memory) => show_memory(memory),
        Answer::Found(None) | Answer::Nothing | Answer::Cancelled(_) | Answer::Finished(_) => {
            json!({})
        }
    }
}

fn show_built(built: &Built) -> Value {
    json!({
        "ok": built.problems.is_empty(),
        "revision": built.revision,
        "problems": built.problems.iter().map(show_diagnostic).collect::<Vec<_>>(),
        "size": built.size.map(|size| size.component),
        "only-here": built.only_here,
        "changed": built.changed,
        "only-in-files": built.only_in_files,
        "file": built.file,
    })
}

fn show_place(place: &Place) -> Value {
    json!({
        "file": place.file,
        "line": place.line,
        "column": place.column,
        "end-line": place.end_line,
        "end-column": place.end_column,
    })
}

fn show_diagnostic(diagnostic: &Located) -> Value {
    let places = diagnostic.places.iter().map(|place| {
        let mut shown = show_place(place);
        shown["text"] = place.text.as_str().into();
        shown
    });
    json!({
        "severity": if diagnostic.is_warning { "warning" } else { "error" },
        "message": diagnostic.message,
        "places": places.collect::<Vec<_>>(),
        "notes": diagnostic.notes,
        "rendered": diagnostic.render(false),
    })
}

fn show_suspends(suspends: Suspends) -> &'static str {
    match suspends {
        Suspends::Never => "never",
        Suspends::May => "may",
        Suspends::Depends => "depends",
    }
}

fn show_found(found: &Found) -> Value {
    let mut all = json!({
        "name": found.name,
        "namespace": found.namespace,
        "kind": found.kind,
        "type": found.ty,
        "suspends": found.suspends.map(show_suspends),
        "docs": found.docs,
        "place": found.place.as_ref().map(show_place),
    });
    if found.is_broken {
        all["broken"] = true.into();
    }
    // What doesn't apply is left out.
    all.as_object_mut().unwrap().retain(|_, value| !value.is_null());
    all
}

fn show_memory(memory: &Memory) -> Value {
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
