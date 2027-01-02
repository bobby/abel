use crate::branches::{Branches, Number};
use crate::client::{Door, Message, Role, Shared};
use crate::draft::Origin;
use crate::event::{
    Answer, Broken, Command, Found, Granted, Moved, Outcome, Position, Stream, Submitted, What,
    locate,
};
use crate::files::Files;
use crate::hub::{Cause, Hub, Now};
use crate::request::{Action, Code, Request};
use crate::shadow::{Change, Report};
use abel_compiler::{Compiler, Patch, Revision};
use abel_session::packed::Packed;
use abel_session::standard::{Input, Ready, Streams};
use abel_session::wasi::{self, Access, Written};
use abel_session::{Error, Evaluated, Project, Session};
use abel_syntax::{Diagnostic, FileId, Kind, Sources, Symbol, read_one};
use std::collections::{BTreeMap, BTreeSet};
use std::net::TcpListener;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{Receiver, Sender, channel};
use std::sync::{Arc, Mutex, MutexGuard};

/// The largest line or column that code can start at.
const LAST: usize = 64 << 20;

/// Something can't be done, and this says why.
type Result<T> = std::result::Result<T, String>;

/// Owns a session, and does what its clients ask for, one request at a time. Tasks go on between
/// them.
pub struct Engine {
    pub(crate) session: Session,
    pub(crate) door: Door,
    messages: Receiver<Message>,
    clients: BTreeMap<u64, Member>,
    serving: Option<Serving>,
    pub(crate) branches: Branches,
    pub(crate) reading: Arc<Mutex<Reading>>,
    /// Gets each change of definitions.
    shadow: Option<Sender<Change>>,
    /// The revision of the definitions that the shadow has.
    shadow_at: Revision,
}

/// Logs changes before they run.
pub(crate) struct Reading {
    now: Now,
    /// How many sources were there when they were looked at last.
    known: usize,
    /// The file that is being loaded, which is logged already.
    loads: Option<String>,
    /// What was read for the current change, for the shadow.
    reads: Vec<(String, String)>,
    /// The code of each patch, if somebody wants to compare it.
    pub patches: Option<Vec<Vec<u8>>>,
    /// Whether changes come now that were made before there was an engine.
    pub is_early: bool,
}

struct Member {
    role: Role,
    branch: Number,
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
        let now = Now { hub: Arc::default(), running: Arc::default(), owner: Arc::default() };
        let output = |stream| {
            let (now, interrupter) = (now.clone(), interrupter.clone());
            crate::hub::Output { now, stream, rest: Vec::new(), interrupter }
        };
        let input = Arc::new(crate::hub::Input { now: now.clone(), rest: Mutex::default() });
        *session.streams() = Streams {
            output: Box::new(output(Stream::Output)),
            error: Box::new(output(Stream::Error)),
            input: Input::Process(Ready::new(input.clone())),
        };
        let written = |stream| Written(Arc::new(Mutex::new(output(stream))));
        session.host().grants.streams = Some(wasi::Streams {
            input,
            output: written(Stream::Output),
            error: written(Stream::Error),
        });

        let revision = session.compiler.revision();
        let (abel, granted) = (env!("CARGO_PKG_VERSION").to_owned(), granted(&session));
        now.hub.lock().unwrap().revision = revision;
        now.hub.lock().unwrap().log(None, What::Started { abel, revision, granted });
        let mut reading = Reading {
            now: now.clone(),
            known: 0,
            loads: None,
            reads: Vec::new(),
            patches: None,
            is_early: false,
        };
        reading.note(&session.compiler);
        let reading = Arc::new(Mutex::new(reading));
        let observer = reading.clone();
        session.observer = Some(Box::new(move |compiler: &Compiler, patch: &Patch| {
            observer.lock().unwrap().prepared(compiler, patch);
        }));
        let door = Door { sender, shared, now, interrupter };
        Self {
            session,
            door,
            messages,
            clients: BTreeMap::new(),
            serving: None,
            branches: Branches::new(revision),
            reading,
            shadow: None,
            shadow_at: revision,
        }
    }

    /// Like `record`, but also with what the session gets from outside, so that it can be replayed.
    /// That needs what it uses of its project, and `Session::record` before anything was evaluated.
    pub fn record_effects(&mut self, project: &Path, packed: &Packed) -> std::io::Result<PathBuf> {
        let directory = self.record(project)?;
        self.hub().write(|files| files.write_packed(packed));
        let hub = self.door.now.hub.clone();
        self.session.record_to(Box::new(move |effect| {
            hub.lock().unwrap().write(|files| files.write_effect(effect));
        }));
        let hub = self.door.now.hub.clone();
        self.branches.observer = Some(Box::new(move |one| {
            hub.lock().unwrap().write(|files| files.write_move(one));
        }));
        Ok(directory)
    }

    /// Also writes all events to files in the directory of a project. Returns where.
    pub fn record(&mut self, project: &Path) -> std::io::Result<PathBuf> {
        let files = Files::new(project)?;
        let directory = files.directory().to_owned();
        self.hub().log.write_to(files)?;
        Ok(directory)
    }

    /// Keeps the component that the session's definitions would make, on a thread of its own. With
    /// `notes`, all clients hear what works in the session and not in a file.
    pub fn shadow(&mut self, project: Option<Project>, notes: bool) {
        let shadow = crate::shadow::start(project, notes, self.door());
        for (name, text) in std::mem::take(&mut self.reading.lock().unwrap().reads) {
            let _ = shadow.send(Change::File { name, text });
        }
        self.shadow_at = self.branches.line().revision;
        let _ = shadow.send(Change::GoTo(self.shadow_at));
        self.shadow = Some(shadow);
    }

    pub(crate) fn hub(&self) -> MutexGuard<'_, Hub> {
        self.door.now.hub.lock().unwrap()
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
                Some(Message::Joined(id, role)) => {
                    let namespace = self.session.compiler.namespace().to_owned();
                    let branch = self.branches.current;
                    self.clients.insert(id, Member { role, branch, namespace });
                }
                Some(Message::Request(id, request)) => self.handle(id, request),
                Some(Message::Left(id)) => {
                    let left = self.clients.remove(&id);
                    self.hub().leave(id);
                    if left.is_some_and(|client| client.role == Role::Owner) {
                        return;
                    }
                }
                Some(Message::Shadow(Report { notes, answers })) => {
                    for note in notes {
                        self.hub().log(None, What::Unbuildable(note));
                    }
                    for (cause, built) in answers {
                        let built = built.map(|built| Answer::Built(Box::new(built)));
                        self.hub().log(Some(&cause), What::Done(built));
                    }
                }
                None => {}
            }
            self.tell_news();
            for (id, member) in &self.clients {
                self.hub().rest(*id, &member.namespace);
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
        for what in news {
            self.hub().log(None, what);
        }
        self.tell_failures();
    }

    /// Tells all clients why tasks stopped that no request waited for.
    pub(crate) fn tell_failures(&mut self) {
        let failures = failures(&mut self.session);
        for one in locate(&self.session.compiler.sources, &failures) {
            self.hub().log(None, What::Diagnostic(one));
        }
        for one in self.session.take_restarts() {
            self.hub().log(None, What::Restarted(one));
        }
    }

    fn handle(&mut self, id: u64, request: Request) {
        let Some(member) = self.clients.get_mut(&id) else { return };
        if let Some(branch) = request.branch {
            if !self.branches.has(branch) {
                let cause = Cause { client: id, request: request.id };
                let problem = format!("there is no branch {branch}");
                self.hub().tell(&cause, What::Done(Err(problem)));
                return;
            }
            member.branch = branch;
        }
        let branch = member.branch;
        self.enter(branch);
        if request.branch.is_some() {
            let compiler = &mut self.session.compiler;
            let home = compiler.namespace().to_owned();
            let member = self.clients.get_mut(&id).expect("it is there");
            if !compiler.enter(&member.namespace) {
                member.namespace.clone_from(&home);
            }
            compiler.enter(&home);
        }
        self.do_request(id, request);
        // What this started can have failed meanwhile.
        if self.branches.current != self.home() {
            self.tell_failures();
        }
        self.enter(self.home());
    }

    /// The branch whose tasks go on between requests. It is that of the owner.
    fn home(&self) -> Number {
        let owner = self.clients.values().find(|member| member.role == Role::Owner);
        owner.map_or(self.branches.current, |owner| owner.branch)
    }

    fn enter(&mut self, branch: Number) {
        self.branches.enter(&mut self.session, branch);
        self.note_branch();
    }

    pub(crate) fn note_branch(&mut self) {
        let (branch, revision) = (self.branches.current, self.branches.line().revision);
        let mut hub = self.hub();
        (hub.branch, hub.revision) = (branch, revision);
    }

    fn do_request(&mut self, id: u64, request: Request) {
        let member = &self.clients[&id];
        let before = self.session.compiler.namespace().to_owned();
        let revision = self.branches.line().revision;
        let cause = Cause { client: id, request: request.id };
        let mut reply = Reply {
            cause: cause.clone(),
            role: member.role,
            now: self.door.now.clone(),
            namespace: member.namespace.clone(),
            denied: BTreeSet::new(),
            revision,
            branches: &mut self.branches,
            reading: self.reading.clone(),
            shadow: self.shadow.clone(),
        };
        let namespace = request.namespace.unwrap_or_else(|| reply.namespace.clone());
        if let Some(shadow) = self.shadow.as_ref().filter(|_| self.shadow_at != revision) {
            let _ = shadow.send(Change::GoTo(revision));
            self.shadow_at = revision;
        }
        *reply.now.running.lock().unwrap() = Some(cause.clone());
        let result = match request.expected.filter(|expected| *expected != revision) {
            Some(_) => Ok(Answer::Stale(revision)),
            None => match (request.action, &self.shadow) {
                (
                    action @ (Action::Fork { .. }
                    | Action::Switch(_)
                    | Action::Undo { .. }
                    | Action::Close(_)
                    | Action::Branches),
                    _,
                ) => {
                    *reply.now.running.lock().unwrap() = None;
                    let result = self.change_branch(id, &cause, action);
                    match &result {
                        Ok(Answer::Moved(_)) => {
                            _ = self.hub().log(Some(&cause), What::Done(result))
                        }
                        _ => self.hub().tell(&cause, What::Done(result)),
                    }
                    return;
                }
                (Action::Build { .. } | Action::Notes(_), None) => {
                    Err("this session doesn't build anything".to_owned())
                }
                // The answer comes once it is built.
                (Action::Build { path }, Some(shadow)) => {
                    *reply.now.running.lock().unwrap() = None;
                    let _ = shadow.send(Change::Build { cause: reply.cause, path });
                    return;
                }
                (Action::Notes(has_notes), Some(shadow)) => {
                    let _ = shadow.send(Change::Notes(has_notes));
                    Ok(Answer::Nothing)
                }
                (action, _) => reply.answer(&mut self.session, &namespace, action),
            },
        };
        *reply.now.running.lock().unwrap() = None;
        reply.branches.line().revision = reply.revision;
        self.shadow_at = reply.revision;
        self.door.now.hub.lock().unwrap().revision = reply.revision;
        reply.show_notes(&mut self.session);
        for access in std::mem::take(&mut reply.denied) {
            self.door.now.hub.lock().unwrap().tell_others(id, &What::Denied(access));
        }
        // New clients start in the owner's.
        let home = if reply.role == Role::Owner { &reply.namespace } else { &before };
        self.session.compiler.enter(home);
        // Questions change nothing, so they aren't in the log.
        match &result {
            Ok(Answer::Evaluated { .. } | Answer::Cancelled(_) | Answer::Finished(_)) => {
                reply.send(What::Done(result));
            }
            _ => self.door.now.hub.lock().unwrap().tell(&reply.cause, What::Done(result)),
        }
        let namespace = reply.namespace;
        if let Some(member) = self.clients.get_mut(&id) {
            member.namespace = namespace;
        }
    }

    /// Does what a request asks for with the branches of the session.
    fn change_branch(&mut self, id: u64, cause: &Cause, action: Action) -> Result<Answer> {
        let from = self.branches.current;
        let mut moved = Moved::default();
        let what = match action {
            Action::Branches => {
                let count =
                    |branch| self.clients.values().filter(|member| member.branch == branch).count();
                return Ok(Answer::Branches(self.branches.list(&self.session, self.home(), count)));
            }
            Action::Close(branch) => {
                if !self.branches.has(branch) {
                    return Err(format!("there is no branch {branch}"));
                }
                if self.clients.values().any(|member| member.branch == branch) {
                    return Err(format!("branch {branch} is in use"));
                }
                self.branches.close(branch);
                self.hub().log(Some(cause), What::Closed(branch));
                return Ok(Answer::Nothing);
            }
            Action::Switch(branch) => {
                if !self.branches.has(branch) {
                    return Err(format!("there is no branch {branch}"));
                }
                self.branches.enter(&mut self.session, branch);
                What::Switched { branch, from }
            }
            Action::Fork { at } => {
                let step = match at {
                    Some(at) => Some(self.branches.find(at).ok_or("there is no image from then")?),
                    None => None,
                };
                let before = step.map(|step| self.branches.line().steps[step].position);
                let open = self.branches.fork(&mut self.session, step)?;
                (moved.tasks, moved.handles) = (open.tasks, open.handles);
                What::Forked { branch: self.branches.current, from, before }
            }
            Action::Undo { nearest } => {
                let found = self.branches.find(Position::MAX);
                let steps = &self.branches.line().steps;
                let Some(last) = steps.len().checked_sub(1) else {
                    return Err("there is nothing to undo".into());
                };
                let step = found.ok_or("there is no image from before a form any more")?;
                if step != last && !nearest {
                    return Err(format!(
                        "there is no image from just before the last form; the nearest one is {} \
                         forms back, before `{}`",
                        last - step + 1,
                        steps[step].text
                    ));
                }
                let forms: Vec<_> = steps[step..].iter().map(|one| one.text.to_string()).collect();
                let (open, back) = self.branches.undo(&mut self.session, step)?;
                (moved.tasks, moved.handles) = (open.tasks, open.handles);
                (moved.undone, moved.back) = (forms.clone(), Some(back));
                What::Undone { branch: self.branches.current, from, forms }
            }
            _ => unreachable!("the others are for a reply"),
        };
        self.note_branch();
        let goes_alone = matches!(what, What::Forked { .. });
        let branch = self.branches.current;
        let compiler = &mut self.session.compiler;
        let home = compiler.namespace().to_owned();
        let mut others = Vec::new();
        for (other, member) in &mut self.clients {
            if member.branch == from && (*other == id || !goes_alone) {
                if *other != id {
                    others.push(*other);
                }
                member.branch = branch;
                if !compiler.enter(&member.namespace) {
                    member.namespace.clone_from(&home);
                }
            }
        }
        compiler.enter(&home);
        if branch != from {
            self.hub().log(Some(cause), what.clone());
        }
        if branch != from {
            self.hub().tell_these(&others, &what);
        }
        moved.branch = branch;
        moved.revision = self.branches.line().revision;
        moved.namespace.clone_from(&self.clients[&id].namespace);
        Ok(Answer::Moved(moved))
    }
}

impl Reading {
    /// Logs the files of the project that were read since the last time.
    fn note(&mut self, compiler: &Compiler) {
        let sources = &compiler.sources;
        for file in sources.files().skip(self.known) {
            let name = sources.name(file);
            let is_new = self.loads.as_deref() != Some(name) && !is_library(compiler, name);
            if is_new && name.ends_with(".abel") {
                let (file, text) = (name.to_owned(), sources.text(file).to_string());
                self.reads.push((file.clone(), text.clone()));
                self.log(What::Read { file, text });
            }
        }
        self.skip(sources);
    }

    /// What is there now needs no mention.
    fn skip(&mut self, sources: &Sources) {
        self.known = sources.files().count();
    }

    fn log(&self, what: What) {
        let cause = self.now.running.lock().unwrap().clone();
        self.now.hub.lock().unwrap().log(cause.as_ref(), what);
    }

    fn prepared(&mut self, compiler: &Compiler, patch: &Patch) {
        self.note(compiler);
        if self.is_early {
            return;
        }
        if let Some(patches) = &mut self.patches {
            patches.push(patch.wasm.clone());
        }
        let kept = match self.now.hub.lock().unwrap().log.files() {
            // The event can't be written either then, which says why.
            Some(files) => files.keep(&patch.to_bytes()).ok(),
            None => None,
        };
        self.log(What::Prepared { revision: patch.revision, patch: kept });
    }
}

fn is_library(compiler: &Compiler, name: &str) -> bool {
    // The last has only uses of generic functions, which are compiled with the library.
    compiler.state().library_source(&compiler.sources, name).is_some() || name == "abel/common.abel"
}

/// Answers one request.
pub(crate) struct Reply<'a> {
    pub cause: Cause,
    pub role: Role,
    pub now: Now,
    /// That of the client after the request.
    pub namespace: String,
    /// What was used without being granted.
    pub denied: BTreeSet<Access>,
    /// The last change of definitions.
    pub revision: Revision,
    pub branches: &'a mut Branches,
    pub reading: Arc<Mutex<Reading>>,
    pub shadow: Option<Sender<Change>>,
}

impl Reply<'_> {
    fn send(&self, what: What) {
        self.now.hub.lock().unwrap().log(Some(&self.cause), what);
    }

    /// Tells only the client.
    fn tell(&self, sources: &Sources, all: &[Diagnostic]) {
        let mut hub = self.now.hub.lock().unwrap();
        locate(sources, all)
            .into_iter()
            .for_each(|one| hub.tell(&self.cause, What::Diagnostic(one)));
    }

    fn diagnostics(&self, sources: &Sources, all: &[Diagnostic]) {
        locate(sources, all).into_iter().for_each(|one| self.send(What::Diagnostic(one)));
    }

    /// Logs what is about to be compiled, and where it is from. Returns its position.
    fn submit(&self, session: &Session, (file, at): (FileId, usize), text: &str) -> Position {
        let sources = &session.compiler.sources;
        let (line, column) = sources.position(file, at as u32);
        self.send(What::Submitted(Submitted {
            namespace: session.compiler.namespace().to_owned(),
            file: sources.name(file).to_owned(),
            line,
            column,
            text: text.to_owned(),
            is_file: false,
        }));
        self.reading.lock().unwrap().skip(sources);
        self.position()
    }

    /// That of the last event.
    fn position(&self) -> Position {
        self.now.hub.lock().unwrap().log.last()
    }

    /// Notes what `Branches::prepare` was for. If it didn't compile, it was nothing.
    fn step<T>(&mut self, at: Position, text: &str, result: &std::result::Result<T, Error>) {
        match result {
            Err(Error::Compile(_)) => self.branches.forget(at),
            _ => self.branches.add(at, text),
        }
    }

    /// Logs files that were read for something that didn't compile.
    fn note_rest(&self, session: &Session) {
        let mut reading = self.reading.lock().unwrap();
        reading.note(&session.compiler);
        reading.loads = None;
    }

    /// Definitions have changed. The files that were read for that come first.
    fn changed(&mut self, session: &Session, change: Change, broken: &[Broken]) {
        self.revision = session.compiler.revision();
        let reads = std::mem::take(&mut self.reading.lock().unwrap().reads);
        let Some(shadow) = &self.shadow else { return };
        let reads = reads.into_iter().map(|(name, text)| Change::File { name, text });
        let reasons = broken.iter().flat_map(|one| one.reasons.clone()).collect();
        let others = [change, Change::Known(reasons), Change::Revision(self.revision)];
        // Without it, the session goes on as before.
        reads.chain(others).for_each(|change| _ = shadow.send(change));
    }

    fn error(&self, session: &Session, error: &Error) {
        self.reading.lock().unwrap().reads.clear();
        let all = explain(&session.compiler.sources, error);
        self.send(match error {
            Error::Compile(_) => What::Rejected(all),
            Error::Trap(_) | Error::Exit(_) => What::Failed(all),
        });
    }

    /// Does what a request asks for.
    pub fn answer(
        &mut self,
        session: &mut Session,
        namespace: &str,
        action: Action,
    ) -> Result<Answer> {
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
                let (ok, command) = self.without_input(session, |reply, session| {
                    reply.eval(session, &code, goes_on, has_commands)
                })?;
                let (namespace, revision) = (self.namespace.clone(), self.revision);
                Answer::Evaluated { ok, namespace, command, revision }
            }
            Action::Load { file, text } => {
                let ok = self.without_input(session, |reply, session| {
                    reply.reading.lock().unwrap().loads = Some(file.clone());
                    reply.send(What::Submitted(Submitted {
                        namespace: session.compiler.namespace().to_owned(),
                        file: file.clone(),
                        line: 1,
                        column: 1,
                        text: text.clone(),
                        is_file: true,
                    }));
                    let position = reply.position();
                    reply.branches.line().revision = reply.revision;
                    reply.branches.prepare(session, position);
                    let result = session.reload_file(&file, &text);
                    reply.step(position, &format!("the file {file}"), &result);
                    reply.note_rest(session);
                    reply.show_problems(session);
                    match &result {
                        Ok(all) => {
                            let broken = broken(&session.compiler.sources, all);
                            let (name, text) = (file.clone(), text.clone());
                            reply.changed(session, Change::File { name, text }, &broken);
                            reply.send(What::Evaluated { outcome: Outcome::Loaded, broken });
                        }
                        Err(error) => reply.error(session, error),
                    }
                    result.is_ok()
                });
                if ok {
                    self.namespace = session.compiler.namespace().to_owned();
                }
                let (namespace, revision) = (self.namespace.clone(), self.revision);
                Answer::Evaluated { ok, namespace, command: None, revision }
            }
            Action::Type(code) => {
                let (file, text, start) = add_source(session, &code)?;
                let form = match read_one(file, &text, start) {
                    Ok(Some((form, _))) => form,
                    Ok(None) => return Err("there is no code in `text`".into()),
                    Err(error) => {
                        self.tell(&session.compiler.sources, &[error.diagnostic]);
                        return Ok(Answer::Nothing);
                    }
                };
                match session.compiler.type_of(&form) {
                    Ok(ty) => Answer::Type(ty),
                    Err(all) => {
                        self.tell(&session.compiler.sources, &all);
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
            Action::Build { .. }
            | Action::Notes(_)
            | Action::Fork { .. }
            | Action::Switch(_)
            | Action::Undo { .. }
            | Action::Close(_)
            | Action::Branches => unreachable!("the engine does that"),
            Action::Reject(problem) => return Err(problem),
        })
    }

    /// Lets the code of a guest see the end of input, while tasks of the owner can still wait for it.
    fn without_input<T>(
        &mut self,
        session: &mut Session,
        action: impl FnOnce(&mut Self, &mut Session) -> T,
    ) -> T {
        if self.role == Role::Owner {
            return action(self, session);
        }
        let none = Input::Other(Box::new(std::io::empty()));
        let before = std::mem::replace(&mut session.streams().input, none);
        let result = action(self, session);
        session.streams().input = before;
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
                    let rest = text[offset..].trim_start();
                    let start = text.len() - rest.len();
                    self.submit(session, (file, start), rest.trim_end());
                    let all = locate(&session.compiler.sources, &[error.diagnostic]);
                    self.send(What::Rejected(all));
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
            let (start, end) = (form.span.start as usize, form.span.end as usize);
            let position = self.submit(session, (file, start), &text[start..end]);
            self.branches.line().revision = self.revision;
            self.branches.prepare(session, position);
            let result = session.eval(&form);
            match &result {
                // This changes nothing.
                Ok(Evaluated { outcome: abel_session::Outcome::Type(_), .. }) => {
                    self.branches.forget(position);
                }
                _ => self.step(position, &text[start..end], &result),
            }
            self.note_rest(session);
            let mut failed = self.show_problems(session);
            // `ns` changes it.
            self.namespace = session.compiler.namespace().to_owned();
            match result {
                Ok(evaluated) => {
                    use abel_session::Outcome as Found;
                    let broken = broken(&session.compiler.sources, &evaluated.broken);
                    if !matches!(evaluated.outcome, Found::Value(_) | Found::Type(_)) {
                        let before = text[..start].rsplit('\n').next().unwrap_or_default();
                        let line = text[..start].matches('\n').count() + 1;
                        let (file, before) = (code.file.clone(), before.to_owned());
                        let origin = Origin { file, line, before };
                        // An `ns` form says itself which one it is for.
                        let namespace = session.compiler.namespace().to_owned();
                        let text = text[start..end].to_owned();
                        self.changed(session, Change::Form { namespace, text, origin }, &broken);
                    }
                    self.send(What::Evaluated { outcome: outcome(session, evaluated), broken });
                }
                Err(error) => {
                    self.error(session, &error);
                    failed = true;
                }
            }
            self.show_notes(session);
            ok &= !failed;
            if failed && !goes_on {
                return Ok((false, None));
            }
        }
    }

    /// Tells what the client should know besides the outcome.
    fn show_notes(&mut self, session: &mut Session) {
        session.take_restarts().into_iter().for_each(|all| self.send(What::Restarted(all)));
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

fn granted(session: &Session) -> Granted {
    let grants = session.grants();
    let directories = grants.dirs.iter().map(|directory| {
        let wasi::Directory { path, name, writable } = directory;
        (path.display().to_string(), name.clone(), *writable)
    });
    Granted {
        http: grants.http,
        net: grants.net,
        directories: directories.collect(),
        variables: grants.env.iter().map(|(name, _)| name.clone()).collect(),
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
