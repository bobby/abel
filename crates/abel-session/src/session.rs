use crate::calls::Signal;
use crate::heap;
use crate::host::Host;
use crate::image::{Image, Open};
use crate::journal::{self, Effect, Recorder};
use crate::macros::MacroHost;
use crate::runtime::{Failure, Restart, Runtime};
use crate::serve::Exchanges;
use crate::standard::Streams;
use crate::trap::Trouble;
use crate::value::Value;
use crate::wasi::Grants;
use abel_compiler::emit::Options;
use abel_compiler::{Checkpoint, Compiler, DefId, Loader, Patch, Unit};
use abel_syntax::{Diagnostic, Form, Sources};
use abel_wit::Packages;
use std::collections::VecDeque;
use std::fmt;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use wasmtime::Engine;

/// An evaluation that failed. The session is as it was before.
#[derive(Debug)]
pub enum Error {
    /// The code isn't valid.
    Compile(Vec<Diagnostic>),
    /// The code stopped while running.
    Trap(Diagnostic),
    /// The program ended itself with this status.
    Exit(i32),
}

impl Error {
    pub fn render(&self, sources: &Sources, color: bool) -> String {
        match self {
            Error::Compile(all) => {
                all.iter().map(|d| d.render(sources, color)).collect::<Vec<_>>().join("\n")
            }
            Error::Trap(diagnostic) => diagnostic.render(sources, color),
            Error::Exit(status) => {
                Diagnostic::new(format!("the program ended with status {status}"))
                    .render(sources, color)
            }
        }
    }
}

/// What a form did.
#[derive(Debug)]
pub enum Outcome {
    Value(Value),
    /// A definition's name and type.
    Defined(String, String),
    /// The type that `(type form)` asks for.
    Type(String),
    Namespace(String),
}

#[derive(Debug)]
pub struct Evaluated {
    pub outcome: Outcome,
    pub broken: Broken,
}

/// Functions that stopped type-checking, with the reasons.
pub type Broken = Vec<(String, Vec<Diagnostic>)>;

impl Evaluated {
    /// What was evaluated with its type, which `Display` leaves out for a value.
    pub fn typed(&self) -> String {
        match &self.outcome {
            Outcome::Value(value) => format!("{value} : {}", value.shown_type()),
            Outcome::Defined(name, ty) => format!("{name} : {ty}"),
            Outcome::Type(ty) => ty.clone(),
            Outcome::Namespace(name) => format!("in {name}"),
        }
    }
}

/// Writes what the prompt shows, which can be read again: what isn't a value is a comment.
impl fmt::Display for Evaluated {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.outcome {
            Outcome::Value(value) => write!(f, "{value}"),
            Outcome::Type(ty) => match ty.split_once(", where ") {
                Some((ty, limits)) => write!(f, "{ty} ; where {limits}"),
                None => f.write_str(ty),
            },
            Outcome::Defined(..) | Outcome::Namespace(_) => write!(f, "; {}", self.typed()),
        }
    }
}

/// Is told what the compiler knows after a change, and the patch for it.
pub type Observer = Box<dyn FnMut(&Compiler, &Patch)>;

/// A running program that grows one form at a time: a compiler, and a runtime that gets what this
/// makes as patches.
pub struct Session {
    pub compiler: Compiler,
    runtime: Runtime,
    /// Traps in tasks that no form waited for.
    failures: Vec<Diagnostic>,
    warnings: Vec<Diagnostic>,
    interrupter: Interrupter,
    /// Is told about each change before its code runs.
    pub observer: Option<Observer>,
    /// The function that answers HTTP requests.
    pub(crate) served: Option<String>,
}

/// A session that is paused: definitions, values, tasks and what is open. None of its tasks goes on.
pub struct Branch {
    runtime: Runtime,
    compiler: Checkpoint,
    failures: Vec<Diagnostic>,
    served: Option<String>,
}

impl Branch {
    /// Whether it has tasks, which go on once it is used.
    pub fn has_tasks(&self) -> bool {
        self.runtime.has_tasks()
    }
}

/// Stops an evaluation from another thread.
#[derive(Clone)]
pub struct Interrupter {
    /// These run code.
    engines: Vec<Engine>,
    /// This reaches a session that waits.
    signal: Arc<Signal>,
}

impl Interrupter {
    pub fn interrupt(&self) {
        self.engines.iter().for_each(Engine::increment_epoch);
        self.signal.send();
    }

    /// Only ends waiting for tasks in `Session::run_tasks`.
    pub fn wake(&self) {
        self.signal.send();
    }
}

impl Session {
    pub fn new(loader: Box<dyn Loader>, packages: Packages) -> wasmtime::Result<Self> {
        Self::with_options(loader, packages, Options::default())
    }

    pub fn with_options(
        loader: Box<dyn Loader>,
        packages: Packages,
        options: Options,
    ) -> wasmtime::Result<Self> {
        let mut compiler = Compiler::new(loader, Box::new(packages.clone()));
        let runtime = Runtime::new(packages, options)?;
        let macros = MacroHost::new()?;
        let engines = vec![runtime.engine().clone(), macros.engine().clone()];
        let interrupter = Interrupter { engines, signal: runtime.signal() };
        compiler.macros = Box::new(macros);
        compiler.options = options;
        let Options { checked, fault, naive, .. } = options;
        if checked || naive || fault.is_some() {
            // The library's modules were compiled without these.
            compiler.forget_modules();
        }
        Ok(Self {
            compiler,
            runtime,
            failures: Vec::new(),
            warnings: Vec::new(),
            interrupter,
            observer: None,
            served: None,
        })
    }

    pub fn interrupter(&self) -> Interrupter {
        self.interrupter.clone()
    }

    /// What `println` and `read-line` use.
    pub fn streams(&mut self) -> &mut Streams {
        self.runtime.streams()
    }

    /// The components and host functions that the session can import. Those that are
    /// running are stopped.
    pub fn host(&mut self) -> &mut Host {
        self.runtime.host()
    }

    /// What was lost since the last time because components were started again, as far as values of the
    /// session refer to it.
    pub fn take_restarts(&mut self) -> Vec<Restart> {
        self.runtime.take_restarts()
    }

    pub(crate) fn exchanges(&self) -> &Exchanges {
        self.runtime.exchanges()
    }

    /// What the components may use, and what they were denied. This doesn't stop them.
    pub fn grants(&self) -> &Grants {
        self.runtime.grants()
    }

    /// Loads a file, and makes its namespace the current one.
    pub fn load_file(&mut self, name: &str, text: &str) -> Result<(), Error> {
        self.run(|compiler| compiler.load_file(name, text)).map(|_| ())
    }

    /// Loads a file that may be loaded already, defining again what changed in it. Returns the
    /// functions that stopped type-checking, with the reasons.
    pub fn reload_file(&mut self, name: &str, text: &str) -> Result<Broken, Error> {
        let (unit, _) = self.run(|compiler| compiler.reload_file(name, text))?;
        Ok(self.broken(&unit))
    }

    fn broken(&self, unit: &Unit) -> Broken {
        let state = self.compiler.state();
        let describe = |id: &DefId| {
            let def = state.def(*id);
            (def.name.clone(), def.broken.as_ref().unwrap().diagnostics.to_vec())
        };
        unit.broken.iter().map(describe).collect()
    }

    pub fn require(&mut self, namespace: &str) -> Result<(), Error> {
        self.runtime.record(|| Effect::Requires(namespace.to_owned()));
        self.run(|compiler| compiler.require(namespace)).map(|_| ())
    }

    pub fn eval(&mut self, form: &Form) -> Result<Evaluated, Error> {
        if let Some(asked) = self.asks_for_type(form) {
            let state = self.compiler.state();
            // As a value, a function that works with many types would have only one of them.
            let function = asked
                .symbol()
                .and_then(|name| state.describe(self.compiler.namespace(), name))
                .filter(|found| matches!(found.kind, "function" | "method"));
            let ty = match function {
                Some(found) => found.ty,
                None => self.compiler.type_of(asked).map_err(Error::Compile)?,
            };
            let ty = ty.ok_or_else(|| {
                Error::Compile(vec![Diagnostic::at(asked.span, "this has no type", "")])
            })?;
            return Ok(Evaluated { outcome: Outcome::Type(ty), broken: Vec::new() });
        }
        let (unit, value) = self.run(|compiler| compiler.eval(form))?;
        let broken = self.broken(&unit);
        let state = self.compiler.state();
        let outcome = match (value, unit.defined) {
            (Some(value), _) => Outcome::Value(value),
            (None, Some(id)) => {
                let def = state.def(id);
                Outcome::Defined(def.name.clone(), state.show_definition(id))
            }
            (None, None) if let Some(name) = unit.extended => {
                Outcome::Defined(name, "implementation".to_owned())
            }
            (None, None) => Outcome::Namespace(self.compiler.namespace().to_owned()),
        };
        Ok(Evaluated { outcome, broken })
    }

    /// The form in `(type form)`, unless the namespace has something else with that name.
    fn asks_for_type<'f>(&self, form: &'f Form) -> Option<&'f Form> {
        let [head, asked] = form.list()? else { return None };
        let symbol = head.symbol().filter(|_| head.name() == Some("type"))?;
        let own = self.compiler.state().describe(self.compiler.namespace(), symbol);
        own.is_none().then_some(asked)
    }

    /// Keeps what reaches the session from outside from now on, until `record_to` says what to do with
    /// it. This must come before anything is evaluated.
    pub fn record(&mut self) {
        self.runtime.set_tape(journal::Shared::recording());
    }

    /// Passes on what was recorded, and all that follows.
    pub fn record_to(&mut self, recorder: Recorder) {
        if let Some(tape) = self.runtime.tape() {
            tape.lock().record_to(recorder);
        }
    }

    /// Answers the session from a journal instead of what is outside. Each effect has a place, and they
    /// are in order. This must come before anything is evaluated.
    pub fn replay(&mut self, effects: VecDeque<(usize, Effect)>) {
        self.runtime.set_tape(journal::Shared::replaying(effects));
    }

    /// Lets what comes next use the effects before a place.
    pub fn allow(&mut self, place: usize) {
        if let Some(tape) = self.runtime.tape() {
            tape.lock().allow(place);
        }
    }

    /// Leaves out the effects from a place on.
    pub fn forget_effects(&mut self, place: usize) {
        if let Some(tape) = self.runtime.tape() {
            tape.lock().cut(place);
        }
    }

    /// The place of the next effect.
    pub fn next_place(&self) -> Option<usize> {
        self.runtime.tape()?.lock().place()
    }

    /// Whether the next effect is that a namespace was loaded.
    pub fn goes_on_with_load(&self) -> bool {
        let Some(tape) = self.runtime.tape() else { return false };
        matches!(tape.lock().front(), Some(Effect::Requires(_)))
    }

    /// Does what the next effect says that no form led to, with those before a place. Returns whether
    /// that is possible.
    pub fn go_on(&mut self, end: usize) -> bool {
        self.allow(end);
        let Some(next) = self.runtime.tape().and_then(|tape| tape.lock().peek().cloned()) else {
            return false;
        };
        match next {
            Effect::Proceeds => self.run_tasks(&AtomicBool::new(false)),
            Effect::Cancels => self.cancel_tasks(),
            Effect::Changed => _ = self.host(),
            Effect::Requires(name) => {
                self.runtime.takes(&Effect::Requires(name.clone()));
                // Whoever recorded this was told if it failed.
                let _ = self.require(&name);
            }
            Effect::Serves { ref text, stops_other } => {
                self.runtime.takes(&next);
                let _ = self.start_server(text, stops_other);
            }
            _ => return false,
        }
        true
    }

    pub(crate) fn record_server(&self, text: &str, stops_other: bool) {
        self.runtime.record(|| Effect::Serves { text: text.to_owned(), stops_other });
    }

    /// Whether a replay goes on.
    pub fn is_replaying(&self) -> bool {
        self.runtime.tape().is_some_and(|tape| {
            let tape = tape.lock();
            tape.is_closed() && !tape.is_over()
        })
    }

    /// Whether a replay needed more than there was, which is so if the recording was cut off.
    pub fn has_run_out(&self) -> bool {
        self.runtime.tape().is_some_and(|tape| tape.lock().has_run_out())
    }

    /// Ends a replay. From then on, what is outside can't be reached. Returns what was wrong.
    pub fn end_replay(&mut self) -> Option<String> {
        self.runtime.tape()?.lock().finish()
    }

    /// Whether the checks that have failed are to be told now.
    pub(crate) fn takes_failures(&self, has_failures: bool) -> bool {
        if has_failures {
            self.runtime.record(|| Effect::TakesFailures);
        }
        match self.is_replaying() {
            true => self.runtime.takes(&Effect::TakesFailures),
            false => has_failures,
        }
    }

    /// Copies the session's definitions and values, to go on from there later.
    pub fn image(&mut self) -> Image {
        let mut open = self.runtime.open();
        // The one that asks for requests starts again by itself.
        open.tasks -= usize::from(self.exchanges().is_asking()).min(open.tasks);
        Image::new(self.runtime.image(), self.compiler.checkpoint(), open)
    }

    /// How many bytes of memory all images of the session have together.
    pub fn images_size(&self) -> usize {
        self.runtime.images_size()
    }

    /// Goes on from an image. Returns the session as it was, which is paused. Tasks, streams and
    /// resources aren't in an image: these tasks end as if they were cancelled, except that nothing
    /// that they do then reaches the outside.
    pub fn go_to(&mut self, image: &Image) -> wasmtime::Result<Branch> {
        self.explain_failures();
        let new = self.runtime.restore(&image.runtime)?;
        let old = std::mem::replace(&mut self.runtime, new);
        Ok(self.leave(old, image.compiler.clone(), Vec::new(), None))
    }

    /// Like `go_to`, but the components go along, with the streams and resources that the image has and
    /// that are still there. Newer ones are closed. What the components did stays done. The session that
    /// this returns has none of these any more. Also returns what is gone.
    pub fn go_back(&mut self, image: &Image) -> wasmtime::Result<(Branch, Open)> {
        self.explain_failures();
        let (new, handles) = self.runtime.go_back(&image.runtime)?;
        let old = std::mem::replace(&mut self.runtime, new);
        let branch = self.leave(old, image.compiler.clone(), Vec::new(), None);
        Ok((branch, Open { tasks: image.open().tasks, handles }))
    }

    /// Goes on with a session that was paused, and pauses this one.
    pub fn switch(&mut self, branch: Branch) -> Branch {
        self.explain_failures();
        let Branch { mut runtime, compiler, failures, served } = branch;
        runtime.resume(&mut self.runtime);
        let old = std::mem::replace(&mut self.runtime, runtime);
        self.leave(old, compiler, failures, served)
    }

    fn leave(
        &mut self,
        runtime: Runtime,
        next: Checkpoint,
        failures: Vec<Diagnostic>,
        served: Option<String>,
    ) -> Branch {
        let compiler = self.compiler.checkpoint();
        self.compiler.go_to(next);
        let failures = std::mem::replace(&mut self.failures, failures);
        let served = std::mem::replace(&mut self.served, served);
        Branch { runtime, compiler, failures, served }
    }

    /// Checks that memory holds exactly what the session's definitions refer to.
    pub fn check_memory(&mut self) -> Result<(), String> {
        self.runtime.check_memory()
    }

    /// Lists what is in memory, by type.
    pub fn memory(&mut self) -> Result<heap::Memory, String> {
        self.runtime.memory()
    }

    /// Bytes of memory that are set aside for values, whether in use or not.
    pub fn memory_used(&self) -> u32 {
        self.runtime.memory_used()
    }

    /// Whether some bytes are anywhere in memory, freed or not.
    pub fn memory_contains(&self, bytes: &[u8]) -> bool {
        self.runtime.memory_contains(bytes)
    }

    /// Whether tasks go on although no form runs.
    pub fn has_tasks(&self) -> bool {
        self.runtime.has_tasks()
    }

    /// Frees what nothing refers to any more.
    pub(crate) fn clean_up(&mut self) {
        self.runtime.clean_up();
    }

    /// What may be mistakes in the definitions since the last call.
    pub fn take_warnings(&mut self) -> Vec<Diagnostic> {
        std::mem::take(&mut self.warnings)
    }

    /// Whether a task that no form waited for has failed since the last time.
    pub fn has_task_failures(&self) -> bool {
        !self.failures.is_empty() || self.runtime.has_failures()
    }

    /// The traps in tasks that no form waited for, since the last time.
    pub fn take_task_failures(&mut self) -> Vec<Diagnostic> {
        self.explain_failures();
        std::mem::take(&mut self.failures)
    }

    /// Cancels all tasks, except for those that send what a component still relies on.
    pub fn cancel_tasks(&mut self) {
        self.runtime.cancel_tasks();
    }

    /// Lets tasks go on until none of them can, or until `is_enough`. Whoever sets that must
    /// call `Interrupter::wake` afterwards.
    pub fn run_tasks(&mut self, is_enough: &AtomicBool) {
        self.runtime.run_tasks(is_enough);
    }

    /// Like `run_tasks`, but stops when a task fails too.
    pub fn run_tasks_until_failure(&mut self, is_enough: &AtomicBool) {
        if !self.has_task_failures() {
            self.runtime.run_tasks_until_failure(is_enough);
        }
    }

    fn explain(&self, trouble: &Trouble) -> Diagnostic {
        trouble.explain(self.compiler.state(), &self.compiler.sources)
    }

    /// Explains why tasks have stopped. This must come before the definitions change that say it.
    fn explain_failures(&mut self) {
        for trouble in self.runtime.take_failures() {
            let note = "this ended a task that `spawn` started";
            self.failures.push(self.explain(&trouble).note(note));
        }
    }

    /// Compiles a change and runs its code. If either fails, the change is undone.
    pub(crate) fn run(
        &mut self,
        change: impl FnOnce(&mut Compiler) -> Result<Unit, Vec<Diagnostic>>,
    ) -> Result<(Unit, Option<Value>), Error> {
        self.runtime.listen();
        self.explain_failures();
        let pending = self.compiler.prepare(change).map_err(Error::Compile)?;
        if let Some(observe) = &mut self.observer {
            observe(&self.compiler, &pending.patch);
        }
        let result = match cfg!(debug_assertions) {
            // Nothing else may reach the runtime than what can be stored and sent.
            true => {
                let copy = Patch::from_bytes(&pending.patch.to_bytes());
                self.runtime.apply(&copy.expect("it can be read"))
            }
            false => self.runtime.apply(&pending.patch),
        };
        self.explain_failures();
        match result {
            Ok(value) => {
                let unit = self.compiler.commit(pending);
                self.warnings.extend(unit.warnings.iter().cloned());
                let state = self.compiler.state();
                let value = value.map(|(ty, tree)| {
                    let shown = match unit.last {
                        Some(id) => state.show_value(id),
                        None => state.show_modes(&ty, &unit.entry_modes),
                    };
                    Value::new(state, self.compiler.namespace(), &ty, tree).with_type(shown)
                });
                Ok((unit, value))
            }
            Err(Failure { trouble, kept }) => {
                let diagnostic = self.explain(&trouble);
                self.compiler.abort(pending, &kept);
                Err(Error::Trap(diagnostic))
            }
        }
    }

    /// Reads the value of a definition.
    pub(crate) fn kept(&mut self, id: DefId) -> Value {
        let (global, ty) = self.compiler.value(id);
        let tree = self.runtime.read(global, ty);
        let (state, namespace) = (self.compiler.state(), self.compiler.namespace());
        Value::new(state, namespace, ty, tree).with_type(state.show_value(id))
    }
}
