use crate::bridge::{self, core_value};
use crate::calls::{Call, Signal};
use crate::heap::Heap;
use crate::host::{Host, ImportFailed, Running};
use crate::macros::MacroHost;
use crate::trap::explain;
use crate::value::{Value, bits};
use abel_compiler::emit::{
    self, DELIVER, EVAL, FINISH, INIT, INIT_ONE, KEEP_ONE, MEMORY, Options, REALLOC, RELEASE,
    RESET, SESSION, Site, TABLE, global_name,
};
use abel_compiler::layout::Layouts;
use abel_compiler::wit::Import;
use abel_compiler::{Compiler, DefId, DefKind, Loader, Type, Unit, runtime};
use abel_syntax::{Diagnostic, Form, Sources};
use abel_wit::Packages;
use std::collections::{BTreeMap, HashMap};
use std::fmt;
use std::sync::Arc;
use wasmtime::{
    AsContextMut, Caller, Config, Engine, Extern, Func, FuncType, Global, GlobalType, Instance,
    Memory, MemoryType, Module, Mutability, Ref, RefType, Store, StoreContextMut, Table, TableType,
    Val, ValType,
};

/// An evaluation that failed. The session is as it was before.
#[derive(Debug)]
pub enum Error {
    /// The code isn't valid.
    Compile(Vec<Diagnostic>),
    /// The code stopped while running.
    Trap(Diagnostic),
}

impl Error {
    pub fn render(&self, sources: &Sources, color: bool) -> String {
        match self {
            Error::Compile(all) => {
                all.iter().map(|d| d.render(sources, color)).collect::<Vec<_>>().join("\n")
            }
            Error::Trap(diagnostic) => diagnostic.render(sources, color),
        }
    }
}

/// What a form did.
#[derive(Debug)]
pub enum Outcome {
    Value(Value),
    /// A definition's name and type.
    Defined(String, String),
    Namespace(String),
}

#[derive(Debug)]
pub struct Evaluated {
    pub outcome: Outcome,
    /// Functions that stopped type-checking, with the reasons.
    pub broken: Vec<(String, Vec<Diagnostic>)>,
}

impl fmt::Display for Evaluated {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.outcome {
            Outcome::Value(value) => write!(f, "{value} : {}", value.shown_type()),
            Outcome::Defined(name, ty) => write!(f, "{name} : {ty}"),
            Outcome::Namespace(name) => write!(f, "in {name}"),
        }
    }
}

/// A running program that grows one form at a time.
///
/// Its store must never hold components: Wasmtime disables a store that has them after
/// any trap (see `prototypes/m0/FINDINGS.md`). Those that are imported are in another.
pub struct Session {
    pub compiler: Compiler,
    store: Store<Outside>,
    table: Table,
    memory: Memory,
    /// The parts of top-level values, by import name.
    globals: HashMap<String, Global>,
    /// Globals of modules that must be zero again after a trap.
    resets: Vec<Global>,
    tags: BTreeMap<u32, String>,
    captures: HashMap<u32, Vec<Type>>,
    /// The functions that stand for imports.
    imports: HashMap<Import, Func>,
    options: Options,
    /// Where each module can trap, by module number.
    sites: Vec<Vec<Site>>,
    interrupter: Interrupter,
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
}

/// What imported functions need.
struct Outside {
    packages: Packages,
    host: Host,
    /// The components, once an import has been called.
    running: Option<Running>,
    memory: Option<Memory>,
    /// The session's `cabi_realloc`, once there are imports.
    allocate: Option<Func>,
    signal: Arc<Signal>,
    /// How often that had been sent when the evaluation started.
    signals: u64,
    /// What the current task keeps.
    context: i32,
    /// The last set of calls that was made.
    last_set: i32,
}

/// Session memory while the host writes the results of imports.
struct Guest<'a> {
    store: StoreContextMut<'a, Outside>,
    memory: Memory,
    allocate: Func,
}

impl<'a> Guest<'a> {
    fn new(store: StoreContextMut<'a, Outside>) -> Self {
        let outside = store.data();
        let (memory, allocate) = (outside.memory.unwrap(), outside.allocate.unwrap());
        Self { store, memory, allocate }
    }
}

impl bridge::Memory for Guest<'_> {
    fn data(&mut self) -> &mut [u8] {
        self.memory.data_mut(&mut self.store)
    }

    fn allocate(&mut self, size: u32, align: u32) -> wasmtime::Result<u32> {
        let args = [0, 0, align, size].map(|word| Val::I32(word as i32));
        let mut result = [Val::I32(0)];
        self.allocate.call(&mut self.store, &args, &mut result)?;
        Ok(result[0].unwrap_i32() as u32)
    }
}

impl Outside {
    /// Runs `action` with the components, which are started if necessary.
    fn with<T>(
        &mut self,
        action: impl FnOnce(&mut Host, &mut Running, &Packages) -> wasmtime::Result<T>,
    ) -> wasmtime::Result<T> {
        let mut running = match self.running.take() {
            Some(running) => running,
            None => self.host.start(&self.packages)?,
        };
        let result = action(&mut self.host, &mut running, &self.packages)?;
        // After a failure they can't be used again, so they aren't kept.
        self.running = Some(running);
        Ok(result)
    }
}

/// Calls an import for the session's code.
fn call_import(
    mut caller: Caller<'_, Outside>,
    import: &Import,
    ty: &FuncType,
    params: &[Val],
    results: &mut [Val],
) -> wasmtime::Result<()> {
    let memory = caller.data().memory.unwrap();
    let params: Vec<_> = params.iter().map(bits).collect();
    let find = |host: &mut Host, running: &mut Running, packages: &Packages| {
        host.find(running, import, packages)
    };
    let (func, signature) = caller.data_mut().with(find)?;
    let args = signature.lift(memory.data(&caller), &params)?;
    let mut values = vec![wasmtime::component::Val::Bool(false); signature.has_result() as usize];
    caller.data_mut().with(|host, running, _| {
        running.store.set_epoch_deadline(1);
        host.call(&mut running.store, func, &args, &mut values).map_err(|e| failed(import, e))
    })?;
    let mut guest = Guest::new(caller.as_context_mut());
    let direct = signature.lower(&mut guest, &params, values.first())?;
    if let (Some(bits), [result]) = (direct, results) {
        *result = core_value(&ty.result(0).unwrap(), bits);
    }
    Ok(())
}

// What the session tells its code about calls, as the canonical ABI does.
const EVENT_SUBTASK: i32 = 1;
const EVENT_CANCELLED: i32 = 6;
const STARTED: i32 = 1;
const RETURNED: i32 = 2;
const CANCELLED: i32 = 4;
/// What a session's code returns when it has nothing to wait for any more.
const DONE: i32 = 1;

/// Starts a call of an async import. It never returns at once, so its result is written
/// when the session's code is told about it.
fn begin_import(
    mut caller: Caller<'_, Outside>,
    import: &Import,
    params: &[Val],
) -> wasmtime::Result<i32> {
    let memory = caller.data().memory.unwrap();
    let params: Vec<_> = params.iter().map(bits).collect();
    let find = |host: &mut Host, running: &mut Running, packages: &Packages| {
        host.find(running, import, packages)
    };
    let found = caller.data_mut().with(find)?;
    let args = found.1.lift(memory.data(&caller), &params)?;
    let to = if found.1.has_result() { *params.last().unwrap() as u32 } else { 0 };
    let call =
        caller.data_mut().with(|host, running, _| host.begin(running, import, found, args, to))?;
    Ok((call as i32) << 4 | STARTED)
}

/// Writes the result of a call that has ended.
fn write_result(
    store: StoreContextMut<'_, Outside>,
    call: u32,
    value: &wasmtime::component::Val,
) -> wasmtime::Result<()> {
    let call = &store.data().running.as_ref().unwrap().calls[&call];
    let (signature, to) = (call.signature.clone(), call.to);
    signature.store(&mut Guest::new(store), to, value)
}

/// The canonical ABI's own functions, for a session that has one task.
fn builtin(
    mut caller: Caller<'_, Outside>,
    name: &str,
    params: &[Val],
    results: &mut [Val],
) -> wasmtime::Result<()> {
    let word = |i: usize| params[i].unwrap_i32();
    let result = match name {
        "[context-get-0]" => caller.data().context,
        "[context-set-0]" => {
            caller.data_mut().context = word(0);
            return Ok(());
        }
        "[waitable-set-new]" => {
            let last = &mut caller.data_mut().last_set;
            *last += 1;
            *last
        }
        "[waitable-join]" => {
            let set = word(1) as u32;
            return caller.data_mut().with(|_, running, _| {
                running.calls.get_mut(&(word(0) as u32)).expect("the call is known").set = set;
                Ok(())
            });
        }
        "[subtask-cancel]" => {
            let call = word(0) as u32;
            let signal = caller.data().signal.clone();
            let count = caller.data().signals;
            let value = caller.data_mut().with(|host, running, _| {
                let import = running.calls[&call].import.clone();
                let ended = host.cancel(running, call, (&signal, count));
                ended.map_err(|e| failed(&import, e))
            })?;
            match value {
                Some(value) => {
                    write_result(caller.as_context_mut(), call, &value)?;
                    RETURNED
                }
                None => CANCELLED,
            }
        }
        "[subtask-drop]" => {
            return caller.data_mut().with(|_, running, _| {
                running.calls.remove(&(word(0) as u32));
                Ok(())
            });
        }
        // The set of a session's only task needs no other upkeep.
        "[waitable-set-drop]" | "[task-cancel]" => return Ok(()),
        _ => unreachable!("Abel uses no other functions"),
    };
    results[0] = Val::I32(result);
    Ok(())
}

/// Explains a failure in another component, unless it is an interrupt.
fn failed(import: &Import, error: wasmtime::Error) -> wasmtime::Error {
    if let Some(wasmtime::Trap::Interrupt) = error.downcast_ref() {
        return wasmtime::Trap::Interrupt.into();
    }
    let message = format!("the import `{}` failed: {}", import.name, error.root_cause());
    let notes = vec![format!("it belongs to `{}`, which will be started again", import.module)];
    ImportFailed { message, notes }.into()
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
        let mut config = Config::new();
        config.epoch_interruption(true);
        let engine = Engine::new(&config)?;
        let host = Host::new(&engine);
        let wit = Box::new(packages.clone());
        let signal = Arc::new(Signal::default());
        let outside = Outside {
            packages,
            host,
            running: None,
            memory: None,
            allocate: None,
            signal: signal.clone(),
            signals: 0,
            context: 0,
            last_set: 0,
        };
        let mut store = Store::new(&engine, outside);
        let ty = TableType::new(RefType::FUNCREF, 0, None)?;
        let table = Table::new(&mut store, ty, Ref::Func(None))?;
        let memory = Memory::new(&mut store, MemoryType::new(1, None)?)?;
        store.data_mut().memory = Some(memory);
        let (address, word) = runtime::INITIAL;
        memory.write(&mut store, address as usize, &word.to_le_bytes())?;
        let mut compiler = Compiler::new(loader, wit);
        let macros = MacroHost::new()?;
        let engines = vec![engine.clone(), macros.engine().clone()];
        let interrupter = Interrupter { engines, signal };
        compiler.macros = Box::new(macros);
        Ok(Self {
            compiler,
            store,
            table,
            memory,
            globals: HashMap::new(),
            resets: Vec::new(),
            tags: BTreeMap::new(),
            captures: HashMap::new(),
            imports: HashMap::new(),
            options,
            sites: Vec::new(),
            interrupter,
        })
    }

    pub fn interrupter(&self) -> Interrupter {
        self.interrupter.clone()
    }

    /// The components and host functions that the session can import. Those that are
    /// running are stopped.
    pub fn host(&mut self) -> &mut Host {
        let outside = self.store.data_mut();
        outside.running = None;
        &mut outside.host
    }

    /// Loads a file, and makes its namespace the current one.
    pub fn load_file(&mut self, name: &str, text: &str) -> Result<(), Error> {
        self.run(|compiler| compiler.load_file(name, text)).map(|_| ())
    }

    pub fn require(&mut self, namespace: &str) -> Result<(), Error> {
        self.run(|compiler| compiler.require(namespace)).map(|_| ())
    }

    pub fn eval(&mut self, form: &Form) -> Result<Evaluated, Error> {
        let (unit, value) = self.run(|compiler| compiler.eval(form))?;
        let state = self.compiler.state();
        let broken = (unit.broken.iter())
            .map(|id| {
                let def = state.def(*id);
                let diagnostics = def.broken.as_ref().unwrap().diagnostics.to_vec();
                (def.name.clone(), diagnostics)
            })
            .collect();
        let outcome = match (value, unit.defined) {
            (Some(value), _) => Outcome::Value(value),
            (None, Some(id)) => {
                let def = state.def(id);
                let ty = match def.kind() {
                    _ if def.is_macro() => "macro".to_owned(),
                    DefKind::Function { signature, .. } => signature.to_string(),
                    DefKind::Generic { generic, .. } | DefKind::Method { generic, .. } => {
                        generic.to_string()
                    }
                    DefKind::Value { ty, .. } => state.show_type(ty),
                    DefKind::Type(_) => "type".to_owned(),
                    DefKind::Protocol { .. } => "protocol".to_owned(),
                };
                Outcome::Defined(def.name.clone(), ty)
            }
            (None, None) if let Some(name) = unit.extended => {
                Outcome::Defined(name, "implementation".to_owned())
            }
            (None, None) => Outcome::Namespace(self.compiler.namespace().to_owned()),
        };
        Ok(Evaluated { outcome, broken })
    }

    /// The values of all definitions, in their flat form.
    fn roots(&mut self) -> Vec<(Type, Vec<u64>)> {
        let state = self.compiler.state();
        let mut roots = Vec::new();
        for (_, def) in state.defs().filter(|(_, def)| !def.is_released) {
            let DefKind::Value { ty, global, .. } = def.kind() else { continue };
            let count = Layouts::new(state).flat(ty).len();
            let parts: Option<Vec<_>> =
                (0..count).map(|i| self.globals.get(&global_name(*global, i)).copied()).collect();
            // A value that holds nothing has no globals.
            let Some(parts) = parts else { continue };
            roots.push((ty.clone(), parts));
        }
        let mut read = |parts: Vec<Global>| -> Vec<u64> {
            parts.iter().map(|global| bits(&global.get(&mut self.store))).collect()
        };
        roots.into_iter().map(|(ty, parts)| (ty, read(parts))).collect()
    }

    /// Checks that memory holds exactly what the session's definitions refer to.
    pub fn check_memory(&mut self) -> Result<(), String> {
        let roots = self.roots();
        let heap =
            Heap { state: self.compiler.state(), captures: &self.captures, tags: &self.tags };
        heap.check(self.memory.data(&self.store), &roots)
    }

    /// Bytes of memory that are set aside for values, whether in use or not.
    pub fn memory_used(&self) -> u32 {
        crate::value::number(self.memory.data(&self.store), runtime::END, 4) as u32
    }

    /// Whether some bytes are anywhere in memory, freed or not.
    pub fn memory_contains(&self, bytes: &[u8]) -> bool {
        self.memory.data(&self.store).windows(bytes.len()).any(|window| window == bytes)
    }

    /// Frees what code that trapped was working on, and stops replacing imports.
    pub(crate) fn repair_memory(&mut self) {
        for global in &self.resets {
            global.set(&mut self.store, Val::I32(0)).unwrap();
        }
        let state = self.compiler.state();
        for kind in state.replacements() {
            let DefKind::Value { ty, global, .. } = kind else { unreachable!() };
            for part in 0..Layouts::new(state).flat(ty).len() {
                if let Some(global) = self.globals.get(&global_name(*global, part)) {
                    global.set(&mut self.store, Val::I32(0)).unwrap();
                }
            }
        }
        let roots = self.roots();
        let heap =
            Heap { state: self.compiler.state(), captures: &self.captures, tags: &self.tags };
        heap.repair(self.memory.data_mut(&mut self.store), &roots);
    }

    /// Compiles a change and runs its code. If either fails, the change is undone.
    pub(crate) fn run(
        &mut self,
        change: impl FnOnce(&mut Compiler) -> Result<Unit, Vec<Diagnostic>>,
    ) -> Result<(Unit, Option<Value>), Error> {
        self.listen();
        let saved = self.compiler.save();
        let unit = change(&mut self.compiler).map_err(Error::Compile)?;
        let outside = self.store.data();
        // It may have been interrupted while it was compiled.
        let result = match outside.signal.count() > outside.signals {
            true => Err(wasmtime::Trap::Interrupt.into()),
            false => self.execute(&unit),
        };
        match result {
            Ok(value) => Ok((unit, value)),
            Err(error) => {
                let find =
                    |name: Option<&str>| Some(&self.sites.get(name?.parse::<usize>().ok()?)?[..]);
                let diagnostic =
                    explain(&error, self.compiler.state(), &self.compiler.sources, find);
                let undo = self.compiler.restore(saved, &unit);
                self.execute(&undo).expect("replacing functions runs no code");
                // Nobody waits any more for calls that are left. Usually there are none.
                let outside = self.store.data_mut();
                outside.running.take_if(|running| !running.calls.is_empty());
                self.repair_memory();
                Err(Error::Trap(diagnostic))
            }
        }
    }

    /// Forgets interrupts so far. Later ones stop what the session does.
    fn listen(&mut self) {
        let outside = self.store.data_mut();
        outside.signals = outside.signal.count();
    }

    fn execute(&mut self, unit: &Unit) -> wasmtime::Result<Option<Value>> {
        if unit.functions.is_empty()
            && unit.values.is_empty()
            && unit.replaced.is_empty()
            && unit.entry.is_none()
            && unit.last.is_none()
        {
            return Ok(None);
        }
        let name = self.sites.len().to_string();
        let state = self.compiler.state();
        let output = emit::session(state, unit, &name, self.compiler.slots(), self.options);
        self.compiler.reserve_slots(output.slots);
        self.sites.push(output.sites);
        self.tags.extend(output.tags);
        self.captures.extend(output.captures);
        let missing = u64::from(self.compiler.slots()).saturating_sub(self.table.size(&self.store));
        if missing > 0 {
            // Grow geometrically, since most evaluations add a slot.
            let extra = missing.max(self.table.size(&self.store)).max(64);
            self.table.grow(&mut self.store, extra, Ref::Func(None))?;
        }
        let module = Module::new(self.store.engine(), &output.wasm)?;
        let mut imports: Vec<Extern> = Vec::new();
        let mut saved = Vec::new();
        for import in module.imports() {
            if import.module() != SESSION {
                let lowered = import.name().strip_prefix("[async-lower]");
                let (suspends, name) = (lowered.is_some(), lowered.unwrap_or(import.name()));
                let (module, name) = (import.module().to_owned(), name.to_owned());
                let name = Import { module, name, suspends };
                let ty = import.ty().unwrap_func().clone();
                imports.push(self.import(name, ty)?.into());
                continue;
            }
            imports.push(match import.name() {
                TABLE => self.table.into(),
                MEMORY => self.memory.into(),
                name => {
                    let ty = import.ty().unwrap_global().content().clone();
                    let global = self.global(name, ty)?;
                    saved.push((global, global.get(&mut self.store)));
                    global.into()
                }
            });
        }
        self.store.set_epoch_deadline(1);
        let instance = Instance::new(&mut self.store, &module, &imports)?;
        for export in module.exports().filter(|e| e.name().starts_with(RESET)) {
            self.resets.extend(instance.get_global(&mut self.store, export.name()));
        }
        if let Err(error) = self.initialize(&instance, &output.old) {
            for (global, value) in saved {
                global.set(&mut self.store, value)?;
            }
            return Err(error);
        }
        if let Some(id) = unit.last {
            return Ok(Some(self.kept(id)));
        }
        let Some((ty, _)) = &unit.entry else { return Ok(None) };
        let eval = instance.get_func(&mut self.store, EVAL).unwrap();
        let finish = instance.get_func(&mut self.store, FINISH);
        let last = finish.unwrap_or(eval);
        let mut results = vec![Val::I32(0); last.ty(&self.store).results().len()];
        if finish.is_some() {
            self.start(&instance, eval)?;
        }
        last.call(&mut self.store, &[], &mut results)?;
        let memory = self.memory.data(&self.store);
        let value =
            Value::read(self.compiler.state(), self.compiler.namespace(), ty, &results, memory);
        if let Some(release) = instance.get_func(&mut self.store, RELEASE) {
            release.call(&mut self.store, &results, &mut [])?;
        }
        Ok(Some(value))
    }

    /// Computes the values that a module defines. `old` names the globals with those that
    /// it replaces, if it does this in steps.
    fn initialize(&mut self, instance: &Instance, old: &[String]) -> wasmtime::Result<()> {
        let old: Vec<_> = old.iter().map(|name| self.globals[name]).collect();
        let old: Vec<_> = old.iter().map(|global| global.get(&mut self.store)).collect();
        let mut step = 0;
        while let Some(first) = instance.get_func(&mut self.store, &format!("{INIT_ONE}{step}")) {
            match instance.get_func(&mut self.store, &format!("{KEEP_ONE}{step}")) {
                Some(keep) => {
                    self.start(instance, first)?;
                    keep.call(&mut self.store, &[], &mut [])?;
                }
                None => first.call(&mut self.store, &[], &mut [])?,
            }
            step += 1;
        }
        match instance.get_func(&mut self.store, INIT) {
            Some(init) => init.call(&mut self.store, &old, &mut []),
            None => Ok(()),
        }
    }

    /// Runs code that can wait until its result is ready.
    fn start(&mut self, instance: &Instance, start: Func) -> wasmtime::Result<()> {
        let mut code = [Val::I32(0)];
        start.call(&mut self.store, &[], &mut code)?;
        while let [Val::I32(waits)] = code
            && waits != DONE
        {
            let deliver = instance.get_func(&mut self.store, DELIVER).unwrap();
            let set = waits as u32 >> 4;
            let outside = self.store.data_mut();
            let (signal, count) = (outside.signal.clone(), outside.signals);
            let is_wanted = |_, call: &Call| call.set == set;
            let next = outside.with(|host, running, _| {
                let mut wanted = running.calls.values().filter(|call| is_wanted(0, call));
                let import = wanted.next().expect("it waits for a call").import.clone();
                match host.next_ended(running, is_wanted, (&signal, count)) {
                    Ok(Some((call, result))) => {
                        Ok(Some((call, result.map_err(|e| failed(&import, e))?)))
                    }
                    Ok(None) => Ok(None),
                    Err(e) => Err(failed(&import, e)),
                }
            })?;
            let Some((call, value)) = next else {
                // Let the code clean up. Another signal stops that too.
                self.listen();
                self.store.set_epoch_deadline(1);
                deliver.call(&mut self.store, &[EVENT_CANCELLED, 0].map(Val::I32), &mut code)?;
                return Err(wasmtime::Trap::Interrupt.into());
            };
            let value = value.expect("only the session cancels calls");
            write_result(self.store.as_context_mut(), call, &value)?;
            let event = [EVENT_SUBTASK, RETURNED].map(Val::I32);
            deliver.call(&mut self.store, &event, &mut code)?;
        }
        Ok(())
    }

    /// Reads a value from the globals that hold it.
    pub(crate) fn kept(&mut self, id: DefId) -> Value {
        let state = self.compiler.state();
        let DefKind::Value { ty, global, .. } = state.def(id).kind() else { unreachable!() };
        let count = Layouts::new(state).flat(ty).len();
        let parts: Vec<_> = (0..count).map(|i| self.globals[&global_name(*global, i)]).collect();
        let flat: Vec<_> = parts.iter().map(|part| part.get(&mut self.store)).collect();
        let memory = self.memory.data(&self.store);
        Value::read(state, self.compiler.namespace(), ty, &flat, memory)
    }

    /// The function that stands for an import in the session's modules.
    fn import(&mut self, import: Import, ty: FuncType) -> wasmtime::Result<Func> {
        if let Some(func) = self.imports.get(&import) {
            return Ok(*func);
        }
        if self.store.data().allocate.is_none() {
            let module = Module::new(self.store.engine(), emit::allocator())?;
            let imports: Vec<Extern> = module
                .imports()
                .map(|import| match import.name() {
                    TABLE => self.table.into(),
                    _ => self.memory.into(),
                })
                .collect();
            let instance = Instance::new(&mut self.store, &module, &imports)?;
            self.store.data_mut().allocate = instance.get_func(&mut self.store, REALLOC);
        }
        let name = import.clone();
        let func = Func::new(&mut self.store, ty.clone(), move |caller, params, results| {
            if import.module.ends_with("$root") && import.name.starts_with('[') {
                builtin(caller, &import.name, params, results)
            } else if import.suspends {
                results[0] = Val::I32(begin_import(caller, &import, params)?);
                Ok(())
            } else {
                call_import(caller, &import, &ty, params, results)
            }
        });
        self.imports.insert(name, func);
        Ok(func)
    }

    fn global(&mut self, name: &str, ty: ValType) -> wasmtime::Result<Global> {
        if let Some(global) = self.globals.get(name) {
            return Ok(*global);
        }
        let zero = Val::default_for_ty(&ty).unwrap();
        let global = Global::new(&mut self.store, GlobalType::new(ty, Mutability::Var), zero)?;
        self.globals.insert(name.to_owned(), global);
        Ok(global)
    }
}
