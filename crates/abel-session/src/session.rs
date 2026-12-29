use crate::heap::Heap;
use crate::trap::explain;
use crate::value::{Value, bits};
use abel_compiler::emit::{
    self, EVAL, INIT, MEMORY, Options, RELEASE, RESET, SESSION, Site, TABLE, global_name,
};
use abel_compiler::layout::Layouts;
use abel_compiler::{Compiler, DefKind, Exports, Loader, Type, Unit, runtime};
use abel_syntax::{Diagnostic, Form, Sources};
use std::collections::{BTreeMap, HashMap};
use std::fmt;
use wasmtime::{
    Config, Engine, Extern, Global, GlobalType, Instance, Memory, MemoryType, Module, Mutability,
    Ref, RefType, Store, Table, TableType, Val, ValType,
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
/// This store must never hold components: Wasmtime disables a store that has them
/// after any trap (see `prototypes/m0/FINDINGS.md`).
pub struct Session {
    pub compiler: Compiler,
    store: Store<()>,
    table: Table,
    memory: Memory,
    /// The parts of top-level values, by import name.
    globals: HashMap<String, Global>,
    /// Globals of modules that must be zero again after a trap.
    resets: Vec<Global>,
    tags: BTreeMap<u32, String>,
    captures: HashMap<u32, Vec<Type>>,
    options: Options,
    /// Where each module can trap, by module number.
    sites: Vec<Vec<Site>>,
}

impl Session {
    pub fn new(loader: Box<dyn Loader>, exports: Box<dyn Exports>) -> wasmtime::Result<Self> {
        Self::with_options(loader, exports, Options::default())
    }

    pub fn with_options(
        loader: Box<dyn Loader>,
        exports: Box<dyn Exports>,
        options: Options,
    ) -> wasmtime::Result<Self> {
        let mut config = Config::new();
        config.epoch_interruption(true);
        let engine = Engine::new(&config)?;
        let mut store = Store::new(&engine, ());
        let ty = TableType::new(RefType::FUNCREF, 0, None)?;
        let table = Table::new(&mut store, ty, Ref::Func(None))?;
        let memory = Memory::new(&mut store, MemoryType::new(1, None)?)?;
        let (address, word) = runtime::INITIAL;
        memory.write(&mut store, address as usize, &word.to_le_bytes())?;
        let mut compiler = Compiler::new(loader, exports);
        // An index of zero means that a function has nothing to drop.
        compiler.reserve_slots(1);
        Ok(Self {
            compiler,
            store,
            table,
            memory,
            globals: HashMap::new(),
            resets: Vec::new(),
            tags: BTreeMap::new(),
            captures: HashMap::new(),
            options,
            sites: Vec::new(),
        })
    }

    /// Incrementing this engine's epoch from another thread interrupts evaluation.
    pub fn engine(&self) -> &Engine {
        self.store.engine()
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
        // The definition itself comes first, then its dependents.
        let defined = unit.types.first().or(unit.values.first()).or(unit.functions.first());
        let is_ns = form.list().and_then(|items| items.first()?.name()) == Some("ns");
        let outcome = match (value, defined.filter(|_| !is_ns)) {
            (Some(value), _) => Outcome::Value(value),
            (None, Some(id)) => {
                let def = state.def(*id);
                let ty = match def.kind() {
                    DefKind::Function { signature, .. } => signature.to_string(),
                    DefKind::Value { ty, .. } => state.show_type(ty),
                    DefKind::Type(_) => "type".to_owned(),
                };
                Outcome::Defined(def.name.clone(), ty)
            }
            (None, None) => Outcome::Namespace(self.compiler.namespace().to_owned()),
        };
        Ok(Evaluated { outcome, broken })
    }

    /// The values of all definitions, in their flat form.
    fn roots(&mut self) -> Vec<(Type, Vec<u64>)> {
        let state = self.compiler.state();
        let mut roots = Vec::new();
        for (_, def) in state.defs() {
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

    /// Frees what code that trapped was working on.
    fn repair_memory(&mut self) {
        for global in &self.resets {
            global.set(&mut self.store, Val::I32(0)).unwrap();
        }
        let roots = self.roots();
        let heap =
            Heap { state: self.compiler.state(), captures: &self.captures, tags: &self.tags };
        heap.repair(self.memory.data_mut(&mut self.store), &roots);
    }

    /// Compiles a change and runs its code. If either fails, the change is undone.
    fn run(
        &mut self,
        change: impl FnOnce(&mut Compiler) -> Result<Unit, Vec<Diagnostic>>,
    ) -> Result<(Unit, Option<Value>), Error> {
        let saved = self.compiler.save();
        let unit = change(&mut self.compiler).map_err(Error::Compile)?;
        match self.execute(&unit) {
            Ok(value) => Ok((unit, value)),
            Err(error) => {
                let find =
                    |name: Option<&str>| Some(&self.sites.get(name?.parse::<usize>().ok()?)?[..]);
                let diagnostic = explain(&error, self.compiler.state(), find);
                let undo = self.compiler.restore(saved, &unit);
                self.execute(&undo).expect("replacing functions runs no code");
                self.repair_memory();
                Err(Error::Trap(diagnostic))
            }
        }
    }

    fn execute(&mut self, unit: &Unit) -> wasmtime::Result<Option<Value>> {
        if unit.functions.is_empty()
            && unit.values.is_empty()
            && unit.replaced.is_empty()
            && unit.entry.is_none()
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
            debug_assert_eq!(import.module(), SESSION);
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
        if let Some(init) = instance.get_func(&mut self.store, INIT)
            && let Err(error) = init.call(&mut self.store, &[], &mut [])
        {
            for (global, value) in saved {
                global.set(&mut self.store, value)?;
            }
            return Err(error);
        }
        let Some((ty, _)) = &unit.entry else { return Ok(None) };
        let eval = instance.get_func(&mut self.store, EVAL).unwrap();
        let mut results = vec![Val::I32(0); eval.ty(&self.store).results().len()];
        eval.call(&mut self.store, &[], &mut results)?;
        let memory = self.memory.data(&self.store);
        let value =
            Value::read(self.compiler.state(), self.compiler.namespace(), ty, &results, memory);
        if let Some(release) = instance.get_func(&mut self.store, RELEASE) {
            release.call(&mut self.store, &results, &mut [])?;
        }
        Ok(Some(value))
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
