use crate::trap::explain;
use abel_compiler::emit::{self, EVAL, INIT, SESSION, Site, TABLE};
use abel_compiler::{Compiler, DefId, DefKind, Exports, Loader, Prim, Unit};
use abel_syntax::{Diagnostic, Form, Sources};
use std::collections::HashMap;
use std::fmt;
use wasmtime::{
    Config, Engine, Extern, Global, GlobalType, Instance, Module, Mutability, Ref, RefType, Store,
    Table, TableType, Val, ValType, component,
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

/// A scalar result.
#[derive(Clone, Copy, Debug)]
pub struct Value {
    pub ty: Prim,
    /// The value's bits, extended to 64. Zero for `unit`.
    bits: u64,
}

impl Value {
    pub const UNIT: Value = Value { ty: Prim::Unit, bits: 0 };

    fn new(ty: Prim, val: Option<Val>) -> Self {
        let bits = match val {
            None => 0,
            Some(Val::I32(v)) => v as u32 as u64,
            Some(Val::I64(v)) => v as u64,
            Some(Val::F32(v)) => v as u64,
            Some(Val::F64(v)) => v,
            Some(_) => unreachable!("not a scalar"),
        };
        Self { ty, bits }
    }
}

impl From<&component::Val> for Value {
    /// Converts a component's scalar result.
    fn from(val: &component::Val) -> Self {
        use component::Val as V;
        let (ty, bits) = match *val {
            V::Bool(v) => (Prim::Bool, v as u64),
            V::Char(v) => (Prim::Char, v as u64),
            V::S8(v) => (Prim::S8, v as i32 as u32 as u64),
            V::S16(v) => (Prim::S16, v as i32 as u32 as u64),
            V::S32(v) => (Prim::S32, v as u32 as u64),
            V::S64(v) => (Prim::S64, v as u64),
            V::U8(v) => (Prim::U8, v as u64),
            V::U16(v) => (Prim::U16, v as u64),
            V::U32(v) => (Prim::U32, v as u64),
            V::U64(v) => (Prim::U64, v),
            V::Float32(v) => (Prim::F32, v.to_bits() as u64),
            V::Float64(v) => (Prim::F64, v.to_bits()),
            _ => unreachable!("not a scalar"),
        };
        Self { ty, bits }
    }
}

/// Writes the value as Abel reads it, without its type.
impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let float = |f: &mut fmt::Formatter<'_>, value: f64, text: String| match value {
            v if v.is_nan() => f.write_str("##NaN"),
            f64::INFINITY => f.write_str("##Inf"),
            f64::NEG_INFINITY => f.write_str("##-Inf"),
            _ => f.write_str(&text),
        };
        match self.ty {
            Prim::Unit => f.write_str("()"),
            Prim::Bool => write!(f, "{}", self.bits != 0),
            Prim::Char => {
                let c = char::from_u32(self.bits as u32).unwrap();
                let span =
                    abel_syntax::Span { file: Sources::default().add("", ""), start: 0, end: 0 };
                write!(f, "{}", Form::new(abel_syntax::Kind::Char(c), span))
            }
            Prim::S8 | Prim::S16 | Prim::S32 => write!(f, "{}", self.bits as u32 as i32),
            Prim::S64 => write!(f, "{}", self.bits as i64),
            Prim::U8 | Prim::U16 | Prim::U32 | Prim::U64 => write!(f, "{}", self.bits),
            Prim::F32 => {
                let value = f32::from_bits(self.bits as u32);
                float(f, value.into(), format!("{value:?}"))
            }
            Prim::F64 => {
                let value = f64::from_bits(self.bits);
                float(f, value, format!("{value:?}"))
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
            Outcome::Value(value) => write!(f, "{value} : {}", value.ty),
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
    globals: HashMap<u32, Global>,
    /// Where each module can trap, by module number.
    sites: Vec<Vec<Site>>,
}

impl Session {
    pub fn new(loader: Box<dyn Loader>, exports: Box<dyn Exports>) -> wasmtime::Result<Self> {
        let mut config = Config::new();
        config.epoch_interruption(true);
        let engine = Engine::new(&config)?;
        let mut store = Store::new(&engine, ());
        let ty = TableType::new(RefType::FUNCREF, 0, None)?;
        let table = Table::new(&mut store, ty, Ref::Func(None))?;
        let compiler = Compiler::new(loader, exports);
        Ok(Self { compiler, store, table, globals: HashMap::new(), sites: Vec::new() })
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
        let defined = unit.values.first().or(unit.functions.first());
        let is_ns = form.list().and_then(|items| items.first()?.name()) == Some("ns");
        let outcome = match (value, defined.filter(|_| !is_ns)) {
            (Some(value), _) => Outcome::Value(value),
            (None, Some(id)) => Outcome::Defined(state.def(*id).name.clone(), self.type_of(*id)),
            (None, None) => Outcome::Namespace(self.compiler.namespace().to_owned()),
        };
        Ok(Evaluated { outcome, broken })
    }

    fn type_of(&self, id: DefId) -> String {
        match self.compiler.state().def(id).kind() {
            DefKind::Function { signature, .. } => signature.to_string(),
            DefKind::Value { ty, .. } => ty.to_string(),
        }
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
                Err(Error::Trap(diagnostic))
            }
        }
    }

    fn execute(&mut self, unit: &Unit) -> wasmtime::Result<Option<Value>> {
        if unit.functions.is_empty() && unit.values.is_empty() && unit.entry.is_none() {
            return Ok(None);
        }
        let output = emit::session(self.compiler.state(), unit, &self.sites.len().to_string());
        self.sites.push(output.sites);
        let missing = u64::from(self.compiler.slots()).saturating_sub(self.table.size(&self.store));
        if missing > 0 {
            // Grow geometrically, since most evaluations add a slot.
            let extra = missing.max(self.table.size(&self.store)).max(64);
            self.table.grow(&mut self.store, extra, Ref::Func(None))?;
        }
        let module = Module::new(self.store.engine(), &output.wasm)?;
        let mut imports: Vec<Extern> = Vec::new();
        for import in module.imports() {
            debug_assert_eq!(import.module(), SESSION);
            imports.push(match import.name() {
                TABLE => self.table.into(),
                name => {
                    let id = name.strip_prefix("global-").unwrap().parse()?;
                    let ty = import.ty().unwrap_global().content().clone();
                    self.global(id, ty)?.into()
                }
            });
        }
        self.store.set_epoch_deadline(1);
        let instance = Instance::new(&mut self.store, &module, &imports)?;
        if let Some(init) = instance.get_func(&mut self.store, INIT) {
            init.call(&mut self.store, &[], &mut [])?;
        }
        let Some((ty, _)) = &unit.entry else { return Ok(None) };
        let eval = instance.get_func(&mut self.store, EVAL).unwrap();
        let mut results = vec![Val::I32(0); eval.ty(&self.store).results().len()];
        eval.call(&mut self.store, &[], &mut results)?;
        Ok(Some(Value::new(ty.prim(), results.pop())))
    }

    fn global(&mut self, id: u32, ty: ValType) -> wasmtime::Result<Global> {
        if let Some(global) = self.globals.get(&id) {
            return Ok(*global);
        }
        let zero = Val::default_for_ty(&ty).unwrap();
        let global = Global::new(&mut self.store, GlobalType::new(ty, Mutability::Var), zero)?;
        self.globals.insert(id, global);
        Ok(global)
    }
}
