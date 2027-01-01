//! A session that can be copied to another store. It applies the patches of the real compiler, but
//! has no imports, and can't go on after a trap. Instead, it goes back to an image.

use abel_compiler::emit::{
    EVAL, FINISH, Holder, INIT, INIT_ONE, KEEP_ONE, MEMORY, Options, RELEASE, SESSION, TABLE,
    global_name,
};
use abel_compiler::patch::{Patch, Run, TypeTable, flat_count};
use abel_compiler::runtime::{self, layout::state};
use abel_compiler::{Compiler, NoLoader, Type, Unit};
use abel_session::{MacroHost, Value, heap::Heap};
use abel_syntax::{Diagnostic, read_one};
use abel_wit::Packages;
use std::collections::{BTreeMap, HashMap};
use std::sync::Arc;
use wasm_encoder::reencode::{Reencode, utils};
use wasm_encoder::{ExportKind, ExportSection};
use wasmtime::{
    Engine, Extern, Func, Global, GlobalType, Instance, Memory, MemoryType, Module, Mutability,
    Ref, RefType, Result, Store, Table, TableType, Val, ValType, format_err,
};

/// How the exports start that `expose` adds.
const PRIVATE: &str = "private-";

/// Exports all globals of a module that it doesn't share. R5 lets the emitter do this.
pub fn expose(wasm: &[u8]) -> Vec<u8> {
    struct Exposing {
        shared: u32,
        own: u32,
    }
    impl Reencode for Exposing {
        type Error = std::convert::Infallible;

        fn parse_export_section(
            &mut self,
            exports: &mut ExportSection,
            section: wasmparser::ExportSectionReader<'_>,
        ) -> std::result::Result<(), wasm_encoder::reencode::Error<Self::Error>> {
            utils::parse_export_section(self, exports, section)?;
            for index in 0..self.own {
                exports.export(
                    &format!("{PRIVATE}{index}"),
                    ExportKind::Global,
                    self.shared + index,
                );
            }
            Ok(())
        }
    }
    let (mut shared, mut own) = (0, 0);
    for payload in wasmparser::Parser::new(0).parse_all(wasm) {
        match payload.unwrap() {
            wasmparser::Payload::ImportSection(imports) => {
                let is_global =
                    |ty: &wasmparser::TypeRef| matches!(ty, wasmparser::TypeRef::Global(_));
                let all = imports.into_imports().map(|import| import.unwrap());
                shared = all.filter(|import| is_global(&import.ty)).count() as u32;
            }
            wasmparser::Payload::GlobalSection(globals) => own = globals.count(),
            _ => {}
        }
    }
    let mut module = wasm_encoder::Module::new();
    let parser = wasmparser::Parser::new(0);
    Exposing { shared, own }.parse_core_module(&mut module, parser, wasm).unwrap();
    module.finish()
}

/// What the patches so far said that isn't in the store.
#[derive(Clone, Default)]
struct Known {
    /// The patches that were applied, whose details can be had again.
    patches: Vec<Arc<Patch>>,
    /// The modules in the order in which they filled the table.
    modules: Vec<Module>,
    /// The types of definitions' values by their globals.
    values: BTreeMap<u32, Type>,
}

/// A session at some time.
#[derive(Clone)]
pub struct Image {
    known: Known,
    /// Up to the end of what was handed out.
    memory: Vec<u8>,
    globals: Vec<(String, Val)>,
    /// For each module, those that it doesn't share.
    privates: Vec<Vec<Val>>,
    table: u64,
    context: i32,
}

impl Image {
    pub fn bytes(&self) -> usize {
        self.memory.len()
    }

    pub fn modules(&self) -> usize {
        self.privates.len()
    }
}

pub struct Runtime {
    store: Store<i32>,
    table: Table,
    memory: Memory,
    globals: HashMap<String, Global>,
    instances: Vec<Instance>,
    known: Known,
    types: TypeTable,
    tags: BTreeMap<u32, String>,
    holders: HashMap<u32, Holder>,
}

impl Runtime {
    pub fn new(engine: &Engine) -> Result<Self> {
        let mut runtime = Self::empty(engine)?;
        let (address, word) = runtime::INITIAL;
        runtime.memory.write(&mut runtime.store, address as usize, &word.to_le_bytes())?;
        Ok(runtime)
    }

    fn empty(engine: &Engine) -> Result<Self> {
        let mut store = Store::new(engine, 0);
        let ty = TableType::new(RefType::FUNCREF, 0, None)?;
        let table = Table::new(&mut store, ty, Ref::Func(None))?;
        let memory = Memory::new(&mut store, MemoryType::new(1, None)?)?;
        Ok(Self {
            store,
            table,
            memory,
            globals: HashMap::new(),
            instances: Vec::new(),
            known: Known::default(),
            types: TypeTable::default(),
            tags: BTreeMap::new(),
            holders: HashMap::new(),
        })
    }

    /// The globals that `expose` exported, in order.
    fn privates(&mut self, instance: usize) -> Vec<Global> {
        let instance = self.instances[instance];
        let all =
            (0..).map(|index| instance.get_global(&mut self.store, &format!("{PRIVATE}{index}")));
        all.map_while(|global| global).collect()
    }

    pub fn image(&mut self) -> Image {
        let memory = self.memory.data(&self.store);
        let end = u32::from_le_bytes(memory[state::END as usize..][..4].try_into().unwrap());
        let memory = memory[..end as usize].to_vec();
        let globals = self.globals.clone().into_iter();
        let globals = globals.map(|(name, global)| (name, global.get(&mut self.store))).collect();
        let mut privates = Vec::new();
        for index in 0..self.instances.len() {
            let all = self.privates(index).into_iter();
            privates.push(all.map(|global| global.get(&mut self.store)).collect());
        }
        let (table, context) = (self.table.size(&self.store), *self.store.data());
        Image { known: self.known.clone(), memory, globals, privates, table, context }
    }

    /// Makes another session that goes on from an image. No code of it runs.
    pub fn restore(engine: &Engine, image: &Image) -> Result<Self> {
        let mut new = Self::empty(engine)?;
        *new.store.data_mut() = image.context;
        new.table.grow(&mut new.store, image.table, Ref::Func(None))?;
        for (name, value) in &image.globals {
            let global = new.global(name, value.ty(&new.store)?)?;
            global.set(&mut new.store, *value)?;
        }
        for (module, privates) in image.known.modules.iter().zip(&image.privates) {
            new.instantiate(module)?;
            let globals = new.privates(new.instances.len() - 1);
            assert_eq!(globals.len(), privates.len());
            for (global, value) in globals.into_iter().zip(privates) {
                global.set(&mut new.store, *value)?;
            }
        }
        for patch in &image.known.patches {
            new.learn(patch);
        }
        new.known = image.known.clone();
        let missing = image.memory.len().saturating_sub(new.memory.data_size(&new.store));
        new.memory.grow(&mut new.store, missing.div_ceil(1 << 16) as u64)?;
        new.memory.write(&mut new.store, 0, &image.memory)?;
        Ok(new)
    }

    fn learn(&mut self, patch: &Patch) {
        self.types.add(&patch.types);
        self.tags.extend(patch.details.tags.clone());
        self.holders.extend(patch.details.holders.clone());
    }

    fn global(&mut self, name: &str, ty: ValType) -> Result<Global> {
        if let Some(global) = self.globals.get(name) {
            return Ok(*global);
        }
        let zero = Val::default_for_ty(&ty).unwrap();
        let global = Global::new(&mut self.store, GlobalType::new(ty, Mutability::Var), zero)?;
        self.globals.insert(name.to_owned(), global);
        Ok(global)
    }

    fn instantiate(&mut self, module: &Module) -> Result<Instance> {
        let mut imports: Vec<Extern> = Vec::new();
        for import in module.imports() {
            imports.push(match (import.module(), import.name()) {
                (SESSION, TABLE) => self.table.into(),
                (SESSION, MEMORY) => self.memory.into(),
                (SESSION, name) => {
                    let ty = import.ty().unwrap_global().content().clone();
                    self.global(name, ty)?.into()
                }
                (_, name) => {
                    let (name, ty) = (name.to_owned(), import.ty().unwrap_func().clone());
                    Func::new(&mut self.store, ty, move |mut caller, params, results| {
                        match &*name {
                            "[context-get-0]" => results[0] = Val::I32(*caller.data()),
                            "[context-set-0]" => *caller.data_mut() = params[0].unwrap_i32(),
                            "[waitable-set-new]" => results[0] = Val::I32(1),
                            "[waitable-set-drop]" | "[task-cancel]" => {}
                            _ => return Err(format_err!("the prototype has no `{name}`")),
                        }
                        Ok(())
                    })
                    .into()
                }
            });
        }
        let instance = Instance::new(&mut self.store, module, &imports)?;
        self.instances.push(instance);
        Ok(instance)
    }

    /// Applies a patch. After a failure, this can't be used any more.
    pub fn apply(&mut self, patch: &Patch) -> Result<Option<(Type, Vec<Val>)>> {
        assert!(patch.library.is_empty(), "the library wasn't compiled in advance");
        self.learn(patch);
        self.known.patches.push(Arc::new(patch.clone()));
        let missing = u64::from(patch.table).saturating_sub(self.table.size(&self.store));
        self.table.grow(&mut self.store, missing, Ref::Func(None))?;
        if patch.wasm.is_empty() {
            return Ok(None);
        }
        let module = Module::new(self.store.engine(), expose(&patch.wasm))?;
        let instance = self.instantiate(&module)?;
        self.known.modules.push(module);
        let old: Vec<_> = patch.old.iter().map(|name| self.globals[name]).collect();
        let old: Vec<_> = old.iter().map(|global| global.get(&mut self.store)).collect();
        let call = |runtime: &mut Self, name: &str, args: &[Val]| -> Result<Vec<Val>> {
            let Some(func) = instance.get_func(&mut runtime.store, name) else {
                return Ok(Vec::new());
            };
            let mut results = vec![Val::I32(0); func.ty(&runtime.store).results().len()];
            func.call(&mut runtime.store, args, &mut results)?;
            Ok(results)
        };
        // Nothing comes from outside, so code that waits would wait forever.
        let run = |runtime: &mut Self, name: &str| match call(runtime, name, &[])?[..] {
            [Val::I32(1)] => Ok(()),
            _ => Err(format_err!("the prototype can't wait")),
        };
        for step in 0..patch.steps.len() {
            let (first, keep) = (format!("{INIT_ONE}{step}"), format!("{KEEP_ONE}{step}"));
            match instance.get_func(&mut self.store, &keep) {
                Some(_) => {
                    run(self, &first)?;
                    call(self, &keep, &[])?;
                }
                None => drop(call(self, &first, &[])?),
            }
        }
        let drops = !patch.steps.is_empty() || !old.is_empty();
        if !drops {
            call(self, INIT, &[])?;
        }
        for (global, _) in &patch.replaced {
            self.known.values.remove(global);
        }
        self.known.values.extend(patch.values.iter().map(|value| (value.global, value.ty.clone())));
        let value = match &patch.run {
            Run::Nothing => None,
            Run::Value(global, ty) => Some((ty.clone(), self.value(*global, ty))),
            Run::Expression(ty) => {
                let results = match instance.get_func(&mut self.store, FINISH) {
                    Some(_) => {
                        run(self, EVAL)?;
                        call(self, FINISH, &[])?
                    }
                    None => call(self, EVAL, &[])?,
                };
                // The caller reads it and then calls `release`.
                Some((ty.clone(), results))
            }
        };
        if drops {
            call(self, INIT, &old)?;
        }
        Ok(value)
    }

    /// Drops what the last patch returned.
    pub fn release(&mut self, results: &[Val]) -> Result<()> {
        let last = *self.instances.last().unwrap();
        match last.get_func(&mut self.store, RELEASE) {
            Some(release) => release.call(&mut self.store, results, &mut []),
            None => Ok(()),
        }
    }

    fn value(&mut self, global: u32, ty: &Type) -> Vec<Val> {
        let parts =
            (0..flat_count(&self.types, ty)).map(|part| self.globals[&global_name(global, part)]);
        let parts: Vec<_> = parts.collect();
        parts.iter().map(|part| part.get(&mut self.store)).collect()
    }

    pub fn memory(&self) -> &[u8] {
        self.memory.data(&self.store)
    }

    /// How many string literals with `hello` are in memory.
    pub fn literals(&self) -> usize {
        let blocks = runtime::blocks(self.memory(), state::START).unwrap();
        let is_it = |address: u32| self.memory()[address as usize..].starts_with(b"hello");
        blocks.iter().filter(|block| block.is_permanent() && is_it(block.address)).count()
    }

    /// Checks that memory holds exactly what definitions refer to.
    pub fn check(&mut self) -> std::result::Result<(), String> {
        let bits = |value: &Val| match value {
            Val::I32(bits) => u64::from(*bits as u32),
            Val::I64(bits) => *bits as u64,
            Val::F32(bits) => u64::from(*bits),
            Val::F64(bits) => *bits,
            _ => unreachable!("values are numbers"),
        };
        let values = self.known.values.clone();
        let roots: Vec<_> = (values.into_iter())
            .map(|(global, ty)| {
                let flat = self.value(global, &ty).iter().map(bits).collect();
                (ty, flat)
            })
            .collect();
        let heap = Heap { types: &self.types, holders: &self.holders, tags: &self.tags };
        let tasks = Some(*self.store.data() as u32).filter(|root| *root != 0);
        heap.check(self.memory.data(&self.store), &roots, tasks).map(|_| ())
    }
}

/// A compiler with its runtime. Copies of that can be given the same patches.
pub struct Session {
    pub compiler: Compiler,
    pub engine: Engine,
    pub runtime: Runtime,
}

/// Why a form didn't work.
#[derive(Debug)]
pub enum Failure {
    Compile(Vec<Diagnostic>),
    Trap(wasmtime::Error),
}

impl Session {
    pub fn new(options: Options) -> Self {
        let engine = Engine::default();
        let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(Packages::default()));
        compiler.macros = Box::new(MacroHost::new().unwrap());
        compiler.options = options;
        compiler.keep_last = true;
        compiler.forget_modules();
        Self { compiler, runtime: Runtime::new(&engine).unwrap(), engine }
    }

    /// Evaluates a form in this session's runtime and then in `others`, which must be at the same
    /// point. Returns the printed results. If it fails, all go back to an image from before it.
    pub fn eval(
        &mut self,
        text: &str,
        others: &mut [Runtime],
    ) -> std::result::Result<Vec<String>, Failure> {
        let file = self.compiler.sources.add("test", text);
        let form = read_one(file, text, 0).unwrap().unwrap().0;
        let image = self.runtime.image();
        let change =
            |compiler: &mut Compiler| -> std::result::Result<Unit, _> { compiler.eval(&form) };
        let pending = self.compiler.prepare(change).map_err(Failure::Compile)?;
        let (state, namespace) = (self.compiler.state(), self.compiler.namespace());
        let run = |runtime: &mut Runtime| -> Result<String> {
            let Some((ty, results)) = runtime.apply(&pending.patch)? else {
                return Ok(String::new());
            };
            let value = Value::read(state, namespace, &ty, &results, runtime.memory());
            if matches!(pending.patch.run, Run::Expression(_)) {
                runtime.release(&results)?;
            }
            Ok(format!("{value} : {ty}"))
        };
        let all = others.iter_mut().chain([&mut self.runtime]);
        let printed = match all.map(run).collect::<Result<Vec<_>>>() {
            Ok(printed) => printed,
            Err(error) => {
                self.compiler.abort(pending, &[]);
                for runtime in others.iter_mut().chain([&mut self.runtime]) {
                    *runtime = Runtime::restore(&self.engine, &image).unwrap();
                }
                return Err(Failure::Trap(error));
            }
        };
        self.compiler.commit(pending);
        Ok(printed)
    }
}
