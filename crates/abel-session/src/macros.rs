//! Runs macros while a program is compiled.
//!
//! Each use of a macro gets a store of its own, with no imports and with limits on work
//! and memory. The result therefore depends only on the macro and its arguments. Work is
//! counted in instructions, not in time, so the limit is the same on every computer.

use crate::prelude;
use crate::read::bits;
use crate::syntax::{Known, Problem, Reader, Tree};
use crate::trap::explain;
use abel_compiler::emit::{self, Output, REALLOC};
use abel_compiler::ir::Code;
use abel_compiler::{Con, DefId, Failure, Macros, State, Type};
use abel_syntax::{Diagnostic, Form, Sources, Span};
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::Arc;
use wasmtime::{
    Config, Engine, Instance, Memory, Module, Store, StoreLimits, StoreLimitsBuilder, Trap,
    TypedFunc, Val,
};

/// Instructions, roughly. Depending on what they do, this takes from a quarter of a second
/// to a few seconds.
const MAX_WORK: u64 = 4_000_000_000;
const MAX_MEMORY: usize = 256 << 20;
/// How many parts a result can have. A form has about ten.
const MAX_PARTS: usize = 10_000_000;

pub struct MacroHost {
    engine: Engine,
    compiled: RefCell<HashMap<DefId, Rc<Compiled>>>,
}

struct Compiled {
    /// What the module was made from.
    code: Vec<Arc<Code>>,
    output: Output,
    module: Module,
}

/// The memory of a macro while its arguments are written.
struct Writer<'a> {
    known: Known<'a, State>,
    store: &'a mut Store<StoreLimits>,
    memory: Memory,
    allocate: TypedFunc<(u32, u32, u32, u32), u32>,
}

impl MacroHost {
    pub fn new() -> wasmtime::Result<Self> {
        Ok(Self { engine: Engine::new(&Self::config())?, compiled: RefCell::default() })
    }

    pub(crate) fn config() -> Config {
        let mut config = Config::new();
        config.consume_fuel(true).epoch_interruption(true).cranelift_nan_canonicalization(true);
        config
    }

    /// Incrementing this engine's epoch from another thread stops a macro.
    pub fn engine(&self) -> &Engine {
        &self.engine
    }

    fn compile(&self, state: &State, id: DefId) -> wasmtime::Result<Rc<Compiled>> {
        let code = state.reachable_code(id);
        if let Some(compiled) = self.compiled.borrow().get(&id)
            && compiled.code.len() == code.len()
            && compiled.code.iter().zip(&code).all(|(old, new)| Arc::ptr_eq(old, new))
        {
            return Ok(compiled.clone());
        }
        let output = emit::macro_module(state, id);
        let module = prelude::module(&self.engine, &output.wasm)?;
        let compiled = Rc::new(Compiled { code, output, module });
        self.compiled.borrow_mut().insert(id, compiled.clone());
        Ok(compiled)
    }

    /// Runs a macro and reads what it returns.
    fn run(
        &self,
        state: &State,
        id: DefId,
        module: &Module,
        args: &Tree,
    ) -> wasmtime::Result<Result<Tree, Problem>> {
        let limits = StoreLimitsBuilder::new().memory_size(MAX_MEMORY).build();
        let mut store = Store::new(&self.engine, limits);
        store.limiter(|limits| limits);
        store.set_fuel(MAX_WORK)?;
        store.set_epoch_deadline(1);
        // A module that needs anything from outside can't start.
        let instance = Instance::new(&mut store, module, &[])?;
        if let Some(initialize) = instance.get_func(&mut store, "_initialize") {
            initialize.call(&mut store, &[], &mut [])?;
        }
        let memory = instance.get_memory(&mut store, emit::MEMORY).expect("it is exported");
        let allocate = instance.get_typed_func(&mut store, REALLOC)?;
        let signature = state.signature(id);
        let mut writer = Writer { known: Known::new(state), store: &mut store, memory, allocate };
        let (at, count) = writer.array(&signature.params[0], args)?;
        let function = instance.get_func(&mut store, emit::MACRO).expect("it is exported");
        let mut results = vec![Val::I32(0); function.ty(&store).results().len()];
        let args = [at, count].map(|word| Val::I32(word as i32));
        function.call(&mut store, &args, &mut results)?;
        let bits: Vec<_> = results.iter().map(bits).collect();
        let mut reader = Reader::new(state, memory.data(&store), MAX_PARTS);
        Ok(reader.flat(&signature.ret, &bits))
    }
}

impl Writer<'_> {
    fn allocate(&mut self, size: u32, align: u32) -> wasmtime::Result<u32> {
        self.allocate.call(&mut *self.store, (0, 0, align, size))
    }

    fn number(&mut self, at: u32, size: u32, value: u64) -> wasmtime::Result<()> {
        let bytes = &value.to_le_bytes()[..size as usize];
        Ok(self.memory.write(&mut *self.store, at as usize, bytes)?)
    }

    /// Writes the items of an array, returning where and how many.
    fn array(&mut self, ty: &Type, tree: &Tree) -> wasmtime::Result<(u32, u32)> {
        let (Type::Con(Con::Array, parts), Tree::Array(items)) = (ty, tree) else {
            unreachable!("the types decide this")
        };
        let layout = self.known.get(&parts[0]);
        let at = self.allocate(items.len() as u32 * layout.size, layout.align)?;
        for (i, item) in items.iter().enumerate() {
            self.store(&parts[0], at + i as u32 * layout.size, item)?;
        }
        Ok((at, items.len() as u32))
    }

    fn store(&mut self, ty: &Type, at: u32, tree: &Tree) -> wasmtime::Result<()> {
        let layout = self.known.get(ty);
        match tree {
            Tree::Number(value) => self.number(at, layout.size, *value),
            Tree::Text(text) => {
                let block = self.allocate(text.len() as u32, 1)?;
                self.memory.write(&mut *self.store, block as usize, text.as_bytes())?;
                self.number(at, 4, block.into())?;
                self.number(at + 4, 4, text.len() as u64)
            }
            Tree::Array(_) => {
                let (block, count) = self.array(ty, tree)?;
                self.number(at, 4, block.into())?;
                self.number(at + 4, 4, count.into())
            }
            Tree::Case(case, fields) => {
                let (cases, offsets) = layout.cases.as_ref().expect("the types decide this");
                self.number(at, cases.tag, *case as u64)?;
                for ((slot, offset), field) in
                    cases.cases[*case].iter().zip(&offsets[*case]).zip(fields)
                {
                    assert!(!slot.boxed, "syntax only contains itself through arrays");
                    self.store(&slot.ty, at + offset, field)?;
                }
                Ok(())
            }
        }
    }
}

/// Why a result isn't a form.
fn describe(problem: Problem) -> String {
    match problem {
        Problem::TooDeep => "makes code that is nested too deeply".to_owned(),
        Problem::TooLarge => "makes too much code".to_owned(),
        Problem::OddMap => "makes a map with a key that has no value".to_owned(),
        Problem::Duplicate(form) => format!("makes a map or set that has `{form}` twice"),
        Problem::Unreadable(text) => format!("makes {text:?}, which isn't a valid name or number"),
    }
}

impl Macros for MacroHost {
    fn expand(
        &self,
        state: &State,
        sources: &Sources,
        id: DefId,
        call: Span,
        args: &[Form],
    ) -> Result<Form, Failure> {
        let name = &state.def(id).name;
        let compiled = self.compile(state, id).map_err(|error| {
            Diagnostic::at(call, format!("the macro `{name}` can't run: {error:#}"), "")
        })?;
        let args = Tree::Array(args.iter().map(Tree::from_form).collect());
        let result = self.run(state, id, &compiled.module, &args).map_err(|error| {
            let trap = error.downcast_ref::<Trap>();
            let stopped = matches!(trap, Some(Trap::OutOfFuel | Trap::Interrupt));
            if let Some(Trap::OutOfFuel) = trap {
                let message = format!("the macro `{name}` doesn't finish");
                let diagnostic = Diagnostic::at(call, message, "")
                    .label(state.def(id).span, "defined here")
                    .note("it was stopped after about four billion instructions");
                return Failure { diagnostic, stopped };
            }
            let cause = explain(&error, state, sources, |_| Some(&compiled.output.sites));
            let message = format!("the macro `{name}` failed: {}", cause.message);
            let mut diagnostic = Diagnostic::at(call, message, "");
            diagnostic.labels.extend(cause.labels.into_iter().map(|mut label| {
                label.text = "this failed".to_owned();
                label
            }));
            diagnostic.notes = cause.notes;
            Failure { diagnostic, stopped }
        })?;
        // Only spans inside the call are the user's own source.
        let place = |tree: &Tree| {
            let is_inside = |span: &Span| {
                span.file == call.file && span.start >= call.start && span.end <= call.end
            };
            tree.span(sources).filter(is_inside).unwrap_or(call)
        };
        let failed = |problem| {
            let message = format!("the macro `{name}` {}", describe(problem));
            let label = "defined here";
            Diagnostic::at(call, message, "").label(state.def(id).span, label).into()
        };
        match result.as_ref().map_err(|problem| failed(problem.clone()))?.case() {
            (0, [form]) => form.form(&place).map_err(failed),
            (_, [error]) => {
                let [message, span] = error.case().1 else { unreachable!("it has two parts") };
                Err(Diagnostic::at(place(span), message.text(), "").into())
            }
            _ => unreachable!("a result has one part"),
        }
    }
}
