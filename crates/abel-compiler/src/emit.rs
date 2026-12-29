//! Turns typed code into core WebAssembly modules.
//!
//! A component's module calls functions directly and keeps values in its own globals.
//! A session's module calls every definition through the shared table, so that a
//! definition can be replaced, and imports globals that outlive the module.
//!
//! Small integers are kept in an `i32`, sign- or zero-extended to match their type.

use crate::ir::{Callee, Code, Expr, ExprKind, LoopId};
use crate::op::Op;
use crate::runtime::{self, Runtime};
use crate::state::{DefKind, State};
use crate::types::{Prim, Signature, Type};
use crate::{DefId, LocalId, Unit};
use abel_syntax::Span;
use std::collections::{BTreeSet, HashMap};
use std::sync::Arc;
use wasm_encoder::{
    BlockType, CodeSection, ConstExpr, ElementSection, Elements, EntityType, ExportKind,
    ExportSection, Function, FunctionSection, GlobalSection, GlobalType, ImportSection,
    Instruction as I, Module, NameMap, NameSection, RefType, TableType, TypeSection, ValType,
};

/// Why code emitted by the compiler traps.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Trap {
    Overflow,
    DivideByZero,
    /// A conversion whose result doesn't fit.
    Conversion(Prim),
    ShiftAmount,
    /// The function no longer type-checks.
    Broken(DefId),
}

/// An instruction that can trap, and the source it came from.
#[derive(Clone, Copy, Debug)]
pub struct Site {
    pub function: u32,
    /// The first and last instruction that the trap can be attributed to, in bytes from
    /// the start of the function's body. An engine may blame the branch that leads to
    /// the trap.
    pub offsets: (u32, u32),
    pub span: Span,
    pub trap: Trap,
}

#[derive(Debug, Default)]
pub struct Output {
    pub wasm: Vec<u8>,
    pub sites: Vec<Site>,
}

/// How a value of a type is held in locals and on the stack. `unit` isn't.
pub fn repr(ty: &Type) -> Option<ValType> {
    match ty {
        Type::Prim(prim) => val_type(*prim),
        Type::Con(..) => Some(ValType::I32),
    }
}

fn val_type(prim: Prim) -> Option<ValType> {
    Some(match prim {
        Prim::S64 | Prim::U64 => ValType::I64,
        Prim::F32 => ValType::F32,
        Prim::F64 => ValType::F64,
        Prim::Unit => return None,
        _ => ValType::I32,
    })
}

/// The export of a session module that initializes values.
pub const INIT: &str = "init";
/// The export of a session module that evaluates an expression.
pub const EVAL: &str = "eval";
/// The module name of a session's shared table and globals.
pub const SESSION: &str = "session";
pub const TABLE: &str = "table";

/// The import name of a session global.
pub fn global_name(global: u32) -> String {
    format!("global-{global}")
}

/// Emits a module that exports `exports` and contains only what they use.
pub fn component(state: &State, exports: &[(String, DefId)]) -> Output {
    let mut emitter = Emitter::new(state, false);
    let exports: Vec<_> = exports
        .iter()
        .map(|(name, id)| (name.clone(), emitter.function(Key::Def(*id, 0))))
        .collect();
    emitter.finish(exports, &[], &[])
}

/// Emits a module that applies one evaluation to a session. Its name appears in
/// backtraces.
pub fn session(state: &State, unit: &Unit, name: &str) -> Output {
    let mut emitter = Emitter::new(state, true);
    emitter.name = name.to_owned();
    let mut slots = Vec::new();
    // A function can be listed twice if it was compiled and then broke.
    for id in unit.functions.iter().copied().collect::<BTreeSet<_>>() {
        let Some(DefKind::Function { slot, .. }) = &state.def(id).kind else { continue };
        let key = match state.def(id).broken {
            Some(_) => Key::Broken(id),
            None => Key::Def(id, 0),
        };
        slots.push((*slot, emitter.function(key)));
    }
    let mut exports = Vec::new();
    if let Some((_, code)) = &unit.entry {
        emitter.entry = Some(code.clone());
        exports.push((EVAL.to_owned(), emitter.function(Key::Entry(0))));
    }
    emitter.finish(exports, &slots, &unit.values)
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Key {
    /// A definition's code, and an index into its functions.
    Def(DefId, usize),
    Broken(DefId),
    /// The expression being evaluated.
    Entry(usize),
    Init,
    /// Whether `a * b`, whose low bits are `r`, overflowed.
    MulOverflows {
        signed: bool,
    },
    /// A function of the memory runtime.
    Runtime(Runtime),
}

struct Emitter<'a> {
    state: &'a State,
    session: bool,
    name: String,
    entry: Option<Arc<Code>>,
    types: Vec<(Vec<ValType>, Vec<ValType>)>,
    functions: Vec<Key>,
    index: HashMap<Key, u32>,
    /// Values in use, with their global index.
    globals: Vec<DefId>,
}

/// A function body under construction.
struct Body {
    /// Definition the code came from, or `None` for the entry.
    owner: Option<DefId>,
    params: u32,
    locals: Vec<ValType>,
    free: Vec<(ValType, u32)>,
    names: HashMap<LocalId, u32>,
    instructions: Vec<I<'static>>,
    sites: Vec<(usize, Span, Trap)>,
    /// Blocks around the current instruction.
    depth: u32,
    loops: HashMap<LoopId, u32>,
}

/// The unchecked result of an operation, and what is needed to check it.
struct Raw {
    result: u32,
    /// Operands of a 64-bit operation.
    operands: Option<(u32, u32)>,
    ty: ValType,
}

impl<'a> Emitter<'a> {
    fn new(state: &'a State, session: bool) -> Self {
        Self {
            state,
            session,
            name: String::new(),
            entry: None,
            types: Vec::new(),
            functions: Vec::new(),
            index: HashMap::new(),
            globals: Vec::new(),
        }
    }

    /// The index of a function, adding it to the module if it is new.
    fn function(&mut self, key: Key) -> u32 {
        *self.index.entry(key).or_insert_with(|| {
            self.functions.push(key);
            self.functions.len() as u32 - 1
        })
    }

    fn type_index(&mut self, params: Vec<ValType>, results: Vec<ValType>) -> u32 {
        let ty = (params, results);
        let found = self.types.iter().position(|t| *t == ty).unwrap_or_else(|| {
            self.types.push(ty);
            self.types.len() - 1
        });
        found as u32
    }

    fn signature_index(&mut self, signature: &Signature) -> u32 {
        let params = signature.params.iter().filter_map(repr).collect();
        self.type_index(params, repr(&signature.ret).into_iter().collect())
    }

    fn global(&mut self, id: DefId) -> u32 {
        let found = self.globals.iter().position(|g| *g == id).unwrap_or_else(|| {
            self.globals.push(id);
            self.globals.len() - 1
        });
        found as u32
    }

    fn code(&self, id: DefId) -> &'a Arc<Code> {
        match self.state.def(id).kind.as_ref().unwrap() {
            DefKind::Function { code, .. } | DefKind::Value { code, .. } => code,
        }
    }

    /// The initial value of a global that needs no code to initialize.
    fn constant(&self, id: DefId) -> Option<ConstExpr> {
        let body = &self.code(id).functions[0].body;
        constant(body)
    }

    fn finish(
        mut self,
        mut exports: Vec<(String, u32)>,
        slots: &[(u32, u32)],
        values: &[DefId],
    ) -> Output {
        for id in values {
            self.global(*id);
        }
        let mut bodies: Vec<(u32, Body)> = Vec::new();
        let mut seen_globals = 0;
        // Compiling a function can add others, and so can initializing a value.
        loop {
            while bodies.len() < self.functions.len() {
                let key = self.functions[bodies.len()];
                let body = self.body(key);
                bodies.push(body);
            }
            if self.session || seen_globals == self.globals.len() {
                break;
            }
            let id = self.globals[seen_globals];
            seen_globals += 1;
            if repr(self.type_of(id)).is_some() && self.constant(id).is_none() {
                self.function(Key::Def(id, 0));
            }
        }
        let mut init: Vec<DefId> = match self.session {
            true => values.to_vec(),
            false => {
                self.globals.iter().copied().filter(|id| self.constant(*id).is_none()).collect()
            }
        };
        init.retain(|id| repr(self.type_of(*id)).is_some());
        init.sort_by_key(|id| match self.state.def(*id).kind {
            Some(DefKind::Value { order, .. }) => order,
            _ => unreachable!(),
        });
        if !init.is_empty() {
            let index = self.function(Key::Init);
            let ty = self.type_index(Vec::new(), Vec::new());
            let mut body = Body::new(None);
            for id in init {
                let function = self.function(Key::Def(id, 0));
                body.push(I::Call(function));
                body.push(I::GlobalSet(self.global(id)));
            }
            bodies.push((ty, body));
            // In a session, the initializers themselves are compiled only now.
            while bodies.len() < self.functions.len() {
                let key = self.functions[bodies.len()];
                let body = self.body(key);
                bodies.push(body);
            }
            exports.push((if self.session { INIT } else { "_initialize" }.to_owned(), index));
        }
        self.assemble(bodies, exports, slots)
    }

    fn type_of(&self, id: DefId) -> &'a Type {
        self.state.value_type(id)
    }

    fn assemble(
        self,
        bodies: Vec<(u32, Body)>,
        exports: Vec<(String, u32)>,
        slots: &[(u32, u32)],
    ) -> Output {
        let mut module = Module::new();
        let mut types = TypeSection::new();
        for (params, results) in &self.types {
            types.ty().function(params.iter().copied(), results.iter().copied());
        }
        module.section(&types);

        let mut globals = GlobalSection::new();
        if self.session {
            let mut imports = ImportSection::new();
            let table = TableType {
                element_type: RefType::FUNCREF,
                table64: false,
                minimum: 0,
                maximum: None,
                shared: false,
            };
            imports.import(SESSION, TABLE, EntityType::Table(table));
            for id in &self.globals {
                let Some(DefKind::Value { ty, global, .. }) = &self.state.def(*id).kind else {
                    unreachable!()
                };
                // A value with no representation is never read.
                let val_type = repr(ty).unwrap_or(ValType::I32);
                let ty = GlobalType { val_type, mutable: true, shared: false };
                imports.import(SESSION, &global_name(*global), EntityType::Global(ty));
            }
            module.section(&imports);
        } else {
            for id in &self.globals {
                let val_type = repr(self.type_of(*id)).unwrap_or(ValType::I32);
                let constant = self.constant(*id);
                let mutable = constant.is_none();
                let zero = match val_type {
                    ValType::I64 => ConstExpr::i64_const(0),
                    ValType::F32 => ConstExpr::f32_const(0.0.into()),
                    ValType::F64 => ConstExpr::f64_const(0.0.into()),
                    _ => ConstExpr::i32_const(0),
                };
                let ty = GlobalType { val_type, mutable, shared: false };
                globals.global(ty, &constant.unwrap_or(zero));
            }
        }

        let mut functions = FunctionSection::new();
        let mut code = CodeSection::new();
        let mut sites = Vec::new();
        for (index, (ty, body)) in bodies.into_iter().enumerate() {
            functions.function(ty);
            code.function(&body.encode(index as u32, &mut sites));
        }
        module.section(&functions);
        let uses_memory = self.functions.iter().any(|key| matches!(key, Key::Runtime(_)));
        if uses_memory {
            assert!(!self.session, "session modules don't share memory yet");
            module.section(&runtime::memory());
        }
        if !globals.is_empty() {
            module.section(&globals);
        }
        let mut section = ExportSection::new();
        for (name, index) in &exports {
            section.export(name, ExportKind::Func, *index);
        }
        if uses_memory {
            section.export("memory", ExportKind::Memory, 0);
        }
        module.section(&section);
        if !slots.is_empty() {
            let mut elements = ElementSection::new();
            for (slot, function) in slots {
                let offset = ConstExpr::i32_const(*slot as i32);
                elements.active(None, &offset, Elements::Functions((&[*function][..]).into()));
            }
            module.section(&elements);
        }
        module.section(&code);
        if uses_memory {
            module.section(&runtime::data());
        }
        if self.session {
            let mut names = NameMap::new();
            for (index, key) in self.functions.iter().enumerate() {
                names.append(index as u32, &self.function_name(*key));
            }
            let mut section = NameSection::new();
            section.module(&self.name);
            section.functions(&names);
            module.section(&section);
        }
        let wasm = module.finish();
        debug_assert!(
            wasmparser::validate(&wasm).map_err(|e| eprintln!("invalid module: {e}")).is_ok()
        );
        Output { wasm, sites }
    }

    fn function_name(&self, key: Key) -> String {
        let code = |code: &Code, i: usize| code.functions[i].name.clone();
        match key {
            Key::Def(id, i) => {
                format!("{}/{}", self.state.def(id).namespace, code(self.code(id), i))
            }
            Key::Broken(id) => self.state.def(id).name.clone(),
            Key::Entry(i) => code(self.entry.as_ref().unwrap(), i),
            Key::Init => "init".into(),
            Key::MulOverflows { .. } => "mul-overflows".into(),
            Key::Runtime(_) => "runtime".into(),
        }
    }

    /// Compiles one function, returning its type index and body.
    fn body(&mut self, key: Key) -> (u32, Body) {
        let (owner, code, index) = match key {
            Key::Def(id, index) => (Some(id), self.code(id).clone(), index),
            Key::Entry(index) => (None, self.entry.clone().unwrap(), index),
            Key::Broken(id) => {
                let signature = self.state.signature(id).clone();
                let mut body = Body::new(None);
                body.params = signature.params.iter().filter(|p| repr(p).is_some()).count() as u32;
                body.trap(self.state.def(id).span, Trap::Broken(id));
                return (self.signature_index(&signature), body);
            }
            Key::MulOverflows { signed } => return self.mul_overflows(signed),
            Key::Runtime(function) => return self.runtime(function),
            Key::Init => unreachable!("built by `finish`"),
        };
        let function = &code.functions[index];
        let mut body = Body::new(owner);
        let mut params = Vec::new();
        for local in &function.params {
            if let Some(ty) = repr(&code.locals[local.0 as usize]) {
                body.names.insert(*local, params.len() as u32);
                params.push(ty);
            }
        }
        body.params = params.len() as u32;
        let ty = self.type_index(params, repr(&function.ret).into_iter().collect());
        self.expr(&mut body, &function.body, true);
        (ty, body)
    }

    /// Copies a function of the runtime.
    fn runtime(&mut self, function: Runtime) -> (u32, Body) {
        let source = function.source();
        let ty = self.type_index(source.params.clone(), source.results.clone());
        let mut body = Body::new(None);
        body.params = source.params.len() as u32;
        body.locals = source.locals.clone();
        source.copy(|callee| self.function(Key::Runtime(callee)), |i| body.push(i));
        (ty, body)
    }

    /// Operands that agree in sign and fit in 32 bits never reach this function.
    fn mul_overflows(&mut self, signed: bool) -> (u32, Body) {
        let ty = self.type_index(vec![ValType::I64; 3], vec![ValType::I32]);
        let mut body = Body::new(None);
        body.params = 3;
        let [a, b, r] = [0, 1, 2];
        let block = BlockType::Result(ValType::I32);
        body.extend([I::LocalGet(a), I::I64Eqz, I::If(block), I::I32Const(0), I::Else]);
        if signed {
            // Dividing by -1 could itself overflow.
            body.extend([I::LocalGet(a), I::I64Const(-1), I::I64Eq, I::If(block)]);
            body.extend([I::LocalGet(b), I::I64Const(i64::MIN), I::I64Eq, I::Else]);
        }
        let divide = if signed { I::I64DivS } else { I::I64DivU };
        body.extend([I::LocalGet(r), I::LocalGet(a), divide, I::LocalGet(b), I::I64Ne, I::End]);
        if signed {
            body.push(I::End);
        }
        (ty, body)
    }

    /// Emits code that leaves the expression's value on the stack.
    fn expr(&mut self, body: &mut Body, expr: &Expr, tail: bool) {
        match &expr.kind {
            ExprKind::Unit => {}
            ExprKind::Bool(value) => body.push(I::I32Const(*value as i32)),
            ExprKind::Char(c) => body.push(I::I32Const(*c as i32)),
            ExprKind::Int(value) => body.push(int_constant(*value, expr.ty.prim())),
            ExprKind::Float(bits) => body.push(match expr.ty.prim() {
                Prim::F32 => I::F32Const(f32::from_bits(*bits as u32).into()),
                _ => I::F64Const(f64::from_bits(*bits).into()),
            }),
            ExprKind::Local(local) => {
                if let Some(index) = body.names.get(local) {
                    body.push(I::LocalGet(*index));
                }
            }
            ExprKind::Value(id) => {
                if repr(&expr.ty).is_some() {
                    let index = self.global(*id);
                    body.push(I::GlobalGet(index));
                }
            }
            ExprKind::Op(op, args) => self.op(body, *op, args, expr),
            ExprKind::Call(callee, args) => {
                for arg in args {
                    self.expr(body, arg, false);
                }
                match callee {
                    Callee::Def(id) if self.session => {
                        let Some(DefKind::Function { signature, slot, .. }) =
                            &self.state.def(*id).kind
                        else {
                            unreachable!()
                        };
                        let type_index = self.signature_index(signature);
                        body.push(I::I32Const(*slot as i32));
                        body.push(match tail {
                            true => I::ReturnCallIndirect { type_index, table_index: 0 },
                            false => I::CallIndirect { type_index, table_index: 0 },
                        });
                    }
                    callee => {
                        let key = match (callee, body.owner) {
                            (Callee::Def(id), _) => Key::Def(*id, 0),
                            (Callee::Local(index), Some(owner)) => Key::Def(owner, *index),
                            (Callee::Local(index), None) => Key::Entry(*index),
                        };
                        let index = self.function(key);
                        body.push(if tail { I::ReturnCall(index) } else { I::Call(index) });
                    }
                }
            }
            ExprKind::Let(bindings, inner) => {
                self.bindings(body, bindings);
                self.expr(body, inner, tail);
            }
            ExprKind::Do(first, last) => {
                for expr in first {
                    self.expr(body, expr, false);
                    if repr(&expr.ty).is_some() {
                        body.push(I::Drop);
                    }
                }
                self.expr(body, last, tail);
            }
            ExprKind::If(condition, then, other) => {
                self.expr(body, condition, false);
                body.push(I::If(block_type(&expr.ty)));
                self.expr(body, then, tail);
                body.push(I::Else);
                self.expr(body, other, tail);
                body.push(I::End);
            }
            ExprKind::Loop(id, bindings, inner) => {
                self.bindings(body, bindings);
                body.push(I::Loop(block_type(&expr.ty)));
                body.loops.insert(*id, body.depth);
                self.expr(body, inner, tail);
                body.push(I::End);
            }
            ExprKind::Recur(id, params, args) => {
                // Evaluate everything before changing anything.
                for arg in args {
                    self.expr(body, arg, false);
                }
                for param in params.iter().rev() {
                    if let Some(index) = body.names.get(param) {
                        body.push(I::LocalSet(*index));
                    }
                }
                body.push(I::Br(body.depth - body.loops[id]));
            }
        }
    }

    fn bindings(&mut self, body: &mut Body, bindings: &[(LocalId, Expr)]) {
        for (local, value) in bindings {
            self.expr(body, value, false);
            if let Some(ty) = repr(&value.ty) {
                let index = body.new_local(ty);
                body.names.insert(*local, index);
                body.push(I::LocalSet(index));
            }
        }
    }

    fn args(&mut self, body: &mut Body, args: &[Expr]) {
        for arg in args {
            self.expr(body, arg, false);
        }
    }

    fn op(&mut self, body: &mut Body, op: Op, args: &[Expr], expr: &Expr) {
        let (ty, span) = (args[0].ty.prim(), expr.span);
        let wide = val_type(ty) == Some(ValType::I64);
        match op {
            Op::Add | Op::Sub | Op::Mul if ty.is_float() => {
                self.args(body, args);
                body.push(match (op, ty) {
                    (Op::Add, Prim::F32) => I::F32Add,
                    (Op::Sub, Prim::F32) => I::F32Sub,
                    (Op::Mul, Prim::F32) => I::F32Mul,
                    (Op::Add, _) => I::F64Add,
                    (Op::Sub, _) => I::F64Sub,
                    (_, _) => I::F64Mul,
                });
            }
            Op::Add | Op::Sub | Op::Mul => {
                self.args(body, args);
                let raw = body.raw(op, ty);
                self.overflowed(body, op, ty, &raw);
                body.trap_if(span, Trap::Overflow);
                body.push(I::LocalGet(raw.result));
                body.release(raw);
                if matches!(ty, Prim::S32 | Prim::U32) {
                    body.push(I::I32WrapI64);
                }
            }
            Op::AddOverflows | Op::SubOverflows | Op::MulOverflows => {
                let op = match op {
                    Op::AddOverflows => Op::Add,
                    Op::SubOverflows => Op::Sub,
                    _ => Op::Mul,
                };
                self.args(body, args);
                let raw = body.raw(op, ty);
                self.overflowed(body, op, ty, &raw);
                body.release(raw);
            }
            Op::WrappingAdd | Op::WrappingSub | Op::WrappingMul => {
                self.args(body, args);
                body.push(match (op, wide) {
                    (Op::WrappingAdd, true) => I::I64Add,
                    (Op::WrappingSub, true) => I::I64Sub,
                    (_, true) => I::I64Mul,
                    (Op::WrappingAdd, _) => I::I32Add,
                    (Op::WrappingSub, _) => I::I32Sub,
                    (_, _) => I::I32Mul,
                });
                body.normalize(ty);
            }
            Op::Neg if ty.is_float() => {
                self.args(body, args);
                body.push(if ty == Prim::F32 { I::F32Neg } else { I::F64Neg });
            }
            Op::Neg => {
                self.args(body, args);
                body.negate(ty, span);
            }
            Op::Abs if ty.is_float() => {
                self.args(body, args);
                body.push(if ty == Prim::F32 { I::F32Abs } else { I::F64Abs });
            }
            Op::Abs => {
                self.args(body, args);
                let value = body.temp(val_type(ty).unwrap());
                body.extend([I::LocalTee(value), zero(ty)]);
                body.push(if wide { I::I64LtS } else { I::I32LtS });
                body.push(I::If(block_type(&expr.ty)));
                body.push(I::LocalGet(value));
                body.negate(ty, span);
                body.extend([I::Else, I::LocalGet(value), I::End]);
                body.free.push((val_type(ty).unwrap(), value));
            }
            Op::Min | Op::Max if ty.is_float() => {
                self.args(body, args);
                body.push(match (op, ty) {
                    (Op::Min, Prim::F32) => I::F32Min,
                    (Op::Max, Prim::F32) => I::F32Max,
                    (Op::Min, _) => I::F64Min,
                    (_, _) => I::F64Max,
                });
            }
            Op::Min | Op::Max => {
                self.args(body, args);
                let (a, b) = body.save_pair(val_type(ty).unwrap());
                body.extend([I::LocalGet(a), I::LocalGet(b), I::LocalGet(a), I::LocalGet(b)]);
                body.push(compare(if op == Op::Min { Op::Lt } else { Op::Gt }, ty));
                body.push(I::Select);
                body.free_pair(val_type(ty).unwrap(), (a, b));
            }
            Op::Div => {
                self.args(body, args);
                body.push(if ty == Prim::F32 { I::F32Div } else { I::F64Div });
            }
            Op::Quot | Op::Rem | Op::Mod => {
                self.args(body, args);
                let val = val_type(ty).unwrap();
                let (a, b) = body.save_pair(val);
                body.extend([I::LocalGet(b), if wide { I::I64Eqz } else { I::I32Eqz }]);
                body.trap_if(span, Trap::DivideByZero);
                if op == Op::Quot && ty.is_signed() {
                    // The most negative value has no positive counterpart.
                    let min = ty.range().0;
                    body.extend([I::LocalGet(a), int_constant(min, ty)]);
                    body.push(if wide { I::I64Eq } else { I::I32Eq });
                    body.extend([I::LocalGet(b), int_constant(-1, ty)]);
                    body.push(if wide { I::I64Eq } else { I::I32Eq });
                    body.push(I::I32And);
                    body.trap_if(span, Trap::Overflow);
                }
                body.extend([I::LocalGet(a), I::LocalGet(b)]);
                body.push(match (op, ty.is_signed(), wide) {
                    (Op::Quot, true, true) => I::I64DivS,
                    (Op::Quot, false, true) => I::I64DivU,
                    (Op::Quot, true, false) => I::I32DivS,
                    (Op::Quot, false, false) => I::I32DivU,
                    (_, true, true) => I::I64RemS,
                    (_, false, true) => I::I64RemU,
                    (_, true, false) => I::I32RemS,
                    (_, false, false) => I::I32RemU,
                });
                if op == Op::Mod && ty.is_signed() {
                    // Move a nonzero remainder to the divisor's sign.
                    let (xor, add, lt, eqz) = match wide {
                        true => (I::I64Xor, I::I64Add, I::I64LtS, I::I64Eqz),
                        false => (I::I32Xor, I::I32Add, I::I32LtS, I::I32Eqz),
                    };
                    body.extend([I::LocalSet(a), I::LocalGet(a), I::LocalGet(b), add]);
                    body.push(I::LocalGet(a));
                    body.extend([I::LocalGet(a), I::LocalGet(b), xor, zero(ty), lt]);
                    body.extend([I::LocalGet(a), eqz, I::I32Eqz, I::I32And, I::Select]);
                }
                body.free_pair(val, (a, b));
            }
            Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge => {
                self.args(body, args);
                body.push(compare(op, ty));
            }
            Op::BitAnd | Op::BitOr | Op::BitXor => {
                self.args(body, args);
                body.push(match (op, wide) {
                    (Op::BitAnd, true) => I::I64And,
                    (Op::BitOr, true) => I::I64Or,
                    (_, true) => I::I64Xor,
                    (Op::BitAnd, false) => I::I32And,
                    (Op::BitOr, false) => I::I32Or,
                    (_, false) => I::I32Xor,
                });
            }
            Op::BitNot => {
                self.args(body, args);
                match wide {
                    true => body.extend([I::I64Const(-1), I::I64Xor]),
                    false => body.extend([I::I32Const(-1), I::I32Xor]),
                }
                body.normalize(ty);
            }
            Op::Shl | Op::Shr => {
                self.args(body, args);
                let amount_type = repr(&args[1].ty).unwrap();
                let amount = body.temp(amount_type);
                body.push(I::LocalTee(amount));
                // Compared as unsigned, a negative amount is too large as well.
                match amount_type {
                    ValType::I64 => body.extend([I::I64Const(ty.bits() as i64), I::I64GeU]),
                    _ => body.extend([I::I32Const(ty.bits() as i32), I::I32GeU]),
                }
                body.trap_if(span, Trap::ShiftAmount);
                body.push(I::LocalGet(amount));
                body.free.push((amount_type, amount));
                match (wide, amount_type == ValType::I64) {
                    (true, false) => body.push(I::I64ExtendI32U),
                    (false, true) => body.push(I::I32WrapI64),
                    _ => {}
                }
                body.push(match (op, ty.is_signed(), wide) {
                    (Op::Shl, _, true) => I::I64Shl,
                    (Op::Shl, _, false) => I::I32Shl,
                    (_, true, true) => I::I64ShrS,
                    (_, false, true) => I::I64ShrU,
                    (_, true, false) => I::I32ShrS,
                    (_, false, false) => I::I32ShrU,
                });
                body.normalize(ty);
            }
            Op::Sqrt | Op::Floor | Op::Ceil | Op::Trunc => {
                self.args(body, args);
                body.push(match (op, ty) {
                    (Op::Sqrt, Prim::F32) => I::F32Sqrt,
                    (Op::Floor, Prim::F32) => I::F32Floor,
                    (Op::Ceil, Prim::F32) => I::F32Ceil,
                    (_, Prim::F32) => I::F32Trunc,
                    (Op::Sqrt, _) => I::F64Sqrt,
                    (Op::Floor, _) => I::F64Floor,
                    (Op::Ceil, _) => I::F64Ceil,
                    (_, _) => I::F64Trunc,
                });
            }
            Op::Convert(to) => {
                self.args(body, args);
                body.convert(ty, to, span);
            }
            Op::Wrap(to) => {
                self.args(body, args);
                match (wide, val_type(to) == Some(ValType::I64)) {
                    (true, false) => body.push(I::I32WrapI64),
                    (false, true) => body.widen(ty),
                    _ => {}
                }
                body.normalize(to);
            }
        }
    }

    /// Leaves whether an operation's true result doesn't fit in `ty`.
    fn overflowed(&mut self, body: &mut Body, op: Op, ty: Prim, raw: &Raw) {
        let r = raw.result;
        let Some((a, b)) = raw.operands else {
            // The result is exact in a wider type, so check its range.
            let (narrow, max) = (raw.ty == ValType::I32, ty.range().1 as i64);
            body.push(I::LocalGet(r));
            match (ty.is_signed(), narrow) {
                (true, true) => {
                    body.push(if ty == Prim::S8 { I::I32Extend8S } else { I::I32Extend16S });
                    body.extend([I::LocalGet(r), I::I32Ne]);
                }
                (false, true) => body.extend([I::I32Const(max as i32), I::I32GtU]),
                (true, false) => body.extend([I::I64Extend32S, I::LocalGet(r), I::I64Ne]),
                (false, false) => body.extend([I::I64Const(max), I::I64GtU]),
            }
            return;
        };
        let sign_of = |x: (u32, u32), y: (u32, u32)| {
            [
                I::LocalGet(x.0),
                I::LocalGet(x.1),
                I::I64Xor,
                I::LocalGet(y.0),
                I::LocalGet(y.1),
                I::I64Xor,
                I::I64And,
                I::I64Const(0),
                I::I64LtS,
            ]
        };
        match (op, ty.is_signed()) {
            (Op::Add, true) => body.extend(sign_of((a, r), (b, r))),
            (Op::Sub, true) => body.extend(sign_of((a, b), (a, r))),
            (Op::Add, false) => body.extend([I::LocalGet(r), I::LocalGet(a), I::I64LtU]),
            (Op::Sub, false) => body.extend([I::LocalGet(a), I::LocalGet(b), I::I64LtU]),
            (_, signed) => {
                // Two 32-bit operands can't overflow, and need no division.
                if signed {
                    for x in [a, b] {
                        body.extend([I::LocalGet(x), I::I64Extend32S, I::LocalGet(x), I::I64Eq]);
                    }
                    body.push(I::I32And);
                } else {
                    body.extend([I::LocalGet(a), I::LocalGet(b), I::I64Or]);
                    body.extend([I::I64Const(32), I::I64ShrU, I::I64Eqz]);
                }
                body.extend([I::If(BlockType::Result(ValType::I32)), I::I32Const(0), I::Else]);
                body.extend([I::LocalGet(a), I::LocalGet(b), I::LocalGet(r)]);
                let function = self.function(Key::MulOverflows { signed });
                body.extend([I::Call(function), I::End]);
            }
        }
    }
}

fn block_type(ty: &Type) -> BlockType {
    repr(ty).map_or(BlockType::Empty, BlockType::Result)
}

fn int_constant(value: i128, ty: Prim) -> I<'static> {
    match val_type(ty) {
        Some(ValType::I64) => I::I64Const(value as i64),
        _ => I::I32Const(value as i32),
    }
}

fn zero(ty: Prim) -> I<'static> {
    int_constant(0, ty)
}

fn constant(expr: &Expr) -> Option<ConstExpr> {
    Some(match (&expr.kind, repr(&expr.ty)) {
        (ExprKind::Int(value), Some(ValType::I64)) => ConstExpr::i64_const(*value as i64),
        (ExprKind::Int(value), _) => ConstExpr::i32_const(*value as i32),
        (ExprKind::Bool(value), _) => ConstExpr::i32_const(*value as i32),
        (ExprKind::Char(c), _) => ConstExpr::i32_const(*c as i32),
        (ExprKind::Float(bits), Some(ValType::F32)) => {
            ConstExpr::f32_const(f32::from_bits(*bits as u32).into())
        }
        (ExprKind::Float(bits), _) => ConstExpr::f64_const(f64::from_bits(*bits).into()),
        _ => return None,
    })
}

fn compare(op: Op, ty: Prim) -> I<'static> {
    let unsigned = !ty.is_signed();
    match (val_type(ty).unwrap(), op) {
        (ValType::I32, Op::Eq) => I::I32Eq,
        (ValType::I32, Op::Ne) => I::I32Ne,
        (ValType::I32, Op::Lt) => {
            if unsigned {
                I::I32LtU
            } else {
                I::I32LtS
            }
        }
        (ValType::I32, Op::Le) => {
            if unsigned {
                I::I32LeU
            } else {
                I::I32LeS
            }
        }
        (ValType::I32, Op::Gt) => {
            if unsigned {
                I::I32GtU
            } else {
                I::I32GtS
            }
        }
        (ValType::I32, _) => {
            if unsigned {
                I::I32GeU
            } else {
                I::I32GeS
            }
        }
        (ValType::I64, Op::Eq) => I::I64Eq,
        (ValType::I64, Op::Ne) => I::I64Ne,
        (ValType::I64, Op::Lt) => {
            if unsigned {
                I::I64LtU
            } else {
                I::I64LtS
            }
        }
        (ValType::I64, Op::Le) => {
            if unsigned {
                I::I64LeU
            } else {
                I::I64LeS
            }
        }
        (ValType::I64, Op::Gt) => {
            if unsigned {
                I::I64GtU
            } else {
                I::I64GtS
            }
        }
        (ValType::I64, _) => {
            if unsigned {
                I::I64GeU
            } else {
                I::I64GeS
            }
        }
        (ValType::F32, Op::Eq) => I::F32Eq,
        (ValType::F32, Op::Ne) => I::F32Ne,
        (ValType::F32, Op::Lt) => I::F32Lt,
        (ValType::F32, Op::Le) => I::F32Le,
        (ValType::F32, Op::Gt) => I::F32Gt,
        (ValType::F32, _) => I::F32Ge,
        (_, Op::Eq) => I::F64Eq,
        (_, Op::Ne) => I::F64Ne,
        (_, Op::Lt) => I::F64Lt,
        (_, Op::Le) => I::F64Le,
        (_, Op::Gt) => I::F64Gt,
        (_, _) => I::F64Ge,
    }
}

impl Body {
    fn new(owner: Option<DefId>) -> Self {
        Self {
            owner,
            params: 0,
            locals: Vec::new(),
            free: Vec::new(),
            names: HashMap::new(),
            instructions: Vec::new(),
            sites: Vec::new(),
            depth: 0,
            loops: HashMap::new(),
        }
    }

    fn push(&mut self, instruction: I<'static>) {
        match instruction {
            I::If(_) | I::Loop(_) | I::Block(_) => self.depth += 1,
            I::End => self.depth -= 1,
            _ => {}
        }
        self.instructions.push(instruction);
    }

    fn extend(&mut self, instructions: impl IntoIterator<Item = I<'static>>) {
        for instruction in instructions {
            self.push(instruction);
        }
    }

    fn new_local(&mut self, ty: ValType) -> u32 {
        self.locals.push(ty);
        self.params + self.locals.len() as u32 - 1
    }

    /// A local for use within one operation.
    fn temp(&mut self, ty: ValType) -> u32 {
        match self.free.iter().position(|(t, _)| *t == ty) {
            Some(i) => self.free.swap_remove(i).1,
            None => self.new_local(ty),
        }
    }

    fn save_pair(&mut self, ty: ValType) -> (u32, u32) {
        let (a, b) = (self.temp(ty), self.temp(ty));
        self.extend([I::LocalSet(b), I::LocalSet(a)]);
        (a, b)
    }

    fn free_pair(&mut self, ty: ValType, (a, b): (u32, u32)) {
        self.free.extend([(ty, a), (ty, b)]);
    }

    fn release(&mut self, raw: Raw) {
        self.free.push((raw.ty, raw.result));
        if let Some(pair) = raw.operands {
            self.free_pair(raw.ty, pair);
        }
    }

    fn trap(&mut self, span: Span, trap: Trap) {
        self.sites.push((self.instructions.len(), span, trap));
        self.push(I::Unreachable);
    }

    /// Traps if the condition on the stack is true.
    fn trap_if(&mut self, span: Span, trap: Trap) {
        self.sites.push((self.instructions.len(), span, trap));
        self.extend([I::If(BlockType::Empty), I::Unreachable, I::End]);
    }

    /// Extends an `i32` to an `i64` with the same value.
    fn widen(&mut self, ty: Prim) {
        if val_type(ty) == Some(ValType::I32) {
            self.push(if ty.is_signed() { I::I64ExtendI32S } else { I::I64ExtendI32U });
        }
    }

    /// Restores the representation of a small integer after its high bits changed.
    fn normalize(&mut self, ty: Prim) {
        match ty {
            Prim::S8 => self.push(I::I32Extend8S),
            Prim::S16 => self.push(I::I32Extend16S),
            Prim::U8 => self.extend([I::I32Const(0xff), I::I32And]),
            Prim::U16 => self.extend([I::I32Const(0xffff), I::I32And]),
            _ => {}
        }
    }

    /// Computes with the two integers on the stack, without checking the result.
    /// Operands under 64 bits use a type wide enough for any result.
    fn raw(&mut self, op: Op, ty: Prim) -> Raw {
        let instruction = |wide: bool| match (op, wide) {
            (Op::Add, true) => I::I64Add,
            (Op::Sub, true) => I::I64Sub,
            (_, true) => I::I64Mul,
            (Op::Add, false) => I::I32Add,
            (Op::Sub, false) => I::I32Sub,
            (_, false) => I::I32Mul,
        };
        match ty.bits() {
            8 | 16 => {
                let result = self.temp(ValType::I32);
                self.extend([instruction(false), I::LocalSet(result)]);
                Raw { result, operands: None, ty: ValType::I32 }
            }
            32 => {
                let b = self.temp(ValType::I32);
                self.push(I::LocalSet(b));
                self.widen(ty);
                self.push(I::LocalGet(b));
                self.widen(ty);
                self.free.push((ValType::I32, b));
                let result = self.temp(ValType::I64);
                self.extend([instruction(true), I::LocalSet(result)]);
                Raw { result, operands: None, ty: ValType::I64 }
            }
            _ => {
                let (a, b) = self.save_pair(ValType::I64);
                let result = self.temp(ValType::I64);
                self.extend([
                    I::LocalGet(a),
                    I::LocalGet(b),
                    instruction(true),
                    I::LocalSet(result),
                ]);
                Raw { result, operands: Some((a, b)), ty: ValType::I64 }
            }
        }
    }

    /// Negates a signed integer, trapping for the most negative one.
    fn negate(&mut self, ty: Prim, span: Span) {
        let val = val_type(ty).unwrap();
        let wide = val == ValType::I64;
        let value = self.temp(val);
        self.extend([I::LocalTee(value), int_constant(ty.range().0, ty)]);
        self.push(if wide { I::I64Eq } else { I::I32Eq });
        self.trap_if(span, Trap::Overflow);
        self.extend([zero(ty), I::LocalGet(value)]);
        self.push(if wide { I::I64Sub } else { I::I32Sub });
        self.free.push((val, value));
    }

    /// Converts the value on the stack, trapping if it doesn't fit.
    fn convert(&mut self, from: Prim, to: Prim, span: Span) {
        let trap = Trap::Conversion(to);
        if from == to {
            return;
        }
        match (from.is_float(), to.is_float()) {
            (true, true) => self.push(match to {
                Prim::F32 => I::F32DemoteF64,
                _ => I::F64PromoteF32,
            }),
            (false, true) => {
                self.widen(from);
                self.push(match (to, from.is_signed()) {
                    (Prim::F32, true) => I::F32ConvertI64S,
                    (Prim::F32, false) => I::F32ConvertI64U,
                    (_, true) => I::F64ConvertI64S,
                    (_, false) => I::F64ConvertI64U,
                });
            }
            (true, false) => {
                // Check first, since Wasm's own trap has no source position. After
                // rounding toward zero, the bounds are exact in both float types,
                // except that `max` may round up to a power of two.
                let val = val_type(from).unwrap();
                let value = self.temp(val);
                let (min, max) = to.range();
                let constant = |x: f64| match from {
                    Prim::F32 => I::F32Const((x as f32).into()),
                    _ => I::F64Const(x.into()),
                };
                let f32 = from == Prim::F32;
                self.push(if f32 { I::F32Trunc } else { I::F64Trunc });
                self.extend([I::LocalTee(value), constant(min as f64)]);
                self.push(if f32 { I::F32Ge } else { I::F64Ge });
                self.extend([I::LocalGet(value), constant((max + 1) as f64)]);
                self.push(if f32 { I::F32Lt } else { I::F64Lt });
                // NaN fails both comparisons.
                self.extend([I::I32And, I::I32Eqz]);
                self.trap_if(span, trap);
                self.push(I::LocalGet(value));
                self.free.push((val, value));
                self.push(match (f32, to == Prim::U64) {
                    (true, true) => I::I64TruncF32U,
                    (true, false) => I::I64TruncF32S,
                    (false, true) => I::I64TruncF64U,
                    (false, false) => I::I64TruncF64S,
                });
                if val_type(to) == Some(ValType::I32) {
                    self.push(I::I32WrapI64);
                }
            }
            (false, false) => {
                self.widen(from);
                let range = |ty: Prim| if ty == Prim::Char { (0, 0x10ffff) } else { ty.range() };
                let ((from_min, from_max), (min, max)) = (range(from), range(to));
                let value = self.temp(ValType::I64);
                self.push(I::LocalSet(value));
                if from_max > max {
                    self.extend([I::LocalGet(value), I::I64Const(max as i64)]);
                    self.push(if from == Prim::U64 { I::I64GtU } else { I::I64GtS });
                    self.trap_if(span, trap);
                }
                if from_min < min {
                    self.extend([I::LocalGet(value), I::I64Const(min as i64), I::I64LtS]);
                    self.trap_if(span, trap);
                }
                if to == Prim::Char {
                    // Surrogates aren't characters.
                    self.extend([I::LocalGet(value), I::I64Const(11), I::I64ShrU]);
                    self.extend([I::I64Const(0xd800 >> 11), I::I64Eq]);
                    self.trap_if(span, trap);
                }
                self.push(I::LocalGet(value));
                self.free.push((ValType::I64, value));
                if val_type(to) == Some(ValType::I32) {
                    self.push(I::I32WrapI64);
                }
            }
        }
    }

    fn encode(self, index: u32, sites: &mut Vec<Site>) -> Function {
        let mut function = Function::new_with_locals_types(self.locals);
        let mut pending = self.sites.into_iter().peekable();
        for (i, instruction) in self.instructions.iter().enumerate() {
            while let Some((_, span, trap)) = pending.next_if(|(at, _, _)| *at == i) {
                let start = function.byte_len() as u32;
                // `unreachable` follows an `if`, which takes two bytes.
                let offsets = match (trap, instruction) {
                    (Trap::Broken(_), _) => (0, u32::MAX),
                    (_, I::If(_)) => (start, start + 2),
                    _ => (start, start),
                };
                sites.push(Site { function: index, offsets, span, trap });
            }
            function.instruction(instruction);
        }
        function.instruction(&I::End);
        function
    }
}

/// A module that exports runtime functions, for testing them as they are used.
#[cfg(test)]
pub(crate) fn runtime_module(functions: &[(&str, Runtime)]) -> Vec<u8> {
    let state = State::default();
    let mut emitter = Emitter::new(&state, false);
    let exports = (functions.iter())
        .map(|(name, f)| (name.to_string(), emitter.function(Key::Runtime(*f))))
        .collect();
    emitter.finish(exports, &[], &[]).wasm
}
