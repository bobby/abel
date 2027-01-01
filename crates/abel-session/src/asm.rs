//! Builds the core modules of the components that a session generates.
//!
//! A function is known by a `Func` as soon as it is imported or defined, although its number
//! depends on how many are imported in the end.
//!
//! The compiler doesn't use this. Its functions know the types of Abel's values, where each local
//! is free again, and which place in the source a trap belongs to. This is for code that has only
//! numbers.

use wasm_encoder::{
    BlockType, CodeSection, ConstExpr, EntityType, ExportKind, ExportSection, Function,
    FunctionSection, GlobalSection, GlobalType, ImportSection, Instruction, MemArg, MemorySection,
    MemoryType, TypeSection, ValType,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Func {
    Imported(usize),
    Own(usize),
}

#[derive(Clone, Copy)]
pub struct Local(pub u32);

#[derive(Clone, Copy)]
pub struct Global(u32);

struct Import {
    module: String,
    name: String,
    ty: u32,
}

/// A module with a memory, whose globals are changeable numbers.
#[derive(Default)]
pub struct Module {
    types: Vec<(Vec<ValType>, Vec<ValType>)>,
    imports: Vec<Import>,
    functions: Vec<(u32, Code)>,
    globals: Vec<i32>,
    exports: Vec<(String, Func)>,
}

impl Module {
    fn ty(&mut self, params: &[ValType], results: &[ValType]) -> u32 {
        let found = self.types.iter().position(|ty| ty.0 == params && ty.1 == results);
        found.unwrap_or_else(|| {
            self.types.push((params.to_vec(), results.to_vec()));
            self.types.len() - 1
        }) as u32
    }

    /// Imports a function, unless it is imported already.
    pub fn import(
        &mut self,
        module: &str,
        name: &str,
        params: &[ValType],
        results: &[ValType],
    ) -> Func {
        let ty = self.ty(params, results);
        let is_same = |import: &Import| import.module == module && import.name == name;
        if let Some(found) = self.imports.iter().position(is_same) {
            assert_eq!(self.imports[found].ty, ty, "`{module}` has one `{name}`");
            return Func::Imported(found);
        }
        self.imports.push(Import { module: module.into(), name: name.into(), ty });
        Func::Imported(self.imports.len() - 1)
    }

    /// Defines a function. `build` gets its parameters.
    pub fn function<const N: usize>(
        &mut self,
        params: [ValType; N],
        results: &[ValType],
        build: impl FnOnce(&mut Code, [Local; N]),
    ) -> Func {
        self.function_of(&params, results, |code, all| {
            build(code, std::array::from_fn(|i| all[i]));
        })
    }

    /// The same if their number isn't known here.
    pub fn function_of(
        &mut self,
        params: &[ValType],
        results: &[ValType],
        build: impl FnOnce(&mut Code, &[Local]),
    ) -> Func {
        let ty = self.ty(params, results);
        let mut code = Code { params: params.len() as u32, ..Code::default() };
        let locals: Vec<_> = (0..code.params).map(Local).collect();
        build(&mut code, &locals);
        self.functions.push((ty, code));
        Func::Own(self.functions.len() - 1)
    }

    pub fn global(&mut self, value: i32) -> Global {
        self.globals.push(value);
        Global(self.globals.len() as u32 - 1)
    }

    pub fn export(&mut self, name: impl Into<String>, function: Func) {
        self.exports.push((name.into(), function));
    }

    pub fn finish(self) -> Vec<u8> {
        let index = |func: Func| match func {
            Func::Imported(index) => index as u32,
            Func::Own(index) => (self.imports.len() + index) as u32,
        };
        let mut types = TypeSection::new();
        for (params, results) in &self.types {
            types.ty().function(params.iter().copied(), results.iter().copied());
        }
        let mut imports = ImportSection::new();
        for import in &self.imports {
            imports.import(&import.module, &import.name, EntityType::Function(import.ty));
        }
        let mut memories = MemorySection::new();
        memories.memory(MemoryType {
            minimum: 1,
            maximum: None,
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
        let mut globals = GlobalSection::new();
        for value in &self.globals {
            let ty = GlobalType { val_type: ValType::I32, mutable: true, shared: false };
            globals.global(ty, &ConstExpr::i32_const(*value));
        }
        let mut exports = ExportSection::new();
        exports.export("memory", ExportKind::Memory, 0);
        for (name, function) in &self.exports {
            exports.export(name, ExportKind::Func, index(*function));
        }
        let (mut functions, mut codes) = (FunctionSection::new(), CodeSection::new());
        for (ty, code) in &self.functions {
            functions.function(*ty);
            let mut function = Function::new_with_locals_types(code.locals.iter().copied());
            for op in &code.ops {
                function.instruction(&match op {
                    Op::Call(func) => Instruction::Call(index(*func)),
                    Op::Plain(instruction) => instruction.clone(),
                });
            }
            function.instruction(&Instruction::End);
            codes.function(&function);
        }
        let mut module = wasm_encoder::Module::new();
        module
            .section(&types)
            .section(&imports)
            .section(&functions)
            .section(&memories)
            .section(&globals)
            .section(&exports)
            .section(&codes);
        module.finish()
    }
}

#[derive(Clone)]
enum Op {
    Call(Func),
    Plain(Instruction<'static>),
}

/// Instructions, which work on a stack. Numbers are `i32` unless a name says something else.
#[derive(Default)]
pub struct Code {
    ops: Vec<Op>,
    params: u32,
    locals: Vec<ValType>,
}

fn memory(offset: u32) -> MemArg {
    // The alignment is only a hint.
    MemArg { offset: offset.into(), align: 0, memory_index: 0 }
}

impl Code {
    pub fn local(&mut self) -> Local {
        self.local_as(ValType::I32)
    }

    pub fn local_as(&mut self, ty: ValType) -> Local {
        self.locals.push(ty);
        Local(self.params + self.locals.len() as u32 - 1)
    }

    pub fn is_empty(&self) -> bool {
        self.ops.is_empty()
    }

    /// Adds code that uses the locals of this function.
    pub fn append(&mut self, other: &Code) -> &mut Self {
        self.ops.extend(other.ops.iter().cloned());
        self
    }

    pub fn op(&mut self, instruction: Instruction<'static>) -> &mut Self {
        self.ops.push(Op::Plain(instruction));
        self
    }

    pub fn call(&mut self, function: Func) -> &mut Self {
        self.ops.push(Op::Call(function));
        self
    }

    pub fn number(&mut self, value: i32) -> &mut Self {
        self.op(Instruction::I32Const(value))
    }

    pub fn get(&mut self, local: Local) -> &mut Self {
        self.op(Instruction::LocalGet(local.0))
    }

    pub fn set(&mut self, local: Local) -> &mut Self {
        self.op(Instruction::LocalSet(local.0))
    }

    pub fn get_global(&mut self, global: Global) -> &mut Self {
        self.op(Instruction::GlobalGet(global.0))
    }

    pub fn set_global(&mut self, global: Global) -> &mut Self {
        self.op(Instruction::GlobalSet(global.0))
    }

    /// Reads from the address in a local.
    pub fn load(&mut self, from: Local, offset: u32) -> &mut Self {
        self.get(from).op(Instruction::I32Load(memory(offset)))
    }

    /// Reads a number of 1, 2 or 4 bytes without a sign.
    pub fn load_sized(&mut self, from: Local, offset: u32, size: u32) -> &mut Self {
        let memory = memory(offset);
        self.get(from).op(match size {
            1 => Instruction::I32Load8U(memory),
            2 => Instruction::I32Load16U(memory),
            _ => Instruction::I32Load(memory),
        })
    }

    /// Writes what `value` puts on the stack to the address in a local.
    pub fn store(
        &mut self,
        to: Local,
        offset: u32,
        value: impl FnOnce(&mut Self) -> &mut Self,
    ) -> &mut Self {
        self.store_as(ValType::I32, to, offset, value)
    }

    pub fn store_as(
        &mut self,
        ty: ValType,
        to: Local,
        offset: u32,
        value: impl FnOnce(&mut Self) -> &mut Self,
    ) -> &mut Self {
        let memory = memory(offset);
        value(self.get(to)).op(match ty {
            ValType::I64 => Instruction::I64Store(memory),
            ValType::F32 => Instruction::F32Store(memory),
            ValType::F64 => Instruction::F64Store(memory),
            _ => Instruction::I32Store(memory),
        })
    }

    pub fn add(&mut self) -> &mut Self {
        self.op(Instruction::I32Add)
    }

    pub fn sub(&mut self) -> &mut Self {
        self.op(Instruction::I32Sub)
    }

    pub fn mul(&mut self) -> &mut Self {
        self.op(Instruction::I32Mul)
    }

    pub fn and(&mut self) -> &mut Self {
        self.op(Instruction::I32And)
    }

    pub fn or(&mut self) -> &mut Self {
        self.op(Instruction::I32Or)
    }

    pub fn shift_left(&mut self, by: i32) -> &mut Self {
        self.number(by).op(Instruction::I32Shl)
    }

    pub fn shift_right(&mut self, by: i32) -> &mut Self {
        self.number(by).op(Instruction::I32ShrU)
    }

    pub fn equals(&mut self) -> &mut Self {
        self.op(Instruction::I32Eq)
    }

    pub fn differs(&mut self) -> &mut Self {
        self.op(Instruction::I32Ne)
    }

    pub fn is_zero(&mut self) -> &mut Self {
        self.op(Instruction::I32Eqz)
    }

    pub fn drop(&mut self) -> &mut Self {
        self.op(Instruction::Drop)
    }

    pub fn ret(&mut self) -> &mut Self {
        self.op(Instruction::Return)
    }

    /// Does something if the number on the stack isn't zero.
    pub fn when(&mut self, then: impl FnOnce(&mut Self)) -> &mut Self {
        self.op(Instruction::If(BlockType::Empty));
        then(self);
        self.op(Instruction::End)
    }

    pub fn when_else(
        &mut self,
        then: impl FnOnce(&mut Self),
        other: impl FnOnce(&mut Self),
    ) -> &mut Self {
        self.when(|code| {
            then(code);
            code.op(Instruction::Else);
            other(code);
        })
    }

    /// Does something if a condition holds, and leaves out both if there is nothing to do.
    pub fn when_needed(
        &mut self,
        condition: impl FnOnce(&mut Self),
        then: impl FnOnce(&mut Self),
    ) -> &mut Self {
        let start = self.ops.len();
        condition(self);
        self.op(Instruction::If(BlockType::Empty));
        let inside = self.ops.len();
        then(self);
        if self.ops.len() == inside {
            self.ops.truncate(start);
            return self;
        }
        self.op(Instruction::End)
    }
}
