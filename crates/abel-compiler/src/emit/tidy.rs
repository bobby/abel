//! Leaves out what a function doesn't need to do with its locals. The rest of `emit` can then
//! give a local to every value without regard to what that costs.

use super::Body;
use std::collections::HashMap;
use wasm_encoder::{BlockType, Instruction as I, ValType};

/// How code uses a local.
#[derive(Clone, Copy, Default)]
struct Uses {
    gets: usize,
    sets: usize,
    /// Where it is first and last read, and where it was last written.
    first_get: usize,
    last_get: usize,
    set: usize,
}

impl Body {
    /// Removes copies of locals, values that are written only to be read at once or never, and
    /// locals without uses.
    pub(super) fn tidy(&mut self, params: &[ValType]) {
        self.pair_copies();
        while self.simplify() {}
        self.use_conditions();
        self.share_locals(params);
        // Values can now be copied to where they are already.
        while self.simplify() {}
        self.number_locals();
    }

    fn uses(&self) -> Vec<Uses> {
        let mut uses = vec![Uses::default(); self.params as usize + self.locals.len()];
        for (at, instruction) in self.instructions.iter().enumerate() {
            match instruction {
                I::LocalGet(local) => {
                    let uses = &mut uses[*local as usize];
                    if uses.gets == 0 {
                        uses.first_get = at;
                    }
                    uses.gets += 1;
                    uses.last_get = at;
                }
                I::LocalSet(local) | I::LocalTee(local) => {
                    let uses = &mut uses[*local as usize];
                    uses.sets += 1;
                    uses.set = at;
                }
                _ => {}
            }
        }
        uses
    }

    /// For each instruction, where the block ends that it is in.
    fn ends(&self) -> Vec<usize> {
        let mut ends = vec![self.instructions.len(); self.instructions.len()];
        let mut open = vec![self.instructions.len()];
        for (at, instruction) in self.instructions.iter().enumerate().rev() {
            match instruction {
                I::End => open.push(at),
                I::Else => *open.last_mut().unwrap() = at,
                I::Block(_) | I::Loop(_) | I::If(_) if open.len() > 1 => _ = open.pop(),
                _ => {}
            }
            ends[at] = *open.last().unwrap();
        }
        ends
    }

    /// Copies one local after another, where several are read before they are all written.
    fn pair_copies(&mut self) {
        let mut start = 0;
        while start < self.instructions.len() {
            let run = |from: usize, is: fn(&I) -> Option<u32>| -> Vec<u32> {
                self.instructions[from..].iter().map_while(is).collect()
            };
            let gets = run(start, |i| if let I::LocalGet(l) = i { Some(*l) } else { None });
            let middle = start + gets.len();
            let sets = run(middle, |i| if let I::LocalSet(l) = i { Some(*l) } else { None });
            let count = gets.len().min(sets.len());
            let (gets, sets) = (&gets[gets.len() - count..], &sets[..count]);
            // Those that are written twice, or read as well, depend on the order.
            let is_free = |(at, set)| !gets.contains(set) && !sets[..at].contains(set);
            if count > 1 && sets.iter().enumerate().all(is_free) {
                for (pair, (get, set)) in gets.iter().zip(sets.iter().rev()).enumerate() {
                    let at = middle - count + 2 * pair;
                    self.instructions[at] = I::LocalGet(*get);
                    self.instructions[at + 1] = I::LocalSet(*set);
                }
            }
            start = (middle + count).max(start + 1);
        }
    }

    /// Lets locals share a number if they are never needed at the same time.
    fn share_locals(&mut self, param_types: &[ValType]) {
        let ends = self.ends();
        let count = self.params as usize + self.locals.len();
        // From where to where each is needed.
        let mut spans: Vec<Option<(usize, usize)>> = vec![None; count];
        let mut kept = vec![false; count];
        spans[..self.params as usize].fill(Some((0, 0)));
        let mut scopes = vec![self.instructions.len(); count];
        // Loops that aren't closed, and for each instruction those around it.
        let mut loops: Vec<(usize, usize)> = Vec::new();
        let mut blocks = Vec::new();
        for (at, instruction) in self.instructions.iter().enumerate() {
            match instruction {
                I::Loop(_) => blocks.push(Some(at)),
                I::Block(_) | I::If(_) => blocks.push(None),
                I::End => loops.extend(blocks.pop().flatten().map(|start| (start, at))),
                I::LocalGet(local) | I::LocalSet(local) | I::LocalTee(local) => {
                    let local = *local as usize;
                    match &mut spans[local] {
                        Some((_, last)) => *last = at,
                        // The zero that it starts with could be used.
                        None if matches!(instruction, I::LocalGet(_)) => kept[local] = true,
                        none => {
                            *none = Some((at, at));
                            scopes[local] = ends[at];
                        }
                    }
                    kept[local] |= matches!(instruction, I::LocalGet(_)) && at >= scopes[local];
                }
                _ => {}
            }
        }
        // What a loop needs from before it is needed until its end. Inner loops come first.
        for (start, end) in loops {
            for (first, last) in spans.iter_mut().flatten() {
                if *first <= start && (start..end).contains(last) {
                    *last = end;
                }
            }
        }
        let ty = |local: usize| match local.checked_sub(self.params as usize) {
            Some(local) => Some(self.locals[local]),
            None => param_types.get(local).copied(),
        };
        let mut order: Vec<usize> = (0..count).filter(|l| spans[*l].is_some()).collect();
        order.sort_by_key(|local| spans[*local].unwrap().0);
        let mut numbers: Vec<u32> = (0..count as u32).collect();
        // Those that are in use, and what is free, with where it was last used.
        let mut used: Vec<(usize, u32, ValType)> = Vec::new();
        let mut free: Vec<(usize, u32, ValType)> = Vec::new();
        for local in order {
            let Some(ty) = ty(local).filter(|_| !kept[local]) else { continue };
            let (first, last) = spans[local].unwrap();
            free.extend(used.extract_if(.., |(last, ..)| *last < first));
            if local >= self.params as usize {
                // The one that was read last is often what is copied.
                let own = (free.iter().enumerate())
                    .filter(|(_, (.., other))| *other == ty)
                    .max_by_key(|(_, (last, number, _))| (*last, std::cmp::Reverse(*number)));
                if let Some((at, _)) = own {
                    numbers[local] = free.swap_remove(at).1;
                }
            }
            used.push((last, numbers[local], ty));
        }
        for instruction in &mut self.instructions {
            if let I::LocalGet(local) | I::LocalSet(local) | I::LocalTee(local) = instruction {
                *local = numbers[*local as usize];
            }
        }
    }

    /// Uses a condition itself instead of an `if` that leaves 1 or 0 for it.
    fn use_conditions(&mut self) {
        let mut new: Vec<I<'static>> = Vec::with_capacity(self.instructions.len());
        let mut sites = self.sites.iter_mut().peekable();
        for (at, instruction) in std::mem::take(&mut self.instructions).into_iter().enumerate() {
            while let Some(site) = sites.next_if(|(site, _, _)| *site == at) {
                site.0 = new.len();
            }
            new.push(instruction);
            let is_if = |i: &I| matches!(i, I::If(BlockType::Result(ValType::I32)));
            let Some(start) = new.len().checked_sub(6) else { continue };
            let [first, own_if, I::I32Const(a), I::Else, I::I32Const(b), I::End] = &new[start..]
            else {
                continue;
            };
            let end = match (a, b) {
                _ if !is_if(own_if) => continue,
                (1, 0) if is_bool(first) => None,
                (0, 1) => Some(I::I32Eqz),
                _ => continue,
            };
            new.truncate(start + 1);
            new.extend(end);
        }
        self.instructions = new;
    }

    /// Goes through the code once. Returns whether it found something.
    fn simplify(&mut self) -> bool {
        let mut uses = self.uses();
        let ends = self.ends();
        let params = self.params;
        let old = std::mem::take(&mut self.instructions);
        let mut new: Vec<I<'static>> = Vec::with_capacity(old.len());
        let mut sites = self.sites.iter_mut().peekable();
        // What to read instead of locals that are copies.
        let mut copies: HashMap<u32, I<'static>> = HashMap::new();
        let length = old.len();
        for (at, mut instruction) in old.into_iter().enumerate() {
            while let Some(site) = sites.next_if(|(site, _, _)| *site == at) {
                site.0 = new.len();
            }
            if let I::LocalGet(local) = &instruction
                && let Some(value) = copies.get(local)
            {
                instruction = value.clone();
            }
            if let Some(shorter) = shorter(&mut new, &instruction) {
                new.extend(shorter);
                continue;
            }
            match (&instruction, new.last()) {
                (I::LocalSet(local), Some(I::LocalGet(source))) if local == source => {
                    let own = &mut uses[*local as usize];
                    own.sets -= 1;
                    own.gets -= 1;
                    new.pop();
                    continue;
                }
                (I::LocalGet(local), Some(I::LocalSet(last))) if local == last => {
                    let own = &mut uses[*local as usize];
                    let last = new.last_mut().unwrap();
                    *last = I::LocalTee(*local);
                    if own.gets == 1 {
                        new.pop();
                        own.sets -= 1;
                    }
                    own.gets -= 1;
                    continue;
                }
                (I::LocalSet(local) | I::LocalTee(local), _) if uses[*local as usize].gets == 0 => {
                    uses[*local as usize].sets -= 1;
                    if let I::LocalTee(_) = instruction {
                        continue;
                    }
                    match new.last() {
                        Some(I::LocalGet(source)) => {
                            uses[*source as usize].gets -= 1;
                            new.pop();
                        }
                        Some(I::I32Const(_) | I::I64Const(_)) => _ = new.pop(),
                        _ => new.push(I::Drop),
                    }
                    continue;
                }
                (I::LocalSet(local), Some(value)) => {
                    let own = uses[*local as usize];
                    // It always has the value that it gets here, where it is read.
                    let is_name = *local >= params
                        && own.sets == 1
                        && own.set == at
                        && own.first_get > at
                        && own.last_get < ends[at];
                    let is_same = match value {
                        I::LocalGet(source) => {
                            let source_uses = uses[*source as usize];
                            match *source < params {
                                true => source_uses.sets == 0,
                                false => source_uses.sets == 1 && source_uses.set < at,
                            }
                        }
                        // These aren't longer than reading a local.
                        I::I32Const(-64..=63) | I::I64Const(-64..=63) => true,
                        _ => false,
                    };
                    if is_name && is_same {
                        let value = new.pop().unwrap();
                        if let I::LocalGet(source) = value {
                            let source = &mut uses[source as usize];
                            source.gets += own.gets - 1;
                            source.last_get = source.last_get.max(own.last_get);
                        }
                        copies.insert(*local, value);
                        uses[*local as usize] = Uses::default();
                        continue;
                    }
                }
                _ => {}
            }
            new.push(instruction);
        }
        let is_shorter = new.len() < length;
        self.instructions = new;
        is_shorter
    }

    /// Leaves out locals that aren't used, and declares those of the same type together.
    fn number_locals(&mut self) {
        let uses = self.uses();
        let mut kept: Vec<(ValType, u32)> = (self.locals.iter().zip(self.params..))
            .filter(|(_, local)| {
                let uses = uses[*local as usize];
                uses.gets + uses.sets > 0
            })
            .map(|(ty, local)| (*ty, local))
            .collect();
        // Those that are used most get small numbers.
        let total = |ty: ValType, all: &[(ValType, u32)]| -> usize {
            let own = all.iter().filter(|(other, _)| *other == ty);
            own.map(|(_, local)| uses[*local as usize].gets).max().unwrap_or(0)
        };
        let all = kept.clone();
        kept.sort_by_key(|(ty, local)| {
            let own = &uses[*local as usize];
            let most = std::cmp::Reverse(total(*ty, &all));
            (most, format!("{ty:?}"), std::cmp::Reverse(own.gets + own.sets), *local)
        });
        let numbers: HashMap<u32, u32> =
            kept.iter().zip(self.params..).map(|((_, old), new)| (*old, new)).collect();
        for instruction in &mut self.instructions {
            if let I::LocalGet(local) | I::LocalSet(local) | I::LocalTee(local) = instruction
                && let Some(new) = numbers.get(local)
            {
                *local = *new;
            }
        }
        self.locals = kept.into_iter().map(|(ty, _)| ty).collect();
    }
}

/// Whether an instruction leaves 0 or 1.
fn is_bool(instruction: &I) -> bool {
    use I::{
        F32Eq, F32Ge, F32Gt, F32Le, F32Lt, F32Ne, F64Eq, F64Ge, F64Gt, F64Le, F64Lt, F64Ne, I32Eq,
        I32Eqz, I32GeS, I32GeU, I32GtS, I32GtU, I32LeS, I32LeU, I32LtS, I32LtU, I32Ne, I64Eq,
        I64Eqz, I64GeS, I64GeU, I64GtS, I64GtU, I64LeS, I64LeU, I64LtS, I64LtU, I64Ne,
    };
    matches!(
        instruction,
        F32Eq
            | F32Ge
            | F32Gt
            | F32Le
            | F32Lt
            | F32Ne
            | F64Eq
            | F64Ge
            | F64Gt
            | F64Le
            | F64Lt
            | F64Ne
            | I32Eq
            | I32Eqz
            | I32GeS
            | I32GeU
            | I32GtS
            | I32GtU
            | I32LeS
            | I32LeU
            | I32LtS
            | I32LtU
            | I32Ne
            | I64Eq
            | I64Eqz
            | I64GeS
            | I64GeU
            | I64GtS
            | I64GtU
            | I64LeS
            | I64LeU
            | I64LtS
            | I64LtU
            | I64Ne
    )
}

/// What to use instead of the end of some code and an instruction that follows it, if that is
/// shorter. Removes that end.
fn shorter(code: &mut Vec<I<'static>>, next: &I<'static>) -> Option<Option<I<'static>>> {
    let before = code.len().checked_sub(2).map(|at| code[at].clone());
    let (count, new) = match (before, code.last()?, next) {
        (_, I::I32Const(1), I::I32LtU) => (1, Some(I::I32Eqz)),
        (_, I::I32Const(0), I::I32Eq) => (1, Some(I::I32Eqz)),
        (_, I::I64Const(0), I::I64Eq) => (1, Some(I::I64Eqz)),
        (Some(first), I::I32Const(0), I::I32Ne) if is_bool(&first) => (1, None),
        (Some(first), I::I32Const(1), I::I32Ne) if is_bool(&first) => (1, Some(I::I32Eqz)),
        (_, I::I32Const(1), I::I32Mul) | (_, I::I32Const(0), I::I32Add) => (1, None),
        (Some(I::I32Const(0)), I::LocalGet(local), I::I32Add) => (2, Some(I::LocalGet(*local))),
        (Some(I::I64Const(a)), I::I64Const(b), I::I64LtS) => {
            (2, Some(I::I32Const((a < *b) as i32)))
        }
        (Some(I::I64Const(a)), I::I64Const(b), I::I64GtS) => {
            (2, Some(I::I32Const((a > *b) as i32)))
        }
        (_, I::I32Const(value), I::I64ExtendI32U) => (1, Some(I::I64Const(*value as u32 as i64))),
        _ => return None,
    };
    code.truncate(code.len() - count);
    Some(new)
}

#[cfg(test)]
mod tests {
    use super::*;
    use wasm_encoder::{
        CodeSection, ExportKind, ExportSection, Function, FunctionSection, Module, TypeSection,
    };
    use wasmtime::{Config, Engine, Instance, Store};

    const PARAMS: u32 = 3;
    const LOCALS: u32 = 6;

    /// Writes random functions that end. (xorshift, so that failures can be repeated)
    struct Generator {
        random: u64,
        code: Vec<I<'static>>,
        /// Locals that count how often a loop runs.
        counters: u32,
    }

    impl Generator {
        fn below(&mut self, count: u64) -> u64 {
            self.random ^= self.random << 13;
            self.random ^= self.random >> 7;
            self.random ^= self.random << 17;
            self.random % count
        }

        fn local(&mut self) -> u32 {
            self.below((PARAMS + LOCALS) as u64) as u32
        }

        fn value(&mut self, depth: u32) {
            match self.below(if depth == 0 { 2 } else { 7 }) {
                0 => {
                    let value = [0, 1, 2, -1, 1000][self.below(5) as usize];
                    self.code.push(I::I32Const(value));
                }
                1 | 2 => {
                    let local = self.local();
                    self.code.push(I::LocalGet(local));
                }
                3 => {
                    self.value(depth - 1);
                    let local = self.local();
                    self.code.push(I::LocalTee(local));
                }
                4 => {
                    self.value(depth - 1);
                    self.code.push(I::If(BlockType::Result(ValType::I32)));
                    self.value(depth - 1);
                    self.code.push(I::Else);
                    self.value(depth - 1);
                    self.code.push(I::End);
                }
                _ => {
                    self.value(depth - 1);
                    self.value(depth - 1);
                    let all =
                        [I::I32Add, I::I32Mul, I::I32Eq, I::I32Ne, I::I32LtU, I::I32LtS, I::I32Xor];
                    let own = self.below(all.len() as u64) as usize;
                    self.code.push(all[own].clone());
                }
            }
        }

        /// `out` is how many blocks lead to one that can be left.
        fn steps(&mut self, depth: u32, out: Option<u32>) {
            for _ in 0..=self.below(4) {
                match self.below(if depth == 0 { 4 } else { 8 }) {
                    0 | 1 => {
                        self.value(2);
                        let local = self.local();
                        self.code.push(I::LocalSet(local));
                    }
                    2 => {
                        let count = 2 + self.below(3);
                        (0..count).for_each(|_| self.value(0));
                        for _ in 0..count {
                            let local = self.local();
                            self.code.push(I::LocalSet(local));
                        }
                    }
                    3 => {
                        self.value(1);
                        self.code.push(match out {
                            Some(out) => I::BrIf(out),
                            None => I::Drop,
                        });
                    }
                    4 | 5 => {
                        self.value(1);
                        self.code.push(I::If(BlockType::Empty));
                        self.steps(depth - 1, out.map(|out| out + 1));
                        if self.below(2) == 0 {
                            self.code.push(I::Else);
                            self.steps(depth - 1, out.map(|out| out + 1));
                        }
                        self.code.push(I::End);
                    }
                    6 => {
                        self.code.push(I::Block(BlockType::Empty));
                        self.steps(depth - 1, Some(0));
                        self.code.push(I::End);
                    }
                    _ => {
                        let counter = PARAMS + LOCALS + self.counters;
                        self.counters += 1;
                        self.code.extend([I::I32Const(3), I::LocalSet(counter)]);
                        self.code.push(I::Loop(BlockType::Empty));
                        self.steps(depth - 1, out.map(|out| out + 1));
                        self.code.extend([I::LocalGet(counter), I::I32Const(-1), I::I32Add]);
                        self.code.extend([I::LocalTee(counter), I::BrIf(0), I::End]);
                    }
                }
            }
        }
    }

    fn run(engine: &Engine, body: &Body, args: (i32, i32, i32)) -> i32 {
        let mut module = Module::new();
        let mut types = TypeSection::new();
        types.ty().function([ValType::I32; PARAMS as usize], [ValType::I32]);
        module.section(&types);
        let mut functions = FunctionSection::new();
        functions.function(0);
        module.section(&functions);
        let mut exports = ExportSection::new();
        exports.export("f", ExportKind::Func, 0);
        module.section(&exports);
        let mut function = Function::new_with_locals_types(body.locals.clone());
        for instruction in body.instructions.iter().chain([&I::End]) {
            function.instruction(instruction);
        }
        let mut code = CodeSection::new();
        code.function(&function);
        module.section(&code);
        let module = wasmtime::Module::new(engine, module.finish()).unwrap();
        let mut store = Store::new(engine, ());
        let instance = Instance::new(&mut store, &module, &[]).unwrap();
        instance.get_typed_func(&mut store, "f").unwrap().call(&mut store, args).unwrap()
    }

    #[test]
    fn functions_do_the_same_as_before() {
        let engine = Engine::new(&Config::new()).unwrap();
        let (mut before, mut after) = (0, 0);
        for seed in 1..=1500_u64 {
            let random = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
            let mut generator = Generator { random, code: Vec::new(), counters: 0 };
            generator.steps(4, None);
            for local in 0..PARAMS + LOCALS {
                generator.code.extend([I::LocalGet(local), I::I32Const(31)]);
            }
            for _ in 0..PARAMS + LOCALS {
                generator.code.extend([I::I32Mul, I::I32Xor]);
            }
            // The first value has nothing to be combined with.
            generator.code.insert(0, I::I32Const(7));
            let mut body = Body::new(None, true);
            body.params = PARAMS;
            body.locals = vec![ValType::I32; (LOCALS + generator.counters) as usize];
            body.instructions = generator.code;
            let args = [(0, 0, 0), (1, 2, 3), (-1, 1000, 7)];
            let expected = args.map(|args| run(&engine, &body, args));
            before += body.instructions.len();
            body.tidy(&[ValType::I32; PARAMS as usize]);
            after += body.instructions.len();
            assert_eq!(args.map(|args| run(&engine, &body, args)), expected, "seed {seed}");
        }
        assert!(after < before);
    }
}
