//! Functions that a module has once for each type that needs them.

use super::*;
use crate::runtime::layout::block;

/// The distance from a block's count to its payload.
const TO_COUNT: i32 = block::TO_COUNT as i32;

/// How to compare two values.
#[derive(Clone, Copy)]
pub(in crate::emit) struct Equality {
    /// Whether NaN is equal to itself, as it is for keys.
    pub(in crate::emit) as_keys: bool,
    /// Whether nothing is left to do after it.
    pub(in crate::emit) tail: bool,
}

impl Emitter<'_> {
    /// Pushes whether two values are equal, or calls the function that decides it.
    pub(in crate::emit) fn equal(
        &mut self,
        body: &mut Body,
        a: &At,
        b: &At,
        ty: &Type,
        how: Equality,
    ) {
        let Equality { as_keys, tail } = how;
        match ty {
            Type::Prim(Prim::Unit) => body.push(I::I32Const(1)),
            Type::Con(Con::Atom | Con::Weak, _) => {
                self.load(body, a, ty);
                self.load(body, b, ty);
                body.push(I::I32Eq);
            }
            Type::Prim(prim) => {
                self.load(body, a, ty);
                self.load(body, b, ty);
                if as_keys && prim.is_float() {
                    let flat = self.flat(ty);
                    let (b, a) = (body.pop(&flat), body.pop(&flat));
                    let ne = crate::emit::scalar::compare(Op::Ne, *prim);
                    body.extend([a[0].0.clone(), b[0].0.clone()]);
                    body.push(crate::emit::scalar::compare(Op::Eq, *prim));
                    body.extend([a[0].0.clone(), a[0].0.clone(), ne.clone()]);
                    body.extend([b[0].0.clone(), b[0].0.clone(), ne, I::I32And, I::I32Or]);
                    body.free_slots(a);
                    body.free_slots(b);
                    return;
                }
                body.push(crate::emit::scalar::compare(Op::Eq, *prim));
            }
            _ => {
                self.load(body, a, ty);
                self.load(body, b, ty);
                let as_keys = as_keys && self.has_floats(ty);
                let index = match ty {
                    Type::Con(Con::String, _) => self.runtime_function("bytes_equal"),
                    _ => self.function(Key::Equal(ty.clone(), as_keys)),
                };
                body.push(if tail { I::ReturnCall(index) } else { I::Call(index) });
            }
        }
    }

    /// Adds a value to the hash on the stack. Equal values, even as keys, change it alike.
    pub(in crate::emit) fn hash(&mut self, body: &mut Body, at: &At, ty: &Type, tail: bool) {
        if *ty == Type::UNIT {
            return;
        }
        self.load(body, at, ty);
        let index = match ty {
            Type::Prim(prim) => {
                match val_type(*prim).unwrap() {
                    ValType::I32 => body.push(I::I64ExtendI32U),
                    ValType::I64 => {}
                    float => {
                        // All NaNs are the same key, as are both zeros.
                        if float == ValType::F32 {
                            body.push(I::F64PromoteF32);
                        }
                        let value = body.temp(ValType::F64);
                        body.extend([I::F64Const(0.0.into()), I::F64Add, I::LocalTee(value)]);
                        body.push(I::I64ReinterpretF64);
                        body.extend([I::I64Const(f64::NAN.to_bits() as i64), I::LocalGet(value)]);
                        body.extend([I::LocalGet(value), I::F64Eq, I::Select]);
                        body.free.push((ValType::F64, value));
                    }
                }
                self.runtime_function("mix")
            }
            Type::Con(Con::Atom | Con::Weak, _) => {
                body.push(I::I64ExtendI32U);
                self.runtime_function("mix")
            }
            Type::Con(Con::String, _) => self.runtime_function("mix_bytes"),
            _ => self.function(Key::Hash(ty.clone())),
        };
        body.push(if tail { I::ReturnCall(index) } else { I::Call(index) });
    }

    pub(in crate::emit) fn has_floats(&self, ty: &Type) -> bool {
        [Prim::F32, Prim::F64].into_iter().any(|float| self.reaches(ty, &float.into()))
    }

    pub(in crate::emit) fn is_map_node(&self, ty: &Type) -> bool {
        matches!(ty, Type::Con(Con::Named(named), _)
            if self.state.core_def("MapNode") == Some(self.state.type_def(named.id).def))
    }

    /// Returns from a function whether the fields of a case are equal, except for one that
    /// doesn't count.
    pub(in crate::emit) fn equal_fields(
        &mut self,
        body: &mut Body,
        (a, b): (&At, &At),
        cases: &Cases,
        case: usize,
        (ignored, as_keys): (Option<usize>, bool),
    ) {
        let mut temps = Vec::new();
        let fields = &cases.cases[case];
        for (index, slot) in fields.iter().enumerate().filter(|(i, _)| Some(*i) != ignored) {
            let [a, b] = [a, b].map(|at| self.field(body, at, cases, (case, index), &mut temps));
            let last = index + 1 == fields.len();
            self.equal(body, &a, &b, &slot.ty, Equality { as_keys, tail: last });
            if !last {
                body.extend([
                    I::I32Eqz,
                    I::If(BlockType::Empty),
                    I::I32Const(0),
                    I::Return,
                    I::End,
                ]);
            }
        }
        if fields.is_empty() {
            body.push(I::I32Const(1));
        }
        body.push(I::Return);
        temps.into_iter().for_each(|temp| body.free_word(temp));
    }

    /// Allocates the items of an array or string, returning a local with the address.
    pub(in crate::emit) fn new_items(
        &mut self,
        body: &mut Body,
        ty: &Type,
        count: u32,
        size: u32,
    ) -> u32 {
        let tag = self.tag(ty);
        body.extend([I::LocalGet(count), I::I32Const(size as i32), I::I32Const(tag)]);
        self.runtime_call(body, "alloc_items");
        let address = body.temp(ValType::I32);
        body.push(I::LocalSet(address));
        address
    }

    /// Adds references for items that were copied.
    pub(in crate::emit) fn retain_items(
        &mut self,
        body: &mut Body,
        item: Option<&Type>,
        address: u32,
        count: u32,
    ) {
        if let Some(item) = item.filter(|item| self.layouts().is_counted(item)) {
            body.extend([I::LocalGet(address), I::LocalGet(count)]);
            self.call(body, Key::RetainItems(item.clone()));
        }
    }

    /// Runs `emit` for each item of an array, giving it the item's address.
    pub(in crate::emit) fn each_item(
        &mut self,
        body: &mut Body,
        (array, count, size): (u32, u32, u32),
        emit: impl FnOnce(&mut Self, &mut Body, u32),
    ) {
        let (index, address) = (body.new_local(ValType::I32), body.new_local(ValType::I32));
        body.extend([I::I32Const(0), I::LocalSet(index), I::Block(BlockType::Empty)]);
        body.extend([I::Loop(BlockType::Empty), I::LocalGet(index), I::LocalGet(count)]);
        body.extend([I::I32GeU, I::BrIf(1)]);
        body.item_address(array, index, size);
        body.push(I::LocalSet(address));
        emit(self, body, address);
        body.extend([I::LocalGet(index), I::I32Const(1), I::I32Add, I::LocalSet(index)]);
        body.extend([I::Br(0), I::End, I::End]);
    }

    /// Whether a value of one type can lead to one of the other.
    pub(in crate::emit) fn reaches(&self, from: &Type, to: &Type) -> bool {
        let (mut seen, mut open) = (HashSet::new(), vec![from.clone()]);
        while let Some(ty) = open.pop() {
            if ty == *to {
                return true;
            }
            match &ty {
                Type::Con(Con::Fn, _) | Type::Prim(_) | Type::Var(_) => {}
                _ if self.state.dynamic_protocol(&ty).is_some() => {}
                Type::Con(Con::Named(_), _) if !seen.insert(ty.clone()) => {}
                Type::Con(Con::Named(_), _) => {
                    let cases = self.layouts().cases(&ty).unwrap().cases;
                    open.extend(cases.into_iter().flatten().map(|slot| slot.ty));
                }
                Type::Con(_, parts) => open.extend(parts.iter().cloned()),
            }
        }
        false
    }

    /// Compiles a helper function, returning its type and body.
    pub(in crate::emit) fn helper(&mut self, key: &Key) -> (u32, Body) {
        let word = ValType::I32;
        let get = |local| (I::LocalGet(local), ValType::I32);
        match key {
            Key::Load(ty) => {
                let results = self.flat(ty);
                let (index, mut body) = self.new_function(vec![word], results.clone());
                let cases = self.layouts().cases(ty).unwrap();
                let at = At::Memory(0, 0);
                let locals: Vec<_> = results.iter().map(|ty| body.new_local(*ty)).collect();
                self.push_tag(&mut body, &at, &cases);
                body.push(I::LocalSet(locals[0]));
                let has_fields = |_: &Self, case: usize| !cases.cases[case].is_empty();
                self.each_case(&mut body, locals[0], &cases, has_fields, |this, body, case| {
                    let offsets = this.layouts().offsets(&cases, case);
                    let mut next = 1;
                    for (slot, offset) in cases.cases[case].iter().zip(offsets) {
                        match slot.boxed {
                            true => body.extend([I::LocalGet(0), load_word(offset)]),
                            false => this.load(body, &At::Memory(0, offset), &slot.ty),
                        }
                        let flat = this.layouts().flat_slot(slot);
                        for (i, from) in flat.iter().enumerate().rev() {
                            body.coerce(*from, results[next + i]);
                            body.push(I::LocalSet(locals[next + i]));
                        }
                        next += flat.len();
                    }
                });
                body.extend(locals.into_iter().map(I::LocalGet));
                (index, body)
            }
            Key::Store(ty) => {
                let flat = self.flat(ty);
                let params = [word].into_iter().chain(flat.iter().copied()).collect();
                let (index, mut body) = self.new_function(params, Vec::new());
                let cases = self.layouts().cases(ty).unwrap();
                body.extend([I::LocalGet(0), I::LocalGet(1)]);
                body.push(match cases.tag {
                    1 => I::I32Store8(mem(0, 0)),
                    2 => I::I32Store16(mem(0, 1)),
                    _ => store_word(0),
                });
                let slots = parameters(&flat[1..], 2);
                let has_fields = |_: &Self, case: usize| !cases.cases[case].is_empty();
                self.each_case(&mut body, 1, &cases, has_fields, |this, body, case| {
                    this.store_fields(body, (0, 0), &slots, &cases, case);
                });
                (index, body)
            }
            Key::Drop(ty) | Key::Retain(ty) => {
                let drop = matches!(key, Key::Drop(_));
                let flat = self.flat(ty);
                let (index, mut body) = self.new_function(flat.clone(), Vec::new());
                let cases = self.layouts().cases(ty).unwrap();
                if cases.tag == 0 {
                    self.count_fields(&mut body, &parameters(&flat, 0), &cases, 0, drop);
                    return (index, body);
                }
                let slots = parameters(&flat[1..], 1);
                let is_counted = |this: &Self, case| this.is_case_counted(&cases, case);
                self.each_case(&mut body, 0, &cases, is_counted, |this, body, case| {
                    this.count_fields(body, &slots, &cases, case, drop);
                });
                (index, body)
            }
            Key::Release(ty) => {
                let flat = self.flat(ty);
                let (index, mut body) = self.new_function(flat.clone(), Vec::new());
                self.drop(&mut body, &parameters(&flat, 0), ty);
                (index, body)
            }
            Key::Box(ty) => {
                let flat = self.flat(ty);
                let (index, mut body) = self.new_function(flat.clone(), vec![word]);
                let address = body.new_local(word);
                let tag = self.tag(ty);
                body.extend([
                    I::I32Const(self.layouts().size_align(ty).0 as i32),
                    I::I32Const(tag),
                ]);
                self.runtime_call(&mut body, "alloc");
                body.push(I::LocalSet(address));
                self.store(&mut body, (address, 0), &parameters(&flat, 0), ty);
                body.push(I::LocalGet(address));
                (index, body)
            }
            Key::DropBox(ty) => {
                let (index, mut body) = self.new_function(vec![word], Vec::new());
                self.counted_drop(&mut body, key, |this, body| {
                    this.load(body, &At::Memory(0, 0), ty);
                    let value = body.pop(&this.flat(ty));
                    body.push(I::LocalGet(0));
                    this.counted_call(body, "free");
                    this.drop(body, &value, ty);
                });
                (index, body)
            }
            Key::OpenBox(ty) => {
                let flat = self.flat(ty);
                let (index, mut body) = self.new_function(vec![word], flat.clone());
                self.load(&mut body, &At::Memory(0, 0), ty);
                let value = body.pop(&flat);
                body.push(I::LocalGet(0));
                self.counted_call(&mut body, "release");
                body.extend([I::If(BlockType::Empty), I::LocalGet(0)]);
                self.counted_call(&mut body, "free");
                body.push(I::Else);
                self.retain(&mut body, &value, ty);
                body.push(I::End);
                body.push_slots(&value, &flat);
                (index, body)
            }
            Key::DropResource(ty) => {
                let (index, mut body) = self.new_function(vec![word], Vec::new());
                self.counted_drop(&mut body, key, |this, body| this.drop_resource(body, ty));
                (index, body)
            }
            Key::DropEnv => {
                let (index, mut body) = self.new_function(vec![word], Vec::new());
                self.counted_drop(&mut body, key, |this, body| {
                    // Without references, the block is all there is to free.
                    body.extend([I::LocalGet(0), load_word(0), I::If(BlockType::Empty)]);
                    body.extend([I::LocalGet(0), I::LocalGet(0), load_word(0)]);
                    let type_index = this.type_index(vec![word], Vec::new());
                    this.uses_table = true;
                    body.push(I::CallIndirect { type_index, table_index: 0 });
                    body.extend([I::Else, I::LocalGet(0)]);
                    this.counted_call(body, "free");
                    body.push(I::End);
                });
                (index, body)
            }
            Key::DropCaptures(types) => {
                let (index, mut body) = self.new_function(vec![word], Vec::new());
                let (_, cases) = env_type(types);
                let offsets = self.layouts().offsets(&cases, 0);
                let mut values = Vec::new();
                for (ty, offset) in types.iter().zip(&offsets[1..]) {
                    if self.layouts().is_counted(ty) {
                        self.load(&mut body, &At::Memory(0, *offset), ty);
                        values.push((body.pop(&self.flat(ty)), ty));
                    }
                }
                body.push(I::LocalGet(0));
                self.counted_call(&mut body, "free");
                for (value, ty) in values {
                    self.drop(&mut body, &value, ty);
                }
                (index, body)
            }
            Key::DropGuard(ty) => {
                let (index, mut body) = self.new_function(vec![word], Vec::new());
                let (_, cases) = env_type(std::slice::from_ref(ty));
                let offset = self.layouts().offsets(&cases, 0)[1];
                self.load(&mut body, &At::Memory(0, offset), ty);
                let function = body.pop(&self.flat(ty));
                body.push(I::LocalGet(0));
                self.counted_call(&mut body, "free");
                body.extend([function[1].0.clone(), function[0].0.clone()]);
                let type_index = self.type_index(vec![word], Vec::new());
                self.uses_table = true;
                body.push(I::CallIndirect { type_index, table_index: 0 });
                (index, body)
            }
            Key::DropArray(ty) => self.drop_array(key, ty),
            Key::RetainItems(item) => {
                let (index, mut body) = self.new_function(vec![word; 2], Vec::new());
                let size = self.layouts().size_align(item).0;
                self.each_item(&mut body, (0, 1, size), |this, body, address| {
                    this.load(body, &At::Memory(address, 0), item);
                    let value = body.pop(&this.flat(item));
                    this.retain(body, &value, item);
                });
                (index, body)
            }
            Key::Conj(ty) => {
                let item = is_array(ty).unwrap();
                let flat = self.flat(item);
                let params = [word, word].into_iter().chain(flat.iter().copied()).collect();
                let (index, mut body) = self.new_function(params, vec![word; 2]);
                let size = self.layouts().size_align(item).0;
                let (needed, new) = (body.new_local(word), body.new_local(word));
                let byte_size = [I::I32Const(size as i32), I::I32Mul];
                body.extend([I::LocalGet(1), I::I32Const(1), I::I32Add, I::LocalSet(needed)]);
                // Nothing else can see the array if this is the only reference.
                body.extend([I::LocalGet(0), I::I32Const(TO_COUNT), I::I32Sub, load_word(0)]);
                body.extend([I::I32Const(1), I::I32Eq, I::If(BlockType::Result(word))]);
                body.push(I::LocalGet(0));
                self.runtime_call(&mut body, "capacity");
                body.push(I::LocalGet(needed));
                body.extend(byte_size.clone());
                body.extend([I::I32GeU, I::Else, I::I32Const(0), I::End, I::I32Eqz]);
                body.push(I::If(BlockType::Empty));
                let tag = self.tag(ty);
                body.extend([I::LocalGet(0), I::LocalGet(needed)]);
                body.extend([I::I32Const(size as i32), I::I32Const(tag)]);
                self.runtime_call(&mut body, "grow_items");
                body.extend([I::LocalTee(new), I::LocalGet(0), I::LocalGet(1)]);
                body.extend(byte_size);
                body.push(I::MemoryCopy { src_mem: 0, dst_mem: 0 });
                self.replace_array(&mut body, item, new);
                body.push(I::End);
                body.item_address(0, 1, size);
                body.push(I::LocalSet(new));
                self.store(&mut body, (new, 0), &parameters(&flat, 2), item);
                body.extend([I::LocalGet(0), I::LocalGet(needed)]);
                (index, body)
            }
            Key::Append(ty) => {
                let item = is_array(ty).unwrap();
                let (index, mut body) = self.new_function(vec![word; 4], vec![word; 2]);
                let size = self.layouts().size_align(item).0;
                let (count, new) = (body.new_local(word), body.new_local(word));
                let byte_size = [I::I32Const(size as i32), I::I32Mul];
                body.extend([I::LocalGet(1), I::LocalGet(3)]);
                self.runtime_call(&mut body, "add_sizes");
                body.push(I::LocalSet(count));
                // As for `Conj`.
                body.extend([I::LocalGet(0), I::I32Const(TO_COUNT), I::I32Sub, load_word(0)]);
                body.extend([I::I32Const(1), I::I32Eq, I::If(BlockType::Result(word))]);
                body.push(I::LocalGet(0));
                self.runtime_call(&mut body, "capacity");
                body.push(I::I64ExtendI32U);
                body.extend([I::LocalGet(count), I::I64ExtendI32U]);
                body.extend([I::I64Const(size.into()), I::I64Mul]);
                body.extend([I::I64GeU, I::Else, I::I32Const(0), I::End, I::I32Eqz]);
                body.push(I::If(BlockType::Empty));
                let tag = self.tag(ty);
                body.extend([I::LocalGet(0), I::LocalGet(count)]);
                body.extend([I::I32Const(size as i32), I::I32Const(tag)]);
                self.runtime_call(&mut body, "grow_items");
                body.extend([I::LocalTee(new), I::LocalGet(0), I::LocalGet(1)]);
                body.extend(byte_size.clone());
                body.push(I::MemoryCopy { src_mem: 0, dst_mem: 0 });
                self.replace_array(&mut body, item, new);
                body.push(I::End);
                body.item_address(0, 1, size);
                body.extend([I::LocalTee(new), I::LocalGet(2), I::LocalGet(3)]);
                body.extend(byte_size);
                body.push(I::MemoryCopy { src_mem: 0, dst_mem: 0 });
                self.retain_items(&mut body, Some(item), new, 3);
                body.extend([I::LocalGet(0), I::LocalGet(count)]);
                (index, body)
            }
            Key::Unique(ty) => {
                let item = is_array(ty).unwrap();
                let (index, mut body) = self.new_function(vec![word; 2], vec![word]);
                let size = self.layouts().size_align(item).0;
                body.extend([I::LocalGet(0), I::I32Const(TO_COUNT), I::I32Sub, load_word(0)]);
                body.extend([I::I32Const(1), I::I32Ne, I::If(BlockType::Empty)]);
                let new = self.new_items(&mut body, ty, 1, size);
                body.extend([I::LocalGet(new), I::LocalGet(0), I::LocalGet(1)]);
                body.extend([I::I32Const(size as i32), I::I32Mul]);
                body.push(I::MemoryCopy { src_mem: 0, dst_mem: 0 });
                self.replace_array(&mut body, item, new);
                body.extend([I::End, I::LocalGet(0)]);
                (index, body)
            }
            Key::Hash(ty) => {
                let flat = self.flat(ty);
                let params = [ValType::I64].into_iter().chain(flat.iter().copied()).collect();
                let (index, mut body) = self.new_function(params, vec![ValType::I64]);
                if let Some(item) = is_array(ty) {
                    let size = self.layouts().size_align(item).0;
                    body.extend([I::LocalGet(0), I::LocalGet(2), I::I64ExtendI32U]);
                    self.runtime_call(&mut body, "mix");
                    body.push(I::LocalSet(0));
                    self.each_item(&mut body, (1, 2, size), |this, body, address| {
                        body.push(I::LocalGet(0));
                        this.hash(body, &At::Memory(address, 0), item, false);
                        body.push(I::LocalSet(0));
                    });
                    body.push(I::LocalGet(0));
                    return (index, body);
                }
                let cases = self.layouts().cases(ty).unwrap();
                let at = At::Slots(parameters(&flat, 1));
                if self.is_map_node(ty) {
                    // The order of entries whose keys have the same hash doesn't matter.
                    let item = is_array(&cases.cases[0][2].ty).unwrap().clone();
                    let size = self.layouts().size_align(&item).0;
                    let sum = body.new_local(ValType::I64);
                    body.extend([I::LocalGet(1), I::LocalGet(2), I::I32Or, I::I32Eqz]);
                    body.push(I::If(BlockType::Empty));
                    self.each_item(&mut body, (3, 4, size), |this, body, address| {
                        body.extend([I::LocalGet(sum), I::I64Const(0)]);
                        this.hash(body, &At::Memory(address, 0), &item, false);
                        body.extend([I::I64Add, I::LocalSet(sum)]);
                    });
                    body.extend([I::LocalGet(0), I::LocalGet(sum)]);
                    self.runtime_call(&mut body, "mix");
                    body.extend([I::Return, I::End]);
                }
                if cases.tag != 0 {
                    body.extend([I::LocalGet(0), I::LocalGet(1), I::I64ExtendI32U]);
                    self.runtime_call(&mut body, "mix");
                    body.push(I::LocalSet(0));
                }
                let ignored = self.state.is_syntax(ty).then_some(SPAN_FIELD);
                let hash_fields = |this: &mut Self, body: &mut Body, case: usize| {
                    let mut temps = Vec::new();
                    let fields = &cases.cases[case];
                    body.push(I::LocalGet(0));
                    for (i, slot) in fields.iter().enumerate().filter(|(i, _)| Some(*i) != ignored)
                    {
                        // The hash so far is on the stack.
                        body.push(I::LocalSet(0));
                        let at = this.field(body, &at, &cases, (case, i), &mut temps);
                        body.push(I::LocalGet(0));
                        this.hash(body, &at, &slot.ty, i + 1 == fields.len());
                    }
                    body.push(I::Return);
                    temps.into_iter().for_each(|temp| body.free_word(temp));
                };
                if cases.tag == 0 {
                    hash_fields(self, &mut body, 0);
                    // Nothing comes here, but the function needs a result.
                    body.push(I::Unreachable);
                    return (index, body);
                }
                let has_fields = |_: &Self, case: usize| !cases.cases[case].is_empty();
                self.each_case(&mut body, 1, &cases, has_fields, hash_fields);
                body.push(I::LocalGet(0));
                (index, body)
            }
            Key::EqualEntries(item, as_keys) => {
                let (index, mut body) = self.new_function(vec![word; 5], vec![word]);
                let size = self.layouts().size_align(item).0;
                let cases = self.layouts().cases(item).unwrap();
                body.extend([I::LocalGet(1), I::LocalGet(3), I::I32Ne, I::If(BlockType::Empty)]);
                body.extend([I::I32Const(0), I::Return, I::End]);
                if *as_keys || !self.has_floats(item) {
                    body.extend([I::LocalGet(0), I::LocalGet(2), I::I32Eq]);
                    body.extend([I::If(BlockType::Empty), I::I32Const(1), I::Return, I::End]);
                }
                let other = body.new_local(word);
                self.each_item(&mut body, (0, 1, size), |this, body, address| {
                    // Look at the entry in the same place, or at all of them.
                    body.extend([I::LocalGet(4), I::If(BlockType::Result(word)), I::LocalGet(2)]);
                    body.extend([I::Else, I::LocalGet(address), I::LocalGet(0), I::I32Sub]);
                    body.extend([I::LocalGet(2), I::I32Add, I::End, I::LocalSet(other)]);
                    body.extend([I::Block(BlockType::Empty), I::Loop(BlockType::Empty)]);
                    for (i, slot) in cases.cases[0].iter().enumerate() {
                        let mut temps = Vec::new();
                        let [a, b] = [address, other].map(|at| {
                            this.field(body, &At::Memory(at, 0), &cases, (0, i), &mut temps)
                        });
                        let how = Equality { as_keys: *as_keys || i == 0, tail: false };
                        this.equal(body, &a, &b, &slot.ty, how);
                        temps.into_iter().for_each(|temp| body.free_word(temp));
                        if i == 0 {
                            body.push(I::If(BlockType::Result(word)));
                        }
                    }
                    body.extend([I::Else, I::I32Const(0), I::End, I::BrIf(1)]);
                    body.extend([I::LocalGet(other), I::I32Const(size as i32), I::I32Add]);
                    body.extend([I::LocalTee(other), I::LocalGet(2), I::LocalGet(3)]);
                    body.extend([I::I32Const(size as i32), I::I32Mul, I::I32Add, I::I32LtU]);
                    body.extend([I::LocalGet(4), I::I32And, I::BrIf(0)]);
                    body.extend([I::I32Const(0), I::Return, I::End, I::End]);
                });
                body.push(I::I32Const(1));
                (index, body)
            }
            Key::Equal(ty, as_keys) => {
                let as_keys = *as_keys;
                let flat = self.flat(ty);
                let params = flat.iter().chain(&flat).copied().collect();
                let (index, mut body) = self.new_function(params, vec![word]);
                let count = flat.len() as u32;
                if let Some(item) = is_array(ty) {
                    self.equal_arrays(&mut body, item, as_keys);
                    return (index, body);
                }
                let cases = self.layouts().cases(ty).unwrap();
                let a = At::Slots(parameters(&flat, 0));
                let b = At::Slots(parameters(&flat, count));
                if self.is_map_node(ty) {
                    // Entries whose keys have the same hash are in any order.
                    for field in [0, 1] {
                        body.extend([I::LocalGet(field), I::LocalGet(count + field), I::I32Ne]);
                        body.extend([I::If(BlockType::Empty), I::I32Const(0), I::Return, I::End]);
                    }
                    body.extend([2, 3, count + 2, count + 3].map(I::LocalGet));
                    body.extend([I::LocalGet(0), I::LocalGet(1), I::I32Or, I::I32Eqz]);
                    let item = is_array(&cases.cases[0][2].ty).unwrap().clone();
                    self.call(&mut body, Key::EqualEntries(item, as_keys));
                    body.extend([I::I32Eqz, I::If(BlockType::Empty), I::I32Const(0)]);
                    body.extend([I::Return, I::End]);
                    let children = &cases.cases[0][3];
                    let [a, b] = [&a, &b]
                        .map(|at| self.field(&mut body, at, &cases, (0, 3), &mut Vec::new()));
                    self.equal(&mut body, &a, &b, &children.ty, Equality { as_keys, tail: true });
                    return (index, body);
                }
                if cases.tag == 0 {
                    // Source that is written the same is equal, wherever it is.
                    let ignored = self.state.is_syntax(ty).then_some(SPAN_FIELD);
                    self.equal_fields(&mut body, (&a, &b), &cases, 0, (ignored, as_keys));
                    // Nothing comes here, but the function needs a result.
                    body.push(I::Unreachable);
                    return (index, body);
                }
                body.push_slots(&[get(0), get(count)], &[word; 2]);
                body.extend([I::I32Ne, I::If(BlockType::Empty), I::I32Const(0), I::Return, I::End]);
                let has_fields = |_: &Self, case: usize| !cases.cases[case].is_empty();
                self.each_case(&mut body, 0, &cases, has_fields, |this, body, case| {
                    this.equal_fields(body, (&a, &b), &cases, case, (None, as_keys));
                });
                body.push(I::I32Const(1));
                (index, body)
            }
            Key::Wrapper(owner, local, suspends) => self.wrapper(*owner, *local, *suspends),
            Key::Literal(literal, keep) => {
                let (index, mut body) = self.new_function(Vec::new(), vec![word]);
                let size = self.literals[*literal].len() as i32;
                let address = body.new_local(word);
                let global = keep.then(|| self.module_global(key.clone()));
                if let Some(global) = global {
                    body.extend([I::GlobalGet(global), I::LocalTee(address), I::I32Eqz]);
                    body.push(I::If(BlockType::Empty));
                }
                let tag = self.tag(&Type::string());
                body.extend([I::I32Const(size), I::I32Const(tag)]);
                self.runtime_call(&mut body, "alloc");
                body.extend([I::LocalTee(address), I::I32Const(0), I::I32Const(size)]);
                body.push(I::MemoryInit { mem: 0, data_index: *literal as u32 });
                if let Some(global) = global {
                    // A count of zero keeps it forever.
                    body.extend([I::LocalGet(address), I::I32Const(TO_COUNT), I::I32Sub]);
                    body.extend([I::I32Const(0), store_word(0)]);
                    body.extend([I::LocalGet(address), I::GlobalSet(global), I::End]);
                }
                body.push(I::LocalGet(address));
                (index, body)
            }
            _ => unreachable!("not a helper"),
        }
    }

    /// Makes a copy of the array in the first two locals take its place there.
    pub(in crate::emit) fn replace_array(&mut self, body: &mut Body, item: &Type, new: u32) {
        let count = [I::LocalGet(0), I::I32Const(TO_COUNT), I::I32Sub, load_word(0)];
        body.extend(count);
        body.extend([I::I32Const(1), I::I32Eq, I::If(BlockType::Empty), I::LocalGet(0)]);
        // The items have moved.
        self.counted_call(body, "free");
        body.push(I::Else);
        self.retain_items(body, Some(item), new, 1);
        body.push(I::LocalGet(0));
        self.counted_call(body, "release");
        body.extend([I::Drop, I::End, I::LocalGet(new), I::LocalSet(0)]);
    }

    /// Gives up the reference in the first local. If it was the last one, `emit` frees
    /// the block and drops its contents.
    ///
    /// Contents can lead to more blocks of the same kind, as in a list. Those wait
    /// until `emit` is done, linked through their counts, so that the stack doesn't
    /// grow with the length of the list.
    pub(in crate::emit) fn counted_drop(
        &mut self,
        body: &mut Body,
        key: &Key,
        emit: impl FnOnce(&mut Self, &mut Body),
    ) {
        body.push(I::LocalGet(0));
        self.counted_call(body, "release");
        body.extend([I::I32Eqz, I::If(BlockType::Empty), I::Return, I::End]);
        if let Key::DropBox(ty) = key
            && let Some(offset) = self.layouts().weak_offset(ty)
        {
            // From now on, weak references find nothing.
            body.extend([I::LocalGet(0), I::I32Load8U(mem(offset, 0)), I::If(BlockType::Empty)]);
            body.extend([I::LocalGet(0), load_word(offset + 4), I::I32Const(0), store_word(0)]);
            body.push(I::End);
        }
        let (pending, busy) = self.drain(key);
        let link = |offset_of: I<'static>| [offset_of, I::I32Const(TO_COUNT), I::I32Sub];
        body.extend([I::GlobalGet(busy), I::If(BlockType::Empty)]);
        body.extend(link(I::LocalGet(0)));
        body.extend([I::GlobalGet(pending), store_word(0)]);
        body.extend([I::LocalGet(0), I::GlobalSet(pending), I::Return, I::End]);
        body.extend([I::I32Const(1), I::GlobalSet(busy), I::Loop(BlockType::Empty)]);
        emit(self, body);
        body.extend([I::GlobalGet(pending), I::LocalTee(0), I::If(BlockType::Empty)]);
        body.extend(link(I::LocalGet(0)));
        body.extend([load_word(0), I::GlobalSet(pending)]);
        // Leave the block as it was when it was released.
        body.extend(link(I::LocalGet(0)));
        body.extend([I::I32Const(1), store_word(0), I::Br(1), I::End, I::End]);
        body.extend([I::I32Const(0), I::GlobalSet(busy)]);
    }

    pub(in crate::emit) fn drop_array(&mut self, key: &Key, ty: &Type) -> (u32, Body) {
        let word = ValType::I32;
        let (index, mut body) = self.new_function(vec![word; 2], Vec::new());
        let item = is_array(ty).unwrap();
        let size = self.layouts().size_align(item).0;
        body.push(I::LocalGet(0));
        self.counted_call(&mut body, "release");
        body.extend([I::I32Eqz, I::If(BlockType::Empty), I::Return, I::End]);
        let items = |this: &mut Self, body: &mut Body| {
            this.each_item(body, (0, 1, size), |this, body, address| {
                this.load(body, &At::Memory(address, 0), item);
                let value = body.pop(&this.flat(item));
                this.drop(body, &value, item);
            });
            body.push(I::LocalGet(0));
            this.counted_call(body, "free");
        };
        if !self.reaches(item, ty) {
            items(self, &mut body);
            return (index, body);
        }
        // As for boxes, except that a waiting array needs a block for its length.
        let (pending, busy) = self.drain(key);
        let node = body.new_local(word);
        body.extend([I::GlobalGet(busy), I::If(BlockType::Empty), I::I32Const(12)]);
        let tag = self.tag(ty);
        body.push(I::I32Const(tag));
        self.runtime_call(&mut body, "alloc");
        body.extend([I::LocalTee(node), I::GlobalGet(pending), store_word(0)]);
        body.extend([I::LocalGet(node), I::LocalGet(0), store_word(4)]);
        body.extend([I::LocalGet(node), I::LocalGet(1), store_word(8)]);
        body.extend([I::LocalGet(node), I::GlobalSet(pending), I::Return, I::End]);
        body.extend([I::I32Const(1), I::GlobalSet(busy), I::Loop(BlockType::Empty)]);
        items(self, &mut body);
        body.extend([I::GlobalGet(pending), I::LocalTee(node), I::If(BlockType::Empty)]);
        body.extend([I::LocalGet(node), load_word(0), I::GlobalSet(pending)]);
        body.extend([I::LocalGet(node), load_word(4), I::LocalSet(0)]);
        body.extend([I::LocalGet(node), load_word(8), I::LocalSet(1), I::LocalGet(node)]);
        self.counted_call(&mut body, "free");
        body.extend([I::Br(1), I::End, I::End, I::I32Const(0), I::GlobalSet(busy)]);
        (index, body)
    }

    pub(in crate::emit) fn equal_arrays(&mut self, body: &mut Body, item: &Type, as_keys: bool) {
        let size = self.layouts().size_align(item).0;
        body.extend([I::LocalGet(1), I::LocalGet(3), I::I32Ne, I::If(BlockType::Empty)]);
        body.extend([I::I32Const(0), I::Return, I::End]);
        if as_keys || !self.has_floats(item) {
            // Trees share most of their nodes.
            body.extend([I::LocalGet(0), I::LocalGet(2), I::I32Eq, I::If(BlockType::Empty)]);
            body.extend([I::I32Const(1), I::Return, I::End]);
        }
        if matches!(item, Type::Prim(prim) if !prim.is_float()) {
            // Equal values have equal bytes.
            for local in [0, 1, 2, 3] {
                body.push(I::LocalGet(local));
                if local % 2 == 1 {
                    body.extend([I::I32Const(size as i32), I::I32Mul]);
                }
            }
            return self.runtime_call(body, "bytes_equal");
        }
        self.each_item(body, (0, 1, size), |this, body, address| {
            // The other item is as far from this one as the arrays are from each other.
            let other = body.new_local(ValType::I32);
            body.extend([I::LocalGet(address), I::LocalGet(0), I::I32Sub, I::LocalGet(2)]);
            body.extend([I::I32Add, I::LocalSet(other)]);
            this.equal(
                body,
                &At::Memory(address, 0),
                &At::Memory(other, 0),
                item,
                Equality { as_keys, tail: false },
            );
            body.extend([I::I32Eqz, I::If(BlockType::Empty), I::I32Const(0), I::Return, I::End]);
        });
        body.push(I::I32Const(1));
    }

    /// A function that can be called through a function value: it takes an environment
    /// after its arguments, and owns it.
    pub(in crate::emit) fn wrapper(
        &mut self,
        owner: Option<DefId>,
        local: Option<usize>,
        suspends: bool,
    ) -> (u32, Body) {
        let word = ValType::I32;
        let (params, captured, ret, callee) = match local {
            None => {
                let id = owner.unwrap();
                let signature = self.state.signature(id).clone();
                (signature.params, Vec::new(), signature.ret, Callee::Def(id))
            }
            Some(index) => {
                let code = self.lowering.code(owner);
                let function = &code.functions[index];
                let types = function.params.iter().map(|l| code.locals[l.0 as usize].clone());
                let mut captured: Vec<_> = types.collect();
                let params = captured.split_off(function.captures);
                (params, captured, function.ret.clone(), Callee::Local(index))
            }
        };
        let (code_owner, function) = match callee {
            Callee::Local(index) => (owner, index),
            Callee::Def(id) => (Some(id), 0),
        };
        let borrows: Vec<bool> = match self.session && matches!(callee, Callee::Def(_)) {
            true => vec![false; params.len()],
            false => (0..captured.len() + params.len())
                .map(|param| self.lowering.borrows(code_owner, function, param))
                .collect(),
        };
        // What the function borrows of the environment must stay until it is done.
        let keeps_env = borrows[..captured.len()].contains(&true);
        let flat: Vec<_> = params.iter().flat_map(|ty| self.flat(ty)).collect();
        let env = flat.len() as u32;
        let results = if suspends { vec![word] } else { self.flat(&ret) };
        // One that may suspend also takes its caller's frame.
        let extra = 1 + suspends as usize;
        let all = flat.iter().copied().chain(std::iter::repeat_n(word, extra)).collect();
        let (index, mut body) = self.new_function(all, results);
        body.owner = owner;
        if !captured.is_empty() {
            self.check(&mut body, I::LocalGet(env));
            let (_, cases) = env_type(&captured);
            let offsets = self.layouts().offsets(&cases, 0);
            for (index, (ty, offset)) in captured.iter().zip(&offsets[1..]).enumerate() {
                self.load(&mut body, &At::Memory(env, *offset), ty);
                if self.layouts().is_counted(ty) && !borrows[index] {
                    let types = self.flat(ty);
                    let value = body.pop(&types);
                    self.retain(&mut body, &value, ty);
                    body.push_slots(&value, &types);
                    body.free_slots(value);
                }
            }
            if !keeps_env {
                body.push(I::LocalGet(env));
                self.call(&mut body, Key::DropEnv);
            }
        }
        body.push_slots(&parameters(&flat, 0), &flat);
        match suspends {
            true => self.call_waiting(&mut body, callee, env + 1, &ret),
            false => self.call_function(&mut body, callee, !borrows.contains(&true)),
        }
        // What the function borrowed is this one's.
        let mut first = 0;
        for (ty, is_borrowed) in params.iter().zip(&borrows[captured.len()..]) {
            let types = self.flat(ty);
            if *is_borrowed {
                self.drop(&mut body, &parameters(&types, first), ty);
            }
            first += types.len() as u32;
        }
        if keeps_env {
            body.push(I::LocalGet(env));
            self.call(&mut body, Key::DropEnv);
        }
        (index, body)
    }

    /// Two globals for dropping blocks one after another: the blocks that wait, and
    /// whether a call is working on them.
    pub(in crate::emit) fn drain(&mut self, key: &Key) -> (u32, u32) {
        let first = self.module_global(key.clone());
        (first, first + 1)
    }
}
