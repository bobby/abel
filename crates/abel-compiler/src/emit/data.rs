//! Code for values with parts: records, variants, strings, arrays and functions.
//!
//! What a type needs is generated once per module, as helper functions that are named
//! by a [`Key`]. Helpers take values in their flat form.

use super::wit::Convert;
use super::{Body, Emitter, Key, Trap, val_type};
use crate::DefId;
use crate::ir::{Callee, Expr, ExprKind, Pattern, Place, Use};
use crate::layout::{Cases, align_to};
use crate::op::Op;
use crate::quote::SPAN_FIELD;
use crate::runtime::Runtime;
use crate::types::{Con, Prim, Type};
use crate::wit::Import;
use abel_syntax::Span;
use std::collections::HashSet;
use wasm_encoder::{BlockType, Instruction as I, MemArg, ValType};

/// A flat value that can be read again: how to get each part, and its type. Within a
/// variant's payload, that is the joined type of all cases.
pub(super) type Slots = Vec<(I<'static>, ValType)>;

/// Where a value or a part of one is.
#[derive(Clone)]
pub(super) enum At {
    Slots(Slots),
    /// An offset from an address in a local.
    Memory(u32, u32),
}

/// How to compare two values.
#[derive(Clone, Copy)]
struct Equality {
    /// Whether NaN is equal to itself, as it is for keys.
    as_keys: bool,
    /// Whether nothing is left to do after it.
    tail: bool,
}

/// The address that stands for every empty string, array and environment.
pub(super) const EMPTY: i32 = 24;

fn mem(offset: u32, align: u32) -> MemArg {
    MemArg { offset: offset.into(), align, memory_index: 0 }
}

fn load_word(offset: u32) -> I<'static> {
    I::I32Load(mem(offset, 2))
}

fn store_word(offset: u32) -> I<'static> {
    I::I32Store(mem(offset, 2))
}

fn load_prim(prim: Prim, offset: u32) -> I<'static> {
    match prim {
        Prim::S8 => I::I32Load8S(mem(offset, 0)),
        Prim::U8 | Prim::Bool => I::I32Load8U(mem(offset, 0)),
        Prim::S16 => I::I32Load16S(mem(offset, 1)),
        Prim::U16 => I::I32Load16U(mem(offset, 1)),
        Prim::S32 | Prim::U32 | Prim::Char => load_word(offset),
        Prim::S64 | Prim::U64 => I::I64Load(mem(offset, 3)),
        Prim::F32 => I::F32Load(mem(offset, 2)),
        Prim::F64 => I::F64Load(mem(offset, 3)),
        Prim::Unit => unreachable!("`unit` takes no memory"),
    }
}

fn store_prim(prim: Prim, offset: u32) -> I<'static> {
    match prim {
        Prim::S8 | Prim::U8 | Prim::Bool => I::I32Store8(mem(offset, 0)),
        Prim::S16 | Prim::U16 => I::I32Store16(mem(offset, 1)),
        Prim::S32 | Prim::U32 | Prim::Char => store_word(offset),
        Prim::S64 | Prim::U64 => I::I64Store(mem(offset, 3)),
        Prim::F32 => I::F32Store(mem(offset, 2)),
        Prim::F64 => I::F64Store(mem(offset, 3)),
        Prim::Unit => unreachable!("`unit` takes no memory"),
    }
}

pub(super) fn zero(ty: ValType) -> I<'static> {
    match ty {
        ValType::I64 => I::I64Const(0),
        ValType::F32 => I::F32Const(0.0.into()),
        ValType::F64 => I::F64Const(0.0.into()),
        _ => I::I32Const(0),
    }
}

fn is_array(ty: &Type) -> Option<&Type> {
    match ty {
        Type::Con(Con::Array, parts) => Some(&parts[0]),
        _ => None,
    }
}

/// The first number of a type. Smaller ones are reserved.
const FIRST_TAG: i32 = 8;

impl Body {
    /// Moves the value on the stack to locals that stay reserved until they are freed.
    pub(super) fn pop(&mut self, types: &[ValType]) -> Slots {
        let locals: Vec<_> = types.iter().map(|ty| self.temp(*ty)).collect();
        self.extend(locals.iter().rev().map(|local| I::LocalSet(*local)));
        locals.into_iter().map(I::LocalGet).zip(types.iter().copied()).collect()
    }

    pub(super) fn free_slots(&mut self, slots: Slots) {
        for (get, ty) in slots {
            if let I::LocalGet(local) = get {
                self.free.push((ty, local));
            }
        }
    }

    fn free_word(&mut self, local: u32) {
        self.free.push((ValType::I32, local));
    }

    /// Converts between the type of a part and the type it is held as in a variant.
    /// The bits are the same, extended with zeros.
    fn coerce(&mut self, from: ValType, to: ValType) {
        use ValType::{F32, F64, I32, I64};
        match (from, to) {
            _ if from == to => {}
            (F32, I32) => self.push(I::I32ReinterpretF32),
            (F32, I64) => self.extend([I::I32ReinterpretF32, I::I64ExtendI32U]),
            (F64, I64) => self.push(I::I64ReinterpretF64),
            (I32, I64) => self.push(I::I64ExtendI32U),
            (I32, F32) => self.push(I::F32ReinterpretI32),
            (I64, F32) => self.extend([I::I32WrapI64, I::F32ReinterpretI32]),
            (I64, F64) => self.push(I::F64ReinterpretI64),
            (I64, I32) => self.push(I::I32WrapI64),
            _ => unreachable!("{from:?} to {to:?}"),
        }
    }

    pub(super) fn push_slots(&mut self, slots: &[(I<'static>, ValType)], types: &[ValType]) {
        debug_assert_eq!(slots.len(), types.len());
        for ((get, from), to) in slots.iter().zip(types) {
            self.push(get.clone());
            self.coerce(*from, *to);
        }
    }

    /// The address of an item, for a base and an index in locals.
    fn item_address(&mut self, base: u32, index: u32, size: u32) {
        self.extend([I::LocalGet(base), I::LocalGet(index), I::I32Const(size as i32)]);
        self.extend([I::I32Mul, I::I32Add]);
    }
}

impl Emitter<'_> {
    pub(super) fn runtime_call(&mut self, body: &mut Body, name: &str) {
        let index = self.runtime_function(name);
        body.push(I::Call(index));
    }

    /// Calls a function that has another version for checked builds.
    pub(super) fn counted_call(&mut self, body: &mut Body, name: &str) {
        match self.options.checked {
            true => self.runtime_call(body, &format!("checked_{name}")),
            false => self.runtime_call(body, name),
        }
    }

    /// In checked builds, traps if the block of a pointer has been freed.
    fn check(&mut self, body: &mut Body, pointer: I<'static>) {
        if self.options.checked {
            body.push(pointer);
            self.runtime_call(body, "check");
        }
    }

    fn call(&mut self, body: &mut Body, key: Key) {
        let index = self.function(key);
        body.push(I::Call(index));
    }

    /// A number that names a type in the header of its blocks.
    pub(super) fn tag(&mut self, ty: &Type) -> i32 {
        self.tag_named(ty.to_string())
    }

    pub(super) fn tag_named(&mut self, name: String) -> i32 {
        // Nothing reads it in a finished component.
        if !self.session && !self.options.checked {
            return FIRST_TAG;
        }
        // FNV-1a. The first numbers are reserved.
        let hash = name.bytes().fold(0x811c_9dc5u32, |h, b| (h ^ b as u32).wrapping_mul(16777619));
        let tag = ((hash >> 8) ^ (hash & 0xff)).max(FIRST_TAG as u32);
        self.tags.insert(tag, name);
        tag as i32
    }

    /// The flat values of a field, or its address if it is boxed.
    fn part(&self, slots: &Slots, cases: &Cases, (case, index): (usize, usize)) -> Slots {
        let length = |slot| self.layouts().flat_slot(slot).len();
        let fields = &cases.cases[case];
        let before: usize = fields[..index].iter().map(length).sum();
        let start = (cases.tag > 0) as usize + before;
        slots[start..start + length(&fields[index])].to_vec()
    }

    /// Finds a field of a value. Addresses that had to be read are added to `temps`.
    fn field(
        &mut self,
        body: &mut Body,
        at: &At,
        cases: &Cases,
        (case, index): (usize, usize),
        temps: &mut Vec<u32>,
    ) -> At {
        let slot = &cases.cases[case][index];
        let found = match at {
            At::Slots(slots) => At::Slots(self.part(slots, cases, (case, index))),
            At::Memory(base, offset) => {
                At::Memory(*base, offset + self.layouts().offsets(cases, case)[index])
            }
        };
        if !slot.boxed {
            return found;
        }
        let address = body.temp(ValType::I32);
        temps.push(address);
        self.push_pointer(body, &found);
        body.push(I::LocalSet(address));
        self.check(body, I::LocalGet(address));
        At::Memory(address, 0)
    }

    /// Pushes an index of an array with so many items, or traps.
    fn index(&mut self, body: &mut Body, index: &I<'static>, count: u32, span: Span) {
        body.extend([index.clone(), I::LocalGet(count), I::I64ExtendI32U, I::I64GeU]);
        body.trap_if(span, Trap::Index);
        body.extend([index.clone(), I::I32WrapI64]);
    }

    /// Pushes the address that a boxed field holds.
    fn push_pointer(&mut self, body: &mut Body, at: &At) {
        match at {
            At::Slots(slots) => body.push_slots(slots, &[ValType::I32]),
            At::Memory(base, offset) => body.extend([I::LocalGet(*base), load_word(*offset)]),
        }
    }

    fn push_tag(&mut self, body: &mut Body, at: &At, cases: &Cases) {
        match at {
            At::Slots(slots) => body.push_slots(&slots[..1], &[ValType::I32]),
            At::Memory(base, offset) => {
                body.push(I::LocalGet(*base));
                body.push(match cases.tag {
                    1 => I::I32Load8U(mem(*offset, 0)),
                    2 => I::I32Load16U(mem(*offset, 1)),
                    _ => load_word(*offset),
                });
            }
        }
    }

    /// Pushes a value without changing any counts.
    pub(super) fn load(&mut self, body: &mut Body, at: &At, ty: &Type) {
        let (base, offset) = match at {
            At::Slots(slots) => return body.push_slots(slots, &self.flat(ty)),
            At::Memory(base, offset) => (*base, *offset),
        };
        let Some(cases) = self.layouts().cases(ty) else {
            match ty {
                Type::Var(_) => unreachable!("code is specialized"),
                Type::Prim(Prim::Unit) => {}
                Type::Prim(prim) => body.extend([I::LocalGet(base), load_prim(*prim, offset)]),
                Type::Con(..) => {
                    body.extend([I::LocalGet(base), load_word(offset)]);
                    body.extend([I::LocalGet(base), load_word(offset + 4)]);
                }
            }
            return;
        };
        if cases.tag > 0 {
            body.extend([I::LocalGet(base), I::I32Const(offset as i32), I::I32Add]);
            return self.call(body, Key::Load(ty.clone()));
        }
        let offsets = self.layouts().offsets(&cases, 0);
        for (slot, start) in cases.cases[0].iter().zip(offsets) {
            match slot.boxed {
                true => body.extend([I::LocalGet(base), load_word(offset + start)]),
                false => self.load(body, &At::Memory(base, offset + start), &slot.ty),
            }
        }
    }

    /// Writes a value to memory, which takes over its references.
    pub(super) fn store(
        &mut self,
        body: &mut Body,
        (base, offset): (u32, u32),
        slots: &[(I<'static>, ValType)],
        ty: &Type,
    ) {
        let Some(cases) = self.layouts().cases(ty) else {
            match ty {
                Type::Var(_) => unreachable!("code is specialized"),
                Type::Prim(Prim::Unit) => {}
                Type::Prim(prim) => {
                    body.push(I::LocalGet(base));
                    body.push_slots(slots, &self.flat(ty));
                    body.push(store_prim(*prim, offset));
                }
                Type::Con(..) => {
                    for (slot, offset) in slots.iter().zip([offset, offset + 4]) {
                        body.push(I::LocalGet(base));
                        body.push_slots(std::slice::from_ref(slot), &[ValType::I32]);
                        body.push(store_word(offset));
                    }
                }
            }
            return;
        };
        if cases.tag > 0 {
            body.extend([I::LocalGet(base), I::I32Const(offset as i32), I::I32Add]);
            body.push_slots(slots, &self.flat(ty));
            return self.call(body, Key::Store(ty.clone()));
        }
        self.store_fields(body, (base, offset), slots, &cases, 0);
    }

    /// Writes the fields of a case, whose flat values are `slots`.
    fn store_fields(
        &mut self,
        body: &mut Body,
        (base, offset): (u32, u32),
        mut slots: &[(I<'static>, ValType)],
        cases: &Cases,
        case: usize,
    ) {
        let offsets = self.layouts().offsets(cases, case);
        for (slot, start) in cases.cases[case].iter().zip(offsets) {
            let (own, rest) = slots.split_at(self.layouts().flat_slot(slot).len());
            slots = rest;
            if slot.boxed {
                body.push(I::LocalGet(base));
                body.push_slots(own, &[ValType::I32]);
                body.push(store_word(offset + start));
            } else {
                self.store(body, (base, offset + start), own, &slot.ty);
            }
        }
    }

    /// Adds a reference to everything a value refers to.
    pub(super) fn retain(&mut self, body: &mut Body, slots: &[(I<'static>, ValType)], ty: &Type) {
        self.count(body, slots, ty, false);
    }

    /// Gives up the references of a value.
    pub(super) fn drop(&mut self, body: &mut Body, slots: &[(I<'static>, ValType)], ty: &Type) {
        self.count(body, slots, ty, true);
    }

    fn count(&mut self, body: &mut Body, slots: &[(I<'static>, ValType)], ty: &Type, drop: bool) {
        if !self.layouts().is_counted(ty) {
            return;
        }
        if drop && self.state.resource(ty).is_some() {
            body.push_slots(slots, &[ValType::I32]);
            return self.call(body, Key::DropResource(ty.clone()));
        }
        let Some(cases) = self.layouts().cases(ty) else {
            let Type::Con(con, parts) = ty else { unreachable!() };
            let is_function = *con == Con::Fn;
            body.push_slots(&slots[is_function as usize..][..1], &[ValType::I32]);
            if !drop {
                self.counted_call(body, "retain");
            } else if is_function {
                self.call(body, Key::DropEnv);
            } else if *con == Con::Array && self.layouts().is_counted(&parts[0]) {
                body.push_slots(&slots[1..], &[ValType::I32]);
                self.call(body, Key::DropArray(ty.clone()));
            } else {
                self.counted_call(body, "drop");
            }
            return;
        };
        if cases.tag == 0 {
            return self.count_fields(body, slots, &cases, 0, drop);
        }
        body.push_slots(slots, &self.flat(ty));
        self.call(body, if drop { Key::Drop(ty.clone()) } else { Key::Retain(ty.clone()) });
    }

    fn count_fields(
        &mut self,
        body: &mut Body,
        mut slots: &[(I<'static>, ValType)],
        cases: &Cases,
        case: usize,
        drop: bool,
    ) {
        for slot in &cases.cases[case] {
            let (own, rest) = slots.split_at(self.layouts().flat_slot(slot).len());
            slots = rest;
            if !slot.boxed {
                self.count(body, own, &slot.ty, drop);
                continue;
            }
            body.push_slots(own, &[ValType::I32]);
            match drop {
                true => self.call(body, Key::DropBox(slot.ty.clone())),
                false => self.counted_call(body, "retain"),
            }
        }
    }

    /// Runs `emit` for each case that `wanted` selects, if it is the one in `tag`.
    fn each_case(
        &mut self,
        body: &mut Body,
        tag: u32,
        cases: &Cases,
        wanted: impl Fn(&Self, usize) -> bool,
        mut emit: impl FnMut(&mut Self, &mut Body, usize),
    ) {
        for case in 0..cases.cases.len() {
            if wanted(self, case) {
                body.extend([I::LocalGet(tag), I::I32Const(case as i32), I::I32Eq]);
                body.push(I::If(BlockType::Empty));
                emit(self, body, case);
                body.push(I::End);
            }
        }
    }

    /// Runs `emit` for each field of a value whose address is in the first local, with the
    /// field's offset and type.
    pub(super) fn each_field(
        &mut self,
        body: &mut Body,
        ty: &Type,
        mut emit: impl FnMut(&mut Self, &mut Body, u32, &Type),
    ) {
        let Some(cases) = self.layouts().cases(ty) else { return };
        let tag = body.new_local(ValType::I32);
        if cases.tag > 0 {
            self.push_tag(body, &At::Memory(0, 0), &cases);
            body.push(I::LocalSet(tag));
        }
        self.each_case(
            body,
            tag,
            &cases,
            |_, _| true,
            |this, body, case| {
                let offsets = this.layouts().offsets(&cases, case);
                for (slot, offset) in cases.cases[case].iter().zip(offsets) {
                    if !slot.boxed {
                        emit(this, body, offset, &slot.ty);
                    }
                }
            },
        );
    }

    fn is_case_counted(&self, cases: &Cases, case: usize) -> bool {
        cases.cases[case].iter().any(|s| s.boxed || self.layouts().is_counted(&s.ty))
    }

    /// Pushes a part of a local's value, with references of its own. If this is the
    /// local's last use, the rest of its value is dropped.
    pub(super) fn project(&mut self, body: &mut Body, place: &Place, ty: &Type) {
        let mut at = At::Slots(body.names[&place.local].clone());
        let mut current = body.types[&place.local].clone();
        let mut temps = Vec::new();
        // The box that holds the part, once that is reached.
        let mut owner: Option<(u32, Type)> = None;
        for (case, index) in &place.path {
            let cases = self.layouts().cases(&current).unwrap();
            if place.last && owner.is_none() {
                // Nothing else needs the fields next to it.
                let At::Slots(slots) = &at else { unreachable!() };
                for (other, slot) in cases.cases[*case].iter().enumerate() {
                    if other == *index {
                        continue;
                    }
                    let part = self.part(slots, &cases, (*case, other));
                    if slot.boxed {
                        body.push_slots(&part, &[ValType::I32]);
                        self.call(body, Key::DropBox(slot.ty.clone()));
                    } else {
                        self.drop(body, &part, &slot.ty);
                    }
                }
            }
            let slot = cases.cases[*case][*index].clone();
            at = self.field(body, &at, &cases, (*case, *index), &mut temps);
            if slot.boxed && owner.is_none() {
                owner = Some((*temps.last().unwrap(), slot.ty.clone()));
            }
            current = slot.ty;
        }
        debug_assert_eq!(current, *ty);
        self.load(body, &at, ty);
        if self.layouts().is_counted(ty) && !place.borrowed && (owner.is_some() || !place.last) {
            let types = self.flat(ty);
            let value = body.pop(&types);
            self.retain(body, &value, ty);
            body.push_slots(&value, &types);
            body.free_slots(value);
        }
        if let (true, Some((address, ty))) = (place.last, owner) {
            body.push(I::LocalGet(address));
            self.call(body, Key::DropBox(ty));
        }
        temps.into_iter().for_each(|temp| body.free_word(temp));
    }

    /// Pushes whether part of a local's value matches a pattern.
    pub(super) fn matches(&mut self, body: &mut Body, place: &Place, pattern: &Pattern) {
        let mut at = At::Slots(body.names[&place.local].clone());
        let whole = body.types[&place.local].clone();
        let mut current = whole.clone();
        let mut temps = Vec::new();
        for (case, index) in &place.path {
            let cases = self.layouts().cases(&current).unwrap();
            at = self.field(body, &at, &cases, (*case, *index), &mut temps);
            current = cases.cases[*case][*index].ty.clone();
        }
        self.test(body, &at, &current, pattern, &mut temps);
        temps.into_iter().for_each(|temp| body.free_word(temp));
        if place.last {
            let slots = body.names[&place.local].clone();
            self.drop(body, &slots, &whole);
        }
    }

    fn test(
        &mut self,
        body: &mut Body,
        at: &At,
        ty: &Type,
        pattern: &Pattern,
        temps: &mut Vec<u32>,
    ) {
        match pattern {
            Pattern::Any => body.push(I::I32Const(1)),
            Pattern::Bool(value) => {
                self.load(body, at, ty);
                if !value {
                    body.push(I::I32Eqz);
                }
            }
            Pattern::Char(c) => {
                self.load(body, at, ty);
                body.extend([I::I32Const(*c as i32), I::I32Eq]);
            }
            Pattern::Int(value) => {
                self.load(body, at, ty);
                body.push(super::scalar::int_constant(*value, ty.prim()));
                let wide = self.flat(ty) == [ValType::I64];
                body.push(if wide { I::I64Eq } else { I::I32Eq });
            }
            Pattern::String(text) => {
                self.load(body, at, ty);
                let literal = self.literal(body, text);
                body.extend([literal.clone(), I::I32Const(text.len() as i32)]);
                self.runtime_call(body, "bytes_equal");
                if let I::LocalGet(local) = literal {
                    body.push(literal);
                    self.counted_call(body, "drop");
                    body.free_word(local);
                }
            }
            Pattern::Case(case, parts) => {
                let cases = self.layouts().cases(ty).unwrap();
                let has_tag = cases.cases.len() > 1;
                if has_tag {
                    self.push_tag(body, at, &cases);
                    body.extend([I::I32Const(*case as i32), I::I32Eq]);
                }
                let mut open = 0;
                for (i, (index, pattern)) in parts.iter().enumerate() {
                    if has_tag || i > 0 {
                        body.push(I::If(BlockType::Result(ValType::I32)));
                        open += 1;
                    }
                    let part = self.field(body, at, &cases, (*case, *index), temps);
                    let ty = cases.cases[*case][*index].ty.clone();
                    self.test(body, &part, &ty, pattern, temps);
                }
                for _ in 0..open {
                    body.extend([I::Else, I::I32Const(0), I::End]);
                }
                if !has_tag && parts.is_empty() {
                    body.push(I::I32Const(1));
                }
            }
        }
    }

    /// Constructs a case of a type from its fields.
    pub(super) fn make(&mut self, body: &mut Body, ty: &Type, case: usize, args: &[Expr]) {
        let cases = self.layouts().cases(ty).unwrap();
        let mut wanted = self.flat(ty);
        if cases.tag > 0 {
            wanted.remove(0);
            body.push(I::I32Const(case as i32));
        }
        let mut wanted = &wanted[..];
        for (slot, arg) in cases.cases[case].iter().zip(args) {
            self.expr(body, arg, false);
            if slot.boxed {
                self.call(body, Key::Box(slot.ty.clone()));
            }
            let flat = self.layouts().flat_slot(slot);
            let (own, rest) = wanted.split_at(flat.len());
            wanted = rest;
            if own != flat {
                let value = body.pop(&flat);
                body.push_slots(&value, own);
                body.free_slots(value);
            }
        }
        body.extend(wanted.iter().map(|ty| zero(*ty)));
    }

    pub(super) fn array(&mut self, body: &mut Body, ty: &Type, items: &[Expr]) {
        let item = is_array(ty).unwrap();
        let (size, _) = self.layouts().size_align(item);
        for expr in items {
            self.expr(body, expr, false);
        }
        body.extend([I::I32Const(items.len() as i32), I::I32Const(size as i32)]);
        let tag = self.tag(ty);
        body.push(I::I32Const(tag));
        self.runtime_call(body, "alloc_items");
        let address = body.temp(ValType::I32);
        body.push(I::LocalSet(address));
        for index in (0..items.len() as u32).rev() {
            let value = body.pop(&self.flat(item));
            self.store(body, (address, index * size), &value, item);
            body.free_slots(value);
        }
        body.extend([I::LocalGet(address), I::I32Const(items.len() as i32)]);
        body.free_word(address);
    }

    /// Makes a function value from what it captures. `suspends` says how it is called.
    pub(super) fn closure(
        &mut self,
        body: &mut Body,
        (callee, suspends): (Callee, bool),
        captures: &[Expr],
    ) {
        let slot = self.table_slot(match callee {
            Callee::Def(id) => Key::Wrapper(Some(id), None, suspends),
            Callee::Local(index) => Key::Wrapper(body.owner, Some(index), suspends),
        });
        body.push(slot);
        if captures.is_empty() {
            return body.push(I::I32Const(EMPTY));
        }
        for capture in captures {
            self.expr(body, capture, false);
        }
        let types: Vec<_> = captures.iter().map(|c| c.ty.clone()).collect();
        let is_counted = types.iter().any(|ty| self.layouts().is_counted(ty));
        let drop = match is_counted {
            true => self.table_slot(Key::DropCaptures(types.clone())),
            false => I::I32Const(0),
        };
        self.environment(body, &types, drop);
    }

    /// Makes an environment from the values on the stack. `drop` is the index of the function
    /// that drops it.
    fn environment(&mut self, body: &mut Body, types: &[Type], drop: I<'static>) {
        let (env, cases) = env_type(types);
        let (size, _) = self.layouts().size_align(&env);
        let value = body.pop(&self.flat(&env)[1..]);
        body.push(I::I32Const(size as i32));
        let tag = self.tag(&env);
        self.tags.insert(tag as u32, "function".into());
        body.push(I::I32Const(tag));
        self.runtime_call(body, "alloc");
        let address = body.temp(ValType::I32);
        body.extend([I::LocalTee(address), I::LocalGet(address)]);
        body.push(drop);
        let slots: Slots =
            [(I::I32Const(0), ValType::I32)].into_iter().chain(value.clone()).collect();
        body.push(store_word(0));
        self.store_fields_after_first(body, address, &slots, &cases);
        body.free_slots(value);
        body.free_word(address);
    }

    fn store_fields_after_first(
        &mut self,
        body: &mut Body,
        address: u32,
        slots: &[(I<'static>, ValType)],
        cases: &Cases,
    ) {
        let offsets = self.layouts().offsets(cases, 0);
        let mut slots = &slots[1..];
        for (slot, offset) in cases.cases[0].iter().zip(offsets).skip(1) {
            let (own, rest) = slots.split_at(self.flat(&slot.ty).len());
            slots = rest;
            self.store(body, (address, offset), own, &slot.ty);
        }
    }

    pub(super) fn call_value(&mut self, body: &mut Body, parts: &[Expr], ret: &Type, tail: bool) {
        let results = self.flat(ret);
        let params = self.value_args(body, parts);
        self.call_indirect(body, params, results, tail);
    }

    /// Pushes what a call of a function value needs, returning the types of its parameters.
    pub(super) fn value_args(&mut self, body: &mut Body, parts: &[Expr]) -> Vec<ValType> {
        let (callee, args) = parts.split_first().unwrap();
        self.expr(body, callee, false);
        let function = body.pop(&[ValType::I32; 2]);
        let mut params = Vec::new();
        for arg in args {
            self.expr(body, arg, false);
            params.extend(self.flat(&arg.ty));
        }
        params.push(ValType::I32);
        body.push_slots(&[function[1].clone(), function[0].clone()], &[ValType::I32; 2]);
        body.free_slots(function);
        params
    }

    /// Calls the function in the table whose index is on the stack.
    pub(super) fn call_indirect(
        &mut self,
        body: &mut Body,
        params: Vec<ValType>,
        results: Vec<ValType>,
        tail: bool,
    ) {
        let type_index = self.type_index(params, results);
        self.uses_table = true;
        body.push(match tail {
            true => I::ReturnCallIndirect { type_index, table_index: 0 },
            false => I::CallIndirect { type_index, table_index: 0 },
        });
    }

    /// Whether string literals in some code are made once and never freed.
    fn keeps_literals(&self, body: &Body) -> bool {
        !self.session || !self.runs_once(body.owner)
    }

    /// Whether code runs only once: a value's initializer or an evaluated expression.
    fn runs_once(&self, owner: Option<DefId>) -> bool {
        owner.is_none_or(|id| !self.state.is_function(id))
    }

    /// Returns an instruction that pushes the address of a string literal, after adding
    /// any others that are needed to make it. The caller must free a local.
    pub(super) fn literal(&mut self, body: &mut Body, text: &str) -> I<'static> {
        if text.is_empty() {
            return I::I32Const(EMPTY);
        }
        self.uses_memory = true;
        if !self.session {
            return I::I32Const(self.static_string(text) as i32);
        }
        let index = self.literals.iter().position(|t| **t == *text).unwrap_or_else(|| {
            self.literals.push(text.into());
            self.literals.len() - 1
        });
        self.call(body, Key::Literal(index, self.keeps_literals(body)));
        let address = body.temp(ValType::I32);
        body.push(I::LocalSet(address));
        I::LocalGet(address)
    }

    /// Pushes a string literal.
    pub(super) fn string(&mut self, body: &mut Body, text: &str) {
        let address = self.literal(body, text);
        if let I::LocalGet(local) = address {
            body.free_word(local);
        }
        body.extend([address, I::I32Const(text.len() as i32)]);
    }

    /// The parts of an operand, and whether the operation must drop it.
    fn operand(&mut self, body: &mut Body, arg: &Expr) -> (Slots, bool) {
        let counted = self.layouts().is_counted(&arg.ty);
        if let ExprKind::Local(local, usage) = &arg.kind
            && (*usage == Use::Borrow || !counted)
        {
            return (body.names[local].clone(), false);
        }
        self.expr(body, arg, false);
        let slots = body.pop(&self.flat(&arg.ty));
        body.owned_temps.extend(slots.iter().cloned());
        let borrowed = matches!(&arg.kind, ExprKind::Project(place) if place.borrowed);
        (slots, counted && !borrowed)
    }

    /// Pushes whether two values are equal, or calls the function that decides it.
    fn equal(&mut self, body: &mut Body, a: &At, b: &At, ty: &Type, how: Equality) {
        let Equality { as_keys, tail } = how;
        match ty {
            Type::Prim(Prim::Unit) => body.push(I::I32Const(1)),
            Type::Con(Con::Atom, _) => {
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
                    let ne = super::scalar::compare(Op::Ne, *prim);
                    body.extend([a[0].0.clone(), b[0].0.clone()]);
                    body.push(super::scalar::compare(Op::Eq, *prim));
                    body.extend([a[0].0.clone(), a[0].0.clone(), ne.clone()]);
                    body.extend([b[0].0.clone(), b[0].0.clone(), ne, I::I32And, I::I32Or]);
                    body.free_slots(a);
                    body.free_slots(b);
                    return;
                }
                body.push(super::scalar::compare(Op::Eq, *prim));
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
    fn hash(&mut self, body: &mut Body, at: &At, ty: &Type, tail: bool) {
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
            Type::Con(Con::Atom, _) => {
                body.push(I::I64ExtendI32U);
                self.runtime_function("mix")
            }
            Type::Con(Con::String, _) => self.runtime_function("mix_bytes"),
            _ => self.function(Key::Hash(ty.clone())),
        };
        body.push(if tail { I::ReturnCall(index) } else { I::Call(index) });
    }

    fn has_floats(&self, ty: &Type) -> bool {
        [Prim::F32, Prim::F64].into_iter().any(|float| self.reaches(ty, &float.into()))
    }

    fn is_map_node(&self, ty: &Type) -> bool {
        matches!(ty, Type::Con(Con::Named(named), _)
            if self.state.core_def("MapNode") == Some(self.state.type_def(named.id).def))
    }

    /// Returns from a function whether the fields of a case are equal, except for one that
    /// doesn't count.
    fn equal_fields(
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

    /// Operations on values with parts, and comparisons of them.
    pub(super) fn data_op(&mut self, body: &mut Body, op: Op, args: &[Expr], expr: &Expr) {
        let outer = std::mem::take(&mut body.owned_temps);
        let operands: Vec<_> = args.iter().map(|arg| self.operand(body, arg)).collect();
        let slots: Vec<&Slots> = operands.iter().map(|(slots, _)| slots).collect();
        let span = expr.span;
        let word = |body: &mut Body, slot: &(I<'static>, ValType)| {
            body.push_slots(std::slice::from_ref(slot), &[ValType::I32]);
        };
        // What refers to memory must still be there.
        for (arg, slots) in args.iter().zip(&slots) {
            if matches!(arg.ty, Type::Con(Con::String | Con::Array | Con::Atom, _)) {
                self.check(body, slots[0].0.clone());
            }
        }
        let item = args.iter().find_map(|arg| is_array(&arg.ty)).cloned();
        let item_size = item.as_ref().map_or(1, |item| self.layouts().size_align(item).0);
        match op {
            Op::Hash => {
                body.push(I::I64Const(0));
                self.hash(body, &At::Slots(slots[0].clone()), &args[0].ty, false);
                body.push(I::I32WrapI64);
            }
            Op::SetNodes => slots[0]
                .iter()
                .for_each(|slot| body.push_slots(std::slice::from_ref(slot), &[ValType::I32])),
            Op::Eq | Op::Ne | Op::SameKey => {
                let [a, b] = [0, 1].map(|i: usize| At::Slots(slots[i].clone()));
                let how = Equality { as_keys: op == Op::SameKey, tail: false };
                self.equal(body, &a, &b, &args[0].ty, how);
                if op == Op::Ne {
                    body.push(I::I32Eqz);
                }
            }
            Op::Lt | Op::Le | Op::Gt | Op::Ge => {
                slots[0].iter().chain(slots[1]).for_each(|slot| word(body, slot));
                self.runtime_call(body, "bytes_compare");
                body.push(I::I32Const(0));
                body.push(super::scalar::compare(op, Prim::S32));
            }
            Op::Str => {
                body.push(I::I32Const(0));
                for (i, slots) in slots.iter().enumerate() {
                    word(body, &slots[1]);
                    match i {
                        0 => body.push(I::I32Add),
                        _ => self.runtime_call(body, "add_sizes"),
                    }
                }
                let size = body.temp(ValType::I32);
                body.push(I::LocalSet(size));
                let address = self.new_items(body, &expr.ty, size, 1);
                let at = body.temp(ValType::I32);
                body.extend([I::LocalGet(address), I::LocalSet(at)]);
                for (i, slots) in slots.iter().enumerate() {
                    body.push(I::LocalGet(at));
                    word(body, &slots[0]);
                    word(body, &slots[1]);
                    body.push(I::MemoryCopy { src_mem: 0, dst_mem: 0 });
                    if i + 1 < args.len() {
                        body.push(I::LocalGet(at));
                        word(body, &slots[1]);
                        body.extend([I::I32Add, I::LocalSet(at)]);
                    }
                }
                body.extend([I::LocalGet(address), I::LocalGet(size)]);
                [size, address, at].into_iter().for_each(|temp| body.free_word(temp));
            }
            Op::OnDrop => {
                body.push_slots(slots[0], &self.flat(&args[0].ty));
                let drop = self.table_slot(Key::DropGuard(args[0].ty.clone()));
                self.environment(body, std::slice::from_ref(&args[0].ty), drop);
                let environment = body.temp(ValType::I32);
                body.extend([I::LocalSet(environment), I::I32Const(0)]);
                body.push(I::LocalGet(environment));
                body.free_word(environment);
            }
            Op::ArrayFits => {
                let size = self.layouts().size_align(item.as_ref().unwrap()).0;
                body.push(slots[1][0].0.clone());
                if size > 0 {
                    body.extend([I::I64Const(size.into()), I::I64DivS]);
                }
            }
            Op::ArrayRoom => {
                let size = self.layouts().size_align(item.as_ref().unwrap()).0;
                let count = body.temp(ValType::I32);
                body.extend([slots[1][0].0.clone(), I::I32WrapI64, I::LocalSet(count)]);
                let address = self.new_items(body, &expr.ty, count, size);
                body.extend([I::LocalGet(address), I::I32Const(0)]);
                [count, address].into_iter().for_each(|temp| body.free_word(temp));
            }
            Op::ArrayFilled => {
                body.extend([slots[0][0].0.clone(), slots[1][0].0.clone(), I::I32WrapI64]);
            }
            Op::ChannelLend => {
                let item = item.as_ref().unwrap();
                if self.state.has_handle(item) {
                    let count = body.new_local(ValType::I32);
                    word(body, &slots[0][1]);
                    body.push(I::LocalSet(count));
                    let address = self.new_items(body, &expr.ty, count, item_size);
                    body.push(I::LocalGet(address));
                    word(body, &slots[0][0]);
                    body.extend([I::LocalGet(count), I::I32Const(item_size as i32), I::I32Mul]);
                    body.push(I::MemoryCopy { src_mem: 0, dst_mem: 0 });
                    self.each_item(body, (address, count, item_size), |this, body, at| {
                        this.convert(body, (at, 0), item, Convert::Lend);
                    });
                    self.drop(body, slots[0], &args[0].ty);
                    body.extend([I::LocalGet(address), I::I32Const(0)]);
                    body.free_word(address);
                } else {
                    slots[0].iter().for_each(|slot| word(body, slot));
                }
            }
            Op::ChannelGiven | Op::ChannelTaken => {
                let item = item.as_ref().unwrap();
                let is_taken = op == Op::ChannelTaken;
                if self.state.has_handle(item) {
                    let how = if is_taken { Convert::Take } else { Convert::Given };
                    let [array, count] = [(); 2].map(|()| body.new_local(ValType::I32));
                    word(body, &slots[0][0]);
                    body.push(I::LocalSet(array));
                    body.extend([slots[1][0].0.clone(), I::I32WrapI64, I::LocalSet(count)]);
                    self.each_item(body, (array, count, item_size), |this, body, address| {
                        this.convert(body, (address, 0), item, how);
                    });
                }
                if is_taken {
                    body.extend([slots[0][0].0.clone(), slots[1][0].0.clone(), I::I32WrapI64]);
                }
            }
            Op::Standard(which) => {
                for slot in slots.iter().flat_map(|slots| slots.iter()) {
                    body.push_slots(std::slice::from_ref(slot), &[slot.1]);
                }
                if self.session {
                    let source = Runtime::named(which.name()).source();
                    let ty = self.type_index(source.params.clone(), source.results.clone());
                    let import = Import {
                        module: super::STANDARD.into(),
                        name: which.name().into(),
                        suspends: false,
                    };
                    let function = self.imported_function(&import, ty);
                    body.push(I::Call(function));
                } else {
                    self.runtime_call(body, which.name());
                }
            }
            Op::WaitableWatch => {
                body.extend([slots[0][0].0.clone(), slots[1][0].0.clone()]);
                self.runtime_call(body, "fiber_watch");
            }
            op if op.is_channel() => self.channel(body, op, item.as_ref().unwrap(), &slots),
            Op::ByteCount | Op::ArrayCount => {
                word(body, &slots[0][1]);
                body.push(I::I64ExtendI32U);
            }
            Op::StringBytes => slots[0].iter().for_each(|slot| word(body, slot)),
            Op::StringChars | Op::CharsString => {
                let decode = op == Op::StringChars;
                slots[0].iter().for_each(|slot| word(body, slot));
                self.runtime_call(body, if decode { "count_characters" } else { "encoded_size" });
                let count = body.temp(ValType::I32);
                body.push(I::LocalSet(count));
                let address = self.new_items(body, &expr.ty, count, if decode { 4 } else { 1 });
                slots[0].iter().for_each(|slot| word(body, slot));
                body.push(I::LocalGet(address));
                self.runtime_call(body, if decode { "decode" } else { "encode" });
                body.extend([I::LocalGet(address), I::LocalGet(count)]);
                body.free_word(address);
                body.free_word(count);
            }
            Op::BytesString => {
                let valid = body.temp(ValType::I32);
                slots[0].iter().for_each(|slot| word(body, slot));
                self.runtime_call(body, "is_utf8");
                body.extend([I::LocalTee(valid), I::I32Eqz, I::If(BlockType::Empty)]);
                self.drop(body, slots[0], &args[0].ty);
                body.extend([I::End, I::LocalGet(valid)]);
                slots[0].iter().for_each(|slot| word(body, slot));
                body.free_word(valid);
            }
            Op::Substring | Op::ArraySlice => {
                let [start, end] = [1, 2].map(|i: usize| slots[i][0].0.clone());
                body.extend([start.clone(), end.clone(), I::I64GtU, end.clone()]);
                word(body, &slots[0][1]);
                body.extend([I::I64ExtendI32U, I::I64GtU, I::I32Or]);
                body.trap_if(span, Trap::Index);
                if op == Op::Substring {
                    for at in [&start, &end] {
                        slots[0].iter().for_each(|slot| word(body, slot));
                        body.extend([at.clone(), I::I32WrapI64]);
                        self.runtime_call(body, "is_boundary");
                    }
                    body.extend([I::I32And, I::I32Eqz]);
                    body.trap_if(span, Trap::InsideCharacter);
                }
                let count = body.temp(ValType::I32);
                body.extend([end, start.clone(), I::I64Sub, I::I32WrapI64, I::LocalSet(count)]);
                let address = self.new_items(body, &expr.ty, count, item_size);
                body.push(I::LocalGet(address));
                word(body, &slots[0][0]);
                let size = I::I32Const(item_size as i32);
                body.extend([start, I::I32WrapI64, size.clone(), I::I32Mul, I::I32Add]);
                body.extend([I::LocalGet(count), size, I::I32Mul]);
                body.push(I::MemoryCopy { src_mem: 0, dst_mem: 0 });
                self.retain_items(body, item.as_ref(), address, count);
                body.extend([I::LocalGet(address), I::LocalGet(count)]);
                body.free_word(address);
                body.free_word(count);
            }
            Op::ArrayNth | Op::ArrayGet => {
                let item = item.as_ref().unwrap();
                let index = slots[1][0].0.clone();
                body.push(index.clone());
                word(body, &slots[0][1]);
                body.extend([I::I64ExtendI32U, I::I64GeU]);
                let types = self.flat(item);
                if op == Op::ArrayNth {
                    body.trap_if(span, Trap::Index);
                } else {
                    let block = self.block_type(&expr.ty);
                    body.push(I::If(block));
                    body.push(I::I32Const(0));
                    body.extend(types.iter().map(|ty| zero(*ty)));
                    body.extend([I::Else, I::I32Const(1)]);
                }
                let address = body.temp(ValType::I32);
                word(body, &slots[0][0]);
                body.extend([index, I::I32WrapI64, I::I32Const(item_size as i32), I::I32Mul]);
                body.extend([I::I32Add, I::LocalSet(address)]);
                self.load(body, &At::Memory(address, 0), item);
                body.free_word(address);
                if self.layouts().is_counted(item) {
                    let value = body.pop(&types);
                    self.retain(body, &value, item);
                    body.push_slots(&value, &types);
                    body.free_slots(value);
                }
                if op == Op::ArrayGet {
                    body.push(I::End);
                }
            }
            Op::ArrayConj => {
                slots[0].iter().for_each(|slot| word(body, slot));
                body.push_slots(slots[1], &self.flat(&args[1].ty));
                self.call(body, Key::Conj(args[0].ty.clone()));
            }
            Op::ArrayAssoc | Op::ArrayTake => {
                let item = item.as_ref().unwrap();
                let index = slots[1][0].0.clone();
                body.push(index.clone());
                word(body, &slots[0][1]);
                body.extend([I::I64ExtendI32U, I::I64GeU]);
                body.trap_if(span, Trap::Index);
                slots[0].iter().for_each(|slot| word(body, slot));
                self.call(body, Key::Unique(args[0].ty.clone()));
                let (array, address) = (body.temp(ValType::I32), body.temp(ValType::I32));
                body.extend([I::LocalTee(array), index, I::I32WrapI64]);
                body.extend([I::I32Const(item_size as i32), I::I32Mul, I::I32Add]);
                body.push(I::LocalSet(address));
                let is_counted = self.layouts().is_counted(item);
                let old = (is_counted || op == Op::ArrayTake).then(|| {
                    self.load(body, &At::Memory(address, 0), item);
                    body.pop(&self.flat(item))
                });
                self.store(body, (address, 0), slots[2], item);
                if let Some(old) = old.as_ref().filter(|_| op == Op::ArrayAssoc) {
                    self.drop(body, old, item);
                }
                body.push(I::LocalGet(array));
                word(body, &slots[0][1]);
                if let Some(old) = old {
                    if op == Op::ArrayTake {
                        body.push_slots(&old, &self.flat(item));
                    }
                    body.free_slots(old);
                }
                body.free_word(array);
                body.free_word(address);
            }
            Op::ArrayConcat => {
                slots[0].iter().chain(slots[1]).for_each(|slot| word(body, slot));
                self.call(body, Key::Append(args[0].ty.clone()));
            }
            Op::ArrayInsert => {
                let item = item.as_ref().unwrap();
                slots[0].iter().for_each(|slot| word(body, slot));
                body.push_slots(slots[2], &self.flat(item));
                self.call(body, Key::Conj(args[0].ty.clone()));
                let (array, count) = (body.temp(ValType::I32), body.temp(ValType::I32));
                let (index, address) = (body.temp(ValType::I32), body.temp(ValType::I32));
                body.extend([I::LocalSet(count), I::LocalSet(array)]);
                self.index(body, &slots[1][0].0, count, span);
                body.push(I::LocalSet(index));
                // The new item is at the end now. What is there is written again in its
                // place, after the others have moved.
                body.item_address(array, index, item_size);
                body.extend([I::LocalTee(address), I::I32Const(item_size as i32), I::I32Add]);
                body.extend([I::LocalGet(address), I::LocalGet(count), I::LocalGet(index)]);
                body.extend([I::I32Sub, I::I32Const(1), I::I32Sub]);
                body.extend([I::I32Const(item_size as i32), I::I32Mul]);
                body.push(I::MemoryCopy { src_mem: 0, dst_mem: 0 });
                self.store(body, (address, 0), slots[2], item);
                body.extend([I::LocalGet(array), I::LocalGet(count)]);
                [array, count, index, address].into_iter().for_each(|temp| body.free_word(temp));
            }
            Op::ArrayRemove => {
                let item = item.as_ref().unwrap();
                slots[0].iter().for_each(|slot| word(body, slot));
                self.call(body, Key::Unique(args[0].ty.clone()));
                let (array, count) = (body.temp(ValType::I32), body.temp(ValType::I32));
                let address = body.temp(ValType::I32);
                body.push(I::LocalSet(array));
                word(body, &slots[0][1]);
                body.push(I::LocalSet(count));
                self.index(body, &slots[1][0].0, count, span);
                body.push(I::LocalSet(address));
                body.item_address(array, address, item_size);
                body.push(I::LocalSet(address));
                if self.layouts().is_counted(item) {
                    self.load(body, &At::Memory(address, 0), item);
                    let old = body.pop(&self.flat(item));
                    self.drop(body, &old, item);
                    body.free_slots(old);
                }
                let size = I::I32Const(item_size as i32);
                body.extend([I::LocalGet(count), I::I32Const(1), I::I32Sub, I::LocalSet(count)]);
                body.extend([I::LocalGet(address), I::LocalGet(address), size, I::I32Add]);
                // From there to the end.
                body.item_address(array, count, item_size);
                body.extend([I::LocalGet(address), I::I32Sub]);
                body.push(I::MemoryCopy { src_mem: 0, dst_mem: 0 });
                body.extend([I::LocalGet(array), I::LocalGet(count)]);
                [array, count, address].into_iter().for_each(|temp| body.free_word(temp));
            }
            Op::ArrayPop => {
                let item = item.as_ref().unwrap();
                word(body, &slots[0][1]);
                body.push(I::I32Eqz);
                body.trap_if(span, Trap::NoItems);
                slots[0].iter().for_each(|slot| word(body, slot));
                self.call(body, Key::Unique(args[0].ty.clone()));
                let (array, count) = (body.temp(ValType::I32), body.temp(ValType::I32));
                body.push(I::LocalSet(array));
                word(body, &slots[0][1]);
                body.extend([I::I32Const(1), I::I32Sub, I::LocalSet(count)]);
                if self.layouts().is_counted(item) {
                    let address = body.temp(ValType::I32);
                    body.item_address(array, count, item_size);
                    body.push(I::LocalSet(address));
                    self.load(body, &At::Memory(address, 0), item);
                    let old = body.pop(&self.flat(item));
                    self.drop(body, &old, item);
                    body.free_slots(old);
                    body.free_word(address);
                }
                body.extend([I::LocalGet(array), I::LocalGet(count)]);
                body.free_word(array);
                body.free_word(count);
            }
            Op::AtomGet | Op::AtomTake | Op::AtomPut | Op::AtomReset | Op::AtomCompare => {
                self.atom_op(body, op, &slots, args, span);
            }
            Op::Replace(held) => {
                let held = self.global(held);
                body.push_slots(&held, &self.flat(&expr.ty));
                for ((global, _), (new, _)) in held.iter().zip(slots[0]) {
                    let I::GlobalGet(global) = global else { unreachable!() };
                    body.extend([new.clone(), I::GlobalSet(*global)]);
                }
            }
            _ => unreachable!("{op:?} works on scalars"),
        }
        for (index, ((slots, owned), arg)) in operands.iter().zip(args).enumerate() {
            if *owned && op.borrows(index) {
                self.drop(body, slots, &arg.ty);
            }
        }
        let temps = std::mem::replace(&mut body.owned_temps, outer);
        body.free_slots(temps);
    }

    /// An atom refers to an `Option` that is `none` while its value is taken out.
    fn atom_op(&mut self, body: &mut Body, op: Op, slots: &[&Slots], args: &[Expr], span: Span) {
        let Type::Con(Con::Atom, parts) = &args[0].ty else { unreachable!() };
        let (ty, held) = (&parts[0], Type::new(Con::Option, parts.iter().cloned()));
        let address = body.temp(ValType::I32);
        body.push_slots(slots[0], &[ValType::I32]);
        body.push(I::LocalSet(address));
        let full = [I::LocalGet(address), I::I32Load8U(mem(0, 0))];
        if op != Op::AtomReset {
            body.extend(full);
            if op != Op::AtomPut {
                body.push(I::I32Eqz);
            }
            body.trap_if(span, Trap::Atom);
        }
        let flat = self.flat(ty);
        let filled = |value: &Slots| -> Slots {
            [(I::I32Const(1), ValType::I32)].into_iter().chain(value.iter().cloned()).collect()
        };
        self.load(body, &At::Memory(address, 0), &held);
        let old = body.pop(&self.flat(&held));
        match op {
            Op::AtomGet => {
                self.retain(body, &old[1..], ty);
                body.push_slots(&old[1..], &flat);
            }
            Op::AtomTake => {
                body.extend([I::LocalGet(address), I::I32Const(0), I::I32Store8(mem(0, 0))]);
                body.push_slots(&old[1..], &flat);
            }
            Op::AtomPut | Op::AtomReset => {
                self.retain(body, slots[1], ty);
                self.store(body, (address, 0), &filled(slots[1]), &held);
                self.drop(body, &old, &held);
                body.push_slots(slots[1], &flat);
            }
            _ => {
                // Compare the bits, so that the same value is always the same.
                body.push(I::I32Const(1));
                for (a, b) in old[1..].iter().zip(slots[1]) {
                    let (bits, equal) = match a.1 {
                        ValType::I32 | ValType::F32 => (ValType::I32, I::I32Eq),
                        _ => (ValType::I64, I::I64Eq),
                    };
                    body.push_slots(&[a.clone(), b.clone()], &[bits; 2]);
                    body.extend([equal, I::I32And]);
                }
                let same = body.temp(ValType::I32);
                body.extend([I::LocalTee(same), I::If(BlockType::Empty)]);
                self.store(body, (address, 0), &filled(slots[2]), &held);
                self.drop(body, &old[1..], ty);
                body.push(I::Else);
                self.drop(body, slots[2], ty);
                body.extend([I::End, I::LocalGet(same)]);
                body.free_word(same);
            }
        }
        body.free_slots(old);
        body.free_word(address);
    }

    /// Allocates the items of an array or string, returning a local with the address.
    fn new_items(&mut self, body: &mut Body, ty: &Type, count: u32, size: u32) -> u32 {
        let tag = self.tag(ty);
        body.extend([I::LocalGet(count), I::I32Const(size as i32), I::I32Const(tag)]);
        self.runtime_call(body, "alloc_items");
        let address = body.temp(ValType::I32);
        body.push(I::LocalSet(address));
        address
    }

    /// Adds references for items that were copied.
    fn retain_items(&mut self, body: &mut Body, item: Option<&Type>, address: u32, count: u32) {
        if let Some(item) = item.filter(|item| self.layouts().is_counted(item)) {
            body.extend([I::LocalGet(address), I::LocalGet(count)]);
            self.call(body, Key::RetainItems(item.clone()));
        }
    }

    /// Runs `emit` for each item of an array, giving it the item's address.
    pub(super) fn each_item(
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
    fn reaches(&self, from: &Type, to: &Type) -> bool {
        let (mut seen, mut open) = (HashSet::new(), vec![from.clone()]);
        while let Some(ty) = open.pop() {
            if ty == *to {
                return true;
            }
            match &ty {
                Type::Con(Con::Fn, _) | Type::Prim(_) | Type::Var(_) => {}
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
    pub(super) fn helper(&mut self, key: &Key) -> (u32, Body) {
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
                body.extend([I::LocalGet(0), I::I32Const(4), I::I32Sub, load_word(0)]);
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
                body.extend([I::LocalGet(0), I::I32Const(4), I::I32Sub, load_word(0)]);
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
                body.extend([I::LocalGet(0), I::I32Const(4), I::I32Sub, load_word(0)]);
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
                    body.extend([I::LocalGet(address), I::I32Const(4), I::I32Sub]);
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
    fn replace_array(&mut self, body: &mut Body, item: &Type, new: u32) {
        let count = [I::LocalGet(0), I::I32Const(4), I::I32Sub, load_word(0)];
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
    fn counted_drop(
        &mut self,
        body: &mut Body,
        key: &Key,
        emit: impl FnOnce(&mut Self, &mut Body),
    ) {
        body.push(I::LocalGet(0));
        self.counted_call(body, "release");
        body.extend([I::I32Eqz, I::If(BlockType::Empty), I::Return, I::End]);
        let (pending, busy) = self.drain(key);
        let link = |offset_of: I<'static>| [offset_of, I::I32Const(4), I::I32Sub];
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

    fn drop_array(&mut self, key: &Key, ty: &Type) -> (u32, Body) {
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

    fn equal_arrays(&mut self, body: &mut Body, item: &Type, as_keys: bool) {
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
    fn wrapper(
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
                let code = self.owner_code(owner);
                let function = &code.functions[index];
                let types = function.params.iter().map(|l| code.locals[l.0 as usize].clone());
                let mut captured: Vec<_> = types.collect();
                let params = captured.split_off(function.captures);
                (params, captured, function.ret.clone(), Callee::Local(index))
            }
        };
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
            for (ty, offset) in captured.iter().zip(&offsets[1..]) {
                self.load(&mut body, &At::Memory(env, *offset), ty);
                if self.layouts().is_counted(ty) {
                    let types = self.flat(ty);
                    let value = body.pop(&types);
                    self.retain(&mut body, &value, ty);
                    body.push_slots(&value, &types);
                    body.free_slots(value);
                }
            }
            body.push(I::LocalGet(env));
            self.call(&mut body, Key::DropEnv);
        }
        body.push_slots(&parameters(&flat, 0), &flat);
        match suspends {
            true => self.call_waiting(&mut body, callee, env + 1, &ret),
            false => self.call_function(&mut body, callee, true),
        }
        (index, body)
    }

    /// The address of a string in the module's own data.
    pub(super) fn static_string(&mut self, text: &str) -> u32 {
        let found = self.strings.iter().find(|(known, _)| **known == *text);
        if let Some((_, address)) = found {
            return *address;
        }
        // The header's count of zero means that it is never freed.
        self.data.resize(align_to(self.data.len() as u32, 8) as usize + 8, 0);
        let address = crate::runtime::START + self.data.len() as u32;
        self.data.extend(text.as_bytes());
        self.strings.push((text.into(), address));
        address
    }

    /// Two globals for dropping blocks one after another: the blocks that wait, and
    /// whether a call is working on them.
    fn drain(&mut self, key: &Key) -> (u32, u32) {
        let first = self.module_global(key.clone());
        (first, first + 1)
    }
}

/// An environment as a tuple: the table index of the function that drops it, or zero,
/// and what is captured.
fn env_type(captures: &[Type]) -> (Type, Cases) {
    let all: Vec<_> = [Prim::U32.into()].into_iter().chain(captures.iter().cloned()).collect();
    let slots = all.iter().map(|ty| crate::layout::Slot { ty: ty.clone(), boxed: false }).collect();
    (Type::new(Con::Tuple, all), Cases { tag: 0, cases: vec![slots] })
}

/// A value in a function's parameters, starting at `first`.
pub(super) fn parameters(types: &[ValType], first: u32) -> Slots {
    (types.iter().enumerate()).map(|(i, ty)| (I::LocalGet(first + i as u32), *ty)).collect()
}
