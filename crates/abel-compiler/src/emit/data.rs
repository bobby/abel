//! Code for values with parts: records, variants, strings, arrays and functions.
//!
//! What a type needs is generated once per module, as helper functions that are named
//! by a [`Key`]. Helpers take values in their flat form.

mod helpers;
mod ops;

use self::helpers::Equality;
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
/// From how many references on a function counts all those of a value. Others are counted where
/// they are.
const MANY: usize = 4;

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
        if self.layouts().weak_offset(ty).is_some()
            && let Type::Con(_, parts) = ty
            && let Type::Con(_, held) = &parts[0]
        {
            return self.tag_named(Type::new(Con::Atom, held.iter().cloned()).to_string());
        }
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
            let is_function = self.has_environment(con, ty);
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
        if cases.tag == 0 && (self.session || self.counted_parts(ty) < MANY) {
            return self.count_fields(body, slots, &cases, 0, drop);
        }
        body.push_slots(slots, &self.flat(ty));
        self.call(body, if drop { Key::Drop(ty.clone()) } else { Key::Retain(ty.clone()) });
    }

    /// Whether a value is the index of a function in the table, or of the first of several, and
    /// an environment.
    fn has_environment(&self, con: &Con, ty: &Type) -> bool {
        *con == Con::Fn || self.state.dynamic_protocol(ty).is_some()
    }

    /// How many references a value of one case holds at most.
    fn counted_parts(&self, ty: &Type) -> usize {
        if !self.layouts().is_counted(ty) {
            return 0;
        }
        match self.layouts().cases(ty) {
            Some(cases) if cases.tag == 0 => (cases.cases[0].iter())
                .map(|slot| if slot.boxed { 1 } else { self.counted_parts(&slot.ty) })
                .sum(),
            _ => 1,
        }
    }

    pub(super) fn count_fields(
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
        // The position of a method, if the part is one of a dynamic value.
        let mut method = None;
        for (step, (case, index)) in place.path.iter().enumerate() {
            if self.state.dynamic_protocol(&current).is_some() {
                debug_assert_eq!(step + 1, place.path.len());
                method = Some((*index, std::mem::replace(&mut current, ty.clone())));
                break;
            }
            let cases = self.layouts().cases(&current).unwrap();
            if place.last && owner.is_none() {
                // Nothing else needs the fields next to it.
                let At::Slots(slots) = &at else { unreachable!() };
                let above = &place.path[..step];
                self.drop_fields(body, slots, &cases, (*case, Some(*index)), above, &place.gone);
            }
            let slot = cases.cases[*case][*index].clone();
            at = self.field(body, &at, &cases, (*case, *index), &mut temps);
            if slot.boxed && owner.is_none() {
                owner = Some((*temps.last().unwrap(), slot.ty.clone()));
            }
            current = slot.ty;
        }
        debug_assert_eq!(current, *ty);
        if let (true, Some((address, whole)), At::Memory(at, 0)) =
            (place.last || place.taken, &owner, &at)
            && address == at
            && whole == ty
        {
            body.push(I::LocalGet(*address));
            self.call(body, Key::OpenBox(ty.clone()));
            return temps.into_iter().for_each(|temp| body.free_word(temp));
        }
        match method {
            // Its function comes that many places after the first, with the same environment.
            Some((index, dynamic)) => {
                self.load(body, &at, &dynamic);
                let value = body.pop(&[ValType::I32; 2]);
                body.extend([value[0].0.clone(), I::I32Const(index as i32), I::I32Add]);
                body.push(value[1].0.clone());
                body.free_slots(value);
            }
            None => self.load(body, &at, ty),
        }
        if place.taken {
            return debug_assert!(temps.is_empty(), "parts of boxes can't be taken");
        }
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

    /// Drops the fields of a value, at the path `above`, except one and those that are gone.
    fn drop_fields(
        &mut self,
        body: &mut Body,
        slots: &Slots,
        cases: &Cases,
        (case, except): (usize, Option<usize>),
        above: &[(usize, usize)],
        gone: &[Vec<(usize, usize)>],
    ) {
        for (index, slot) in cases.cases[case].iter().enumerate() {
            let path = [above, &[(case, index)]].concat();
            if except == Some(index) || gone.contains(&path) {
                continue;
            }
            let part = self.part(slots, cases, (case, index));
            if slot.boxed {
                body.push_slots(&part, &[ValType::I32]);
                self.call(body, Key::DropBox(slot.ty.clone()));
            } else if let Some(inner) = gone.iter().find(|gone| gone.starts_with(&path)) {
                let cases = self.layouts().cases(&slot.ty).unwrap();
                self.drop_fields(body, &part, &cases, (inner[path.len()].0, None), &path, gone);
            } else {
                self.drop(body, &part, &slot.ty);
            }
        }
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

    /// Moves a value into a block. That of an atom has no weak references yet.
    pub(super) fn push_box(&mut self, body: &mut Body, ty: &Type) {
        if self.layouts().weak_offset(ty).is_some() {
            body.extend([I::I32Const(0), I::I32Const(0)]);
        }
        self.call(body, Key::Box(ty.clone()));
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
                self.push_box(body, &slot.ty);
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

    /// Makes a function value from what it captures, or a dynamic value from what all its
    /// methods do. Each function comes with whether it may suspend, which says how it is called.
    pub(super) fn closure(
        &mut self,
        body: &mut Body,
        functions: &[(Callee, bool)],
        captures: &[Expr],
    ) {
        let key = |(callee, suspends): &(Callee, bool)| {
            let suspends = *suspends && !self.direct;
            match *callee {
                Callee::Def(id) => Key::Wrapper(Some(id), None, suspends),
                Callee::Local(index) => Key::Wrapper(body.owner, Some(index), suspends),
            }
        };
        let keys: Vec<_> = functions.iter().map(key).collect();
        let slot = match keys.is_empty() {
            true => I::I32Const(0),
            false => self.table_slots(keys),
        };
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

    /// The address of a string in the module's own data.
    pub(super) fn static_string(&mut self, text: &str) -> u32 {
        let found = self.strings.iter().find(|(known, _)| **known == *text);
        if let Some((_, address)) = found {
            return *address;
        }
        // The header's count of zero means that it is never freed.
        self.data.resize(align_to(self.data.len() as u32, 8) as usize + 8, 0);
        let address = crate::runtime::layout::state::START + self.data.len() as u32;
        self.data.extend(text.as_bytes());
        self.strings.push((text.into(), address));
        address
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
