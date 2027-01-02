//! How values are represented.
//!
//! In locals and on the stack, a value is a list of core values, flattened exactly as
//! the canonical ABI does it. In memory it has the canonical ABI's layout. Values can
//! therefore pass through WIT functions unchanged.
//!
//! WIT has no recursive types. A field whose own type contains the field is boxed: it
//! holds a pointer to a counted block with the value.

use crate::state::{State, TypeKind};
use crate::types::{Con, Prim, Type};
use serde::{Deserialize, Serialize};
use std::collections::HashSet;
use wasm_encoder::ValType;

/// The type of a flat part.
pub use wasm_encoder::ValType as Flat;

/// A field of a record, tuple or case.
#[derive(Clone, Debug, PartialEq)]
pub struct Slot {
    pub ty: Type,
    pub boxed: bool,
}

/// The parts of a record, tuple or variant.
#[derive(Clone, Debug)]
pub struct Cases {
    /// Bytes of the discriminant, or zero for records and tuples, which have one case.
    pub tag: u32,
    pub cases: Vec<Vec<Slot>>,
}

/// How the values of a type are made that a program or the library defines.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Shape {
    /// The index of its first method in the table, and what it holds.
    Dynamic,
    /// A number with a bit for each flag.
    Flags(Prim),
    Record,
    /// The number of its cases.
    Variant(usize),
}

/// What is known about the types that have definitions. The compiler knows all about them. Whoever
/// runs its code knows only what patches say.
pub trait Types {
    /// The shape of a type, or nothing if it has no definition.
    fn shape(&self, ty: &Type) -> Option<Shape>;

    /// Gives `visit` the type of each field in order, with the index of its case. The arguments of
    /// `ty` are in place of its parameters.
    fn fields(&self, ty: &Type, visit: &mut dyn FnMut(usize, &Type));

    /// Whether it is the library's type of maps.
    fn is_map(&self, ty: &Type) -> bool;
}

impl Types for State {
    fn is_map(&self, ty: &Type) -> bool {
        State::is_map(self, ty)
    }

    fn shape(&self, ty: &Type) -> Option<Shape> {
        let named = ty.named()?;
        if self.is_dynamic(named.id) {
            return Some(Shape::Dynamic);
        }
        if let Some(bits) = self.flags(ty) {
            return Some(Shape::Flags(bits));
        }
        Some(match &self.type_def(named.id).kind {
            TypeKind::Record(_) => Shape::Record,
            TypeKind::Variant(cases) => Shape::Variant(cases.len()),
        })
    }

    fn fields(&self, ty: &Type, visit: &mut dyn FnMut(usize, &Type)) {
        let Type::Con(Con::Named(named), args) = ty else { return };
        let mut visit = |case, field: &Type| match args.is_empty() {
            true => visit(case, field),
            false => visit(case, &field.substitute(args)),
        };
        match &self.type_def(named.id).kind {
            TypeKind::Record(fields) => fields.iter().for_each(|field| visit(0, &field.ty)),
            TypeKind::Variant(cases) => {
                for (index, case) in cases.iter().enumerate() {
                    case.fields.iter().for_each(|field| visit(index, &field.ty));
                }
            }
        }
    }
}

pub struct Layouts<'a, T = State> {
    pub types: &'a T,
    /// Whether atoms have room for what their weak references share. It comes after the value,
    /// so whoever looks only at that needn't know.
    pub weak: bool,
}

impl<T> Clone for Layouts<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Layouts<'_, T> {}

/// What an atom and its weak references share: a block with the atom's address, or zero once
/// the atom is gone. The type is `Weak` of nothing, which can't be written.
pub fn weak_block() -> Type {
    Type::new(Con::Weak, [])
}

/// What the canonical ABI says about places in memory, whatever the types are. Sessions use it
/// too, but find out on their own what a type consists of.
pub mod abi {
    use super::ValType;

    /// More flat parameters than this are passed in memory.
    pub const MAX_PARAMS: usize = 16;
    /// The same for a call of an async function.
    pub const MAX_ASYNC_PARAMS: usize = 4;

    /// The bytes of the number that says which of some cases a value has.
    pub fn tag_size(cases: usize) -> u32 {
        match cases {
            0..=0x100 => 1,
            0x101..=0x10000 => 2,
            _ => 4,
        }
    }

    /// Where the fields of each case are.
    pub struct Places {
        pub offsets: Vec<Vec<u32>>,
        pub size: u32,
        pub align: u32,
    }

    /// Places fields after a tag, which has no bytes if there is only one case. Each field has a
    /// size and an alignment.
    pub fn place(tag: u32, cases: &[Vec<(u32, u32)>]) -> Places {
        let align = cases.iter().flatten().map(|field| field.1).max().unwrap_or(1);
        let start = tag.next_multiple_of(align);
        let mut size = start;
        let place_case = |fields: &Vec<(u32, u32)>| {
            let mut end = start;
            let place_field = |&(size, align): &(u32, u32)| {
                let at = end.next_multiple_of(align);
                end = at + size;
                at
            };
            let offsets = fields.iter().map(place_field).collect();
            size = size.max(end);
            offsets
        };
        let offsets = cases.iter().map(place_case).collect();
        let align = align.max(tag);
        Places { offsets, size: size.next_multiple_of(align), align }
    }

    /// The type that can hold either of two flat values.
    fn join(a: ValType, b: ValType) -> ValType {
        match (a, b) {
            _ if a == b => a,
            (ValType::I32, ValType::F32) | (ValType::F32, ValType::I32) => ValType::I32,
            _ => ValType::I64,
        }
    }

    /// The core values for one of some cases, given those of each. They share the same ones.
    pub fn flatten(tag: u32, cases: impl IntoIterator<Item = Vec<ValType>>) -> Vec<ValType> {
        let mut all = if tag == 0 { Vec::new() } else { vec![ValType::I32] };
        let start = all.len();
        for case in cases {
            for (i, ty) in case.into_iter().enumerate() {
                match all.get_mut(start + i) {
                    Some(joined) => *joined = join(*joined, ty),
                    None => all.push(ty),
                }
            }
        }
        all
    }
}

pub fn align_to(offset: u32, align: u32) -> u32 {
    offset.next_multiple_of(align)
}

impl<'a, T: Types> Layouts<'a, T> {
    pub fn new(types: &'a T) -> Self {
        Self { types, weak: false }
    }

    /// The parts of a type made of fields. Dynamic values have none.
    pub fn cases(&self, ty: &Type) -> Option<Cases> {
        let Type::Con(con, parts) = ty else { return None };
        let plain = |ty: &Type| Slot { ty: ty.clone(), boxed: false };
        let with_tag =
            |cases: Vec<Vec<Slot>>| Some(Cases { tag: abi::tag_size(cases.len()), cases });
        match con {
            Con::Named(_) => {
                // So a map has as many bytes as a list, which WIT's maps are in memory.
                let is_map = self.types.is_map(ty);
                let slots = |count: usize| {
                    let mut cases = vec![Vec::new(); count];
                    self.types.fields(ty, &mut |case, inner| {
                        let boxed = is_map && inner.named().is_some()
                            || self.contains(inner, ty, &mut HashSet::new());
                        cases[case].push(Slot { ty: inner.clone(), boxed });
                    });
                    cases
                };
                match self.types.shape(ty)? {
                    Shape::Dynamic => None,
                    Shape::Flags(bits) => {
                        Some(Cases { tag: 0, cases: vec![vec![plain(&bits.into())]] })
                    }
                    Shape::Record => Some(Cases { tag: 0, cases: slots(1) }),
                    Shape::Variant(count) => with_tag(slots(count)),
                }
            }
            Con::Tuple => Some(Cases { tag: 0, cases: vec![parts.iter().map(plain).collect()] }),
            Con::Option => with_tag(vec![vec![], vec![plain(&parts[0])]]),
            Con::Result => with_tag(vec![vec![plain(&parts[0])], vec![plain(&parts[1])]]),
            // A pointer to its value, or to `none` while `swap!` works on that.
            Con::Atom => {
                let mut ty = Type::new(Con::Option, parts.iter().cloned());
                if self.weak {
                    ty = Type::new(Con::Tuple, [ty, Type::new(Con::Option, [weak_block()])]);
                }
                Some(Cases { tag: 0, cases: vec![vec![Slot { ty, boxed: true }]] })
            }
            Con::Weak => {
                let ty = Prim::U32.into();
                Some(Cases { tag: 0, cases: vec![vec![Slot { ty, boxed: true }]] })
            }
            Con::Fn | Con::Array | Con::String | Con::Suspension(_) => None,
        }
    }

    /// Whether a value of type `ty` would hold one of the record or variant type `other`
    /// directly.
    fn contains(&self, ty: &Type, other: &Type, seen: &mut HashSet<Type>) -> bool {
        let Type::Con(con, parts) = ty else { return false };
        match con {
            _ if ty == other => true,
            Con::Named(_) => {
                let mut found = false;
                if seen.insert(ty.clone()) {
                    self.types.fields(ty, &mut |_, field| {
                        found = found || self.contains(field, other, seen);
                    });
                }
                found
            }
            Con::Tuple | Con::Option | Con::Result => {
                parts.iter().any(|part| self.contains(part, other, seen))
            }
            Con::Fn | Con::Array | Con::String | Con::Atom | Con::Weak | Con::Suspension(_) => {
                false
            }
        }
    }

    /// Whether values contain references that must be counted.
    pub fn is_counted(&self, ty: &Type) -> bool {
        match self.cases(ty) {
            Some(cases) => cases.cases.iter().flatten().any(|s| s.boxed || self.is_counted(&s.ty)),
            None => matches!(ty, Type::Con(..)),
        }
    }

    /// Whether values contain functions, which can't be compared.
    pub fn has_function(&self, ty: &Type) -> bool {
        self.has(ty, false)
    }

    /// Whether values contain functions or atoms, which can't be made from text.
    pub fn is_unreadable(&self, ty: &Type) -> bool {
        self.has(ty, true)
    }

    fn has(&self, ty: &Type, or_atom: bool) -> bool {
        let (mut seen, mut open) = (HashSet::new(), vec![ty.clone()]);
        while let Some(ty) = open.pop() {
            let Type::Con(con, parts) = &ty else { continue };
            match con {
                Con::Fn => return true,
                Con::Named(_) if self.types.shape(&ty) == Some(Shape::Dynamic) => return true,
                // Atoms are compared by identity.
                Con::Atom | Con::Weak if or_atom => return true,
                Con::Atom | Con::Weak => {}
                Con::Named(_) if !seen.insert(ty.clone()) => {}
                Con::Named(_) => {
                    let cases = self.cases(&ty).unwrap().cases;
                    open.extend(cases.into_iter().flatten().map(|slot| slot.ty));
                }
                Con::Suspension(_) => {}
                Con::Option | Con::Result | Con::Tuple | Con::Array | Con::String => {
                    open.extend(parts.iter().cloned());
                }
            }
        }
        false
    }

    /// Where the block of an atom holds what its weak references share, if `ty` is the type of
    /// such a block.
    pub fn weak_offset(&self, ty: &Type) -> Option<u32> {
        let Type::Con(Con::Tuple, parts) = ty else { return None };
        let is_block = parts.get(1).is_some_and(|part| match part {
            Type::Con(Con::Option, inner) => inner[0] == weak_block(),
            _ => false,
        });
        is_block.then(|| self.offsets(&self.cases(ty).unwrap(), 0)[1])
    }

    /// Whether the types that a type leads to grow without end.
    pub fn is_endless(&self, ty: &Type) -> bool {
        let (mut seen, mut open) = (HashSet::new(), vec![ty.clone()]);
        while let Some(ty) = open.pop() {
            if seen.len() > 1000 || ty.is_larger_than(1000) {
                return true;
            }
            let Type::Con(_, parts) = &ty else { continue };
            open.extend(parts.iter().cloned());
            if ty.named().is_some() && seen.insert(ty.clone()) {
                self.types.fields(&ty, &mut |_, field| open.push(field.clone()));
            }
        }
        false
    }

    /// The core values that represent a value.
    pub fn flat(&self, ty: &Type) -> Vec<ValType> {
        let Some(cases) = self.cases(ty) else {
            return match ty {
                Type::Prim(Prim::Unit) => Vec::new(),
                Type::Prim(Prim::S64 | Prim::U64) => vec![ValType::I64],
                Type::Prim(Prim::F32) => vec![ValType::F32],
                Type::Prim(Prim::F64) => vec![ValType::F64],
                Type::Prim(_) => vec![ValType::I32],
                Type::Var(_) => unreachable!("code is specialized"),
                // A pointer and length, or a table index and environment.
                Type::Con(..) => vec![ValType::I32; 2],
            };
        };
        let flat = |case: &Vec<Slot>| case.iter().flat_map(|slot| self.flat_slot(slot)).collect();
        abi::flatten(cases.tag, cases.cases.iter().map(flat))
    }

    pub fn flat_slot(&self, slot: &Slot) -> Vec<ValType> {
        if slot.boxed { vec![ValType::I32] } else { self.flat(&slot.ty) }
    }

    /// Size and alignment in memory.
    pub fn size_align(&self, ty: &Type) -> (u32, u32) {
        let Some(cases) = self.cases(ty) else {
            return match ty {
                Type::Prim(Prim::Unit) => (0, 1),
                Type::Prim(Prim::Bool) => (1, 1),
                Type::Prim(Prim::Char) => (4, 4),
                Type::Prim(prim) => (prim.bits() / 8, prim.bits() / 8),
                Type::Con(..) => (8, 4),
                Type::Var(_) => unreachable!("code is specialized"),
            };
        };
        let places = self.places(&cases);
        (places.size, places.align)
    }

    fn slot_size_align(&self, slot: &Slot) -> (u32, u32) {
        if slot.boxed { (4, 4) } else { self.size_align(&slot.ty) }
    }

    fn places(&self, cases: &Cases) -> abi::Places {
        let case = |case: &Vec<Slot>| case.iter().map(|slot| self.slot_size_align(slot)).collect();
        abi::place(cases.tag, &cases.cases.iter().map(case).collect::<Vec<_>>())
    }

    /// Where the fields of a case are in memory.
    pub fn offsets(&self, cases: &Cases, case: usize) -> Vec<u32> {
        self.places(cases).offsets.swap_remove(case)
    }
}
