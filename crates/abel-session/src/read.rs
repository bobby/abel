//! Reads values from a session's memory, as far as the types say how.
//!
//! What constructors and types are called depends on the definitions, so [`crate::value`] adds that
//! to what this returns.

use crate::syntax::{self, Problem};
use abel_compiler::layout::Layouts;
use abel_compiler::patch::{Role, TypeTable};
use abel_compiler::{Collection, Con, Prim, Type};
use wasmtime::Val;

/// A value, or as much of it as is worth showing.
#[derive(Clone, Debug)]
pub enum Tree {
    Unit,
    Bool(bool),
    Char(char),
    Int(i128),
    F32(f32),
    F64(f64),
    /// Text, and how many bytes of it were left out.
    String(String, usize),
    /// One of the cases of a type, with its fields. Records have one case.
    Case(Type, usize, Vec<Tree>),
    /// The items of an array, a vector or a set, and how many were left out.
    Items(Collection, Vec<Tree>, usize),
    /// The keys and values of a map in turns, and how many were left out.
    Entries(Vec<Vec<Tree>>, usize),
    Function,
    Syntax(Result<syntax::Tree, Problem>),
    /// A part that is too deep or too much to show.
    Hidden,
}

/// What to leave out. A linked list is as deep as it is long.
const MAX_DEPTH: usize = 50;
const MAX_ITEMS: usize = 100;
const MAX_PARTS: usize = 2_000;
const MAX_TEXT: usize = 10_000;

struct Reader<'a> {
    types: &'a TypeTable,
    memory: &'a [u8],
    /// How many more parts can be read.
    left: usize,
}

/// The bits of a core value, extended to 64.
pub fn bits(val: &Val) -> u64 {
    match *val {
        Val::I32(v) => v as u32 as u64,
        Val::I64(v) => v as u64,
        Val::F32(v) => v as u64,
        Val::F64(v) => v,
        _ => unreachable!("Abel uses no other core types"),
    }
}

/// A little-endian number of up to 8 bytes.
pub fn number(memory: &[u8], at: u32, size: u32) -> u64 {
    let mut bytes = [0; 8];
    bytes[..size as usize].copy_from_slice(&memory[at as usize..][..size as usize]);
    u64::from_le_bytes(bytes)
}

impl Tree {
    /// Reads a value from its flat form. The memory can be empty for scalars.
    pub fn read(types: &TypeTable, ty: &Type, flat: &[Val], memory: &[u8]) -> Self {
        let bits: Vec<_> = flat.iter().map(bits).collect();
        Reader { types, memory, left: MAX_PARTS }.flat(ty, &bits, 0)
    }
}

impl Reader<'_> {
    fn layouts(&self) -> Layouts<'_, TypeTable> {
        Layouts::new(self.types)
    }

    fn is_too_much(&mut self, depth: usize) -> bool {
        self.left = self.left.saturating_sub(1);
        depth > MAX_DEPTH || self.left == 0
    }

    fn prim(prim: Prim, bits: u64) -> Tree {
        match prim {
            Prim::Unit => Tree::Unit,
            Prim::Bool => Tree::Bool(bits != 0),
            Prim::Char => Tree::Char(char::from_u32(bits as u32).expect("a valid character")),
            Prim::S8 => Tree::Int((bits as i8).into()),
            Prim::S16 => Tree::Int((bits as i16).into()),
            Prim::S32 => Tree::Int((bits as i32).into()),
            Prim::S64 => Tree::Int((bits as i64).into()),
            Prim::U8 | Prim::U16 | Prim::U32 | Prim::U64 => Tree::Int(bits.into()),
            Prim::F32 => Tree::F32(f32::from_bits(bits as u32)),
            Prim::F64 => Tree::F64(f64::from_bits(bits)),
        }
    }

    /// Reads syntax, if it isn't too large to show.
    fn syntax(
        &self,
        read: impl FnOnce(&mut syntax::Reader<TypeTable>) -> Result<syntax::Tree, Problem>,
    ) -> Tree {
        Tree::Syntax(read(&mut syntax::Reader::new(self.types, self.memory, 10 * MAX_PARTS)))
    }

    fn flat(&mut self, ty: &Type, bits: &[u64], depth: usize) -> Tree {
        if self.is_too_much(depth) {
            return Tree::Hidden;
        }
        if self.types.role(ty) == Role::Syntax {
            return self.syntax(|reader| reader.flat(ty, bits));
        }
        if let Some(kind) = self.opaque(ty) {
            // Such a record has only numbers and arrays, which are flat as they are in memory.
            return self.collection(kind, ty, bits, depth);
        }
        let Some(cases) = self.layouts().cases(ty) else {
            return match ty {
                Type::Prim(prim) => Self::prim(*prim, bits.first().copied().unwrap_or(0)),
                _ => self.block(ty, bits[0] as u32, bits[1] as u32, depth),
            };
        };
        let (case, mut rest) = match cases.tag {
            0 => (0, bits),
            _ => (bits[0] as usize, &bits[1..]),
        };
        let mut args = Vec::new();
        for slot in &cases.cases[case] {
            let (own, after) = rest.split_at(self.layouts().flat_slot(slot).len());
            rest = after;
            args.push(match slot.boxed {
                true => self.memory(&slot.ty, own[0] as u32, depth + 1),
                false => self.flat(&slot.ty, own, depth + 1),
            });
        }
        Tree::Case(ty.clone(), case, args)
    }

    fn memory(&mut self, ty: &Type, at: u32, depth: usize) -> Tree {
        if self.is_too_much(depth) {
            return Tree::Hidden;
        }
        if self.types.role(ty) == Role::Syntax {
            return self.syntax(|reader| reader.memory(ty, at, 0));
        }
        if let Some(kind) = self.opaque(ty) {
            let bits = self.record_bits(ty, at);
            return self.collection(kind, ty, &bits, depth);
        }
        let (size, _) = self.layouts().size_align(ty);
        let Some(cases) = self.layouts().cases(ty) else {
            return match ty {
                Type::Prim(prim) => Self::prim(*prim, number(self.memory, at, size)),
                _ => {
                    let [a, b] = [at, at + 4].map(|at| number(self.memory, at, 4) as u32);
                    self.block(ty, a, b, depth)
                }
            };
        };
        let case = number(self.memory, at, cases.tag) as usize;
        let offsets = self.layouts().offsets(&cases, case);
        let mut args = Vec::new();
        for (slot, offset) in cases.cases[case].iter().zip(offsets) {
            let at = match slot.boxed {
                true => number(self.memory, at + offset, 4) as u32,
                false => at + offset,
            };
            args.push(self.memory(&slot.ty, at, depth + 1));
        }
        Tree::Case(ty.clone(), case, args)
    }

    /// What kind of collection a type of the library is.
    fn opaque(&self, ty: &Type) -> Option<Collection> {
        match self.types.role(ty) {
            Role::Collection(kind) => Some(kind),
            _ => None,
        }
    }

    /// The flat form of a record of numbers and arrays in memory.
    fn record_bits(&self, ty: &Type, at: u32) -> Vec<u64> {
        let layouts = self.layouts();
        let cases = layouts.cases(ty).expect("it is a record");
        let mut bits = Vec::new();
        for (slot, offset) in cases.cases[0].iter().zip(layouts.offsets(&cases, 0)) {
            let at = at + offset;
            match &slot.ty {
                _ if slot.boxed => bits.push(number(self.memory, at, 4)),
                Type::Con(Con::Named(_), _) => bits.extend(self.record_bits(&slot.ty, at)),
                Type::Prim(_) => bits.push(number(self.memory, at, layouts.size_align(&slot.ty).0)),
                _ => bits.extend([at, at + 4].map(|at| number(self.memory, at, 4))),
            }
        }
        bits
    }

    /// Reads a collection of the library from the flat form of its record.
    fn collection(&mut self, kind: Collection, ty: &Type, bits: &[u64], depth: usize) -> Tree {
        if let Collection::Map | Collection::Set = kind {
            return self.map(kind, ty, bits, depth);
        }
        let &[size, _, root, nodes, tail, rest] = bits else { unreachable!("it is a vector") };
        let fields = self.types.record(ty);
        let mut items = Vec::new();
        self.leaves(&fields[2], root as u32, nodes as u32, depth, &mut items);
        self.items(&fields[3], tail as u32, rest as u32, depth, &mut items);
        let hidden = size as usize - items.len();
        Tree::Items(kind, items, hidden)
    }

    /// Reads a map, or a set, which is a map from its items to nothing.
    fn map(&mut self, kind: Collection, ty: &Type, bits: &[u64], depth: usize) -> Tree {
        let mut fields = self.types.record(ty);
        if kind == Collection::Set {
            fields = self.types.record(&fields[0]);
        }
        let node = self.types.record(&fields[1]);
        let (entries, nodes) = (&node[2], &node[3]);
        let &[size, root] = bits else { unreachable!("it is a map") };
        // Where nodes are, the last one first.
        let mut open = vec![root as u32];
        let mut items = Vec::new();
        let Type::Con(_, parts) = nodes else { unreachable!() };
        let (node_size, _) = self.layouts().size_align(&parts[0]);
        while let Some(at) = open.pop() {
            let bits = self.record_bits(&fields[1], at);
            let [first, count, children, others] = [2, 3, 4, 5].map(|i| bits[i] as u32);
            self.items(entries, first, count, depth, &mut items);
            if self.left == 0 || items.len() == MAX_ITEMS {
                break;
            }
            open.extend((0..others).rev().map(|i| children + i * node_size));
        }
        let hidden = size as usize - items.len();
        let parts = |item| match item {
            Tree::Case(_, _, parts) => parts,
            hidden => vec![hidden],
        };
        match kind {
            Collection::Set => {
                let items = items.into_iter().map(|item| parts(item).swap_remove(0)).collect();
                Tree::Items(kind, items, hidden)
            }
            _ => Tree::Entries(items.into_iter().map(parts).collect(), hidden),
        }
    }

    /// Reads the items below an array of nodes.
    fn leaves(&mut self, ty: &Type, at: u32, count: u32, depth: usize, items: &mut Vec<Tree>) {
        let Type::Con(_, parts) = ty else { unreachable!() };
        let (size, _) = self.layouts().size_align(&parts[0]);
        let cases = self.layouts().cases(&parts[0]).expect("a node is a leaf or a branch");
        for i in 0..count {
            let at = at + i * size;
            let case = number(self.memory, at, cases.tag) as usize;
            let offset = self.layouts().offsets(&cases, case)[0];
            let [a, b] = [0, 4].map(|word| number(self.memory, at + offset + word, 4) as u32);
            match (case, &cases.cases[case][0].ty) {
                (0, ty) => self.items(ty, a, b, depth, items),
                (_, ty) => self.leaves(ty, a, b, depth, items),
            }
        }
    }

    /// Reads the items of an array, as long as they are shown.
    fn items(&mut self, ty: &Type, at: u32, count: u32, depth: usize, items: &mut Vec<Tree>) {
        let Type::Con(_, parts) = ty else { unreachable!() };
        let (size, _) = self.layouts().size_align(&parts[0]);
        for i in 0..count {
            if self.left == 0 || items.len() == MAX_ITEMS {
                break;
            }
            items.push(self.memory(&parts[0], at + i * size, depth + 1));
        }
    }

    /// A string, array or function, given its two words.
    fn block(&mut self, ty: &Type, a: u32, b: u32, depth: usize) -> Tree {
        let Type::Con(con, _) = ty else { unreachable!() };
        match con {
            Con::Fn => Tree::Function,
            Con::String => {
                let bytes = &self.memory[a as usize..][..b as usize];
                let text = std::str::from_utf8(bytes).expect("strings are UTF-8");
                let kept = &text[..text.floor_char_boundary(MAX_TEXT)];
                Tree::String(kept.to_owned(), text.len() - kept.len())
            }
            Con::Array => {
                let mut items = Vec::new();
                self.items(ty, a, b, depth, &mut items);
                let hidden = b as usize - items.len();
                Tree::Items(Collection::Array, items, hidden)
            }
            // A dynamic value.
            Con::Named(_) => Tree::Case(ty.clone(), 0, Vec::new()),
            Con::Option | Con::Result | Con::Tuple | Con::Atom | Con::Weak | Con::Suspension(_) => {
                unreachable!("`{ty}` has cases, or no values")
            }
        }
    }
}
