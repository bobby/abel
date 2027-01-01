//! Reads the results of evaluation from a program's memory, and prints them.

use crate::syntax::{self, Problem, Tree};
use abel_compiler::layout::Layouts;
use abel_compiler::{Collection, Con, Prim, State, Type};
use abel_syntax::{Form, Kind, Sources, Span};
use std::fmt;
use wasmtime::Val;

/// A result, or as much of it as is worth showing.
#[derive(Clone, Debug)]
pub struct Value {
    pub ty: Type,
    /// The type as Abel writes it. A type that has been redefined since is marked.
    shown_type: String,
    pub(crate) data: Data,
}

#[derive(Clone, Debug)]
pub(crate) enum Data {
    Unit,
    Bool(bool),
    Char(char),
    Int(i128),
    F32(f32),
    F64(f64),
    /// Text, and how many bytes of it were left out.
    String(String, usize),
    /// A constructor with its arguments, and how many arguments were left out.
    Call(String, Vec<Data>, usize),
    /// The items of a collection between brackets, and how many were left out.
    Items(&'static str, Vec<Data>, &'static str, usize),
    /// The keys and values of a map in turns, and how many were left out.
    Entries(Vec<Vec<Data>>, usize),
    Keyword(String),
    Function,
    /// Something of which only this says what it is.
    Unreadable(String),
    /// An atom whose value is lost.
    Interrupted,
    /// A quoted form.
    Syntax(Form),
    /// A part that is too deep or too much to show.
    Hidden,
}

impl Data {
    /// The arguments of a constructor or the items of a vector.
    pub fn parts(&self) -> &[Data] {
        match self {
            Data::Call(_, parts, _) | Data::Items(_, parts, _, _) => parts,
            _ => &[],
        }
    }

    pub fn integer(&self) -> Option<u32> {
        match self {
            Data::Int(value) => (*value).try_into().ok(),
            _ => None,
        }
    }

    pub fn text(&self) -> Option<String> {
        match self {
            Data::String(text, 0) => Some(text.clone()),
            Data::String(text, hidden) => Some(format!("{text}... ({hidden} more bytes)")),
            _ => None,
        }
    }
}

/// What to leave out. A linked list is as deep as it is long.
const MAX_DEPTH: usize = 50;
const MAX_ITEMS: usize = 100;
const MAX_PARTS: usize = 2_000;
const MAX_TEXT: usize = 10_000;

struct Reader<'a> {
    state: &'a State,
    /// The namespace that names are written for.
    namespace: &'a str,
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

impl Value {
    /// Reads a value from its flat form. The memory can be empty for scalars. Names are
    /// written as `namespace` can read them.
    pub fn read(state: &State, namespace: &str, ty: &Type, flat: &[Val], memory: &[u8]) -> Self {
        let bits: Vec<_> = flat.iter().map(bits).collect();
        let mut reader = Reader { state, namespace, memory, left: MAX_PARTS };
        let data = reader.flat(ty, &bits, 0);
        Self { ty: ty.clone(), shown_type: state.show_type(ty), data }
    }

    /// Says more about the type, such as what functions borrow.
    pub(crate) fn with_type(self, shown_type: String) -> Self {
        Self { shown_type, ..self }
    }

    pub fn shown_type(&self) -> &str {
        &self.shown_type
    }
}

impl Reader<'_> {
    fn layouts(&self) -> Layouts<'_> {
        Layouts::new(self.state)
    }

    fn is_too_much(&mut self, depth: usize) -> bool {
        self.left = self.left.saturating_sub(1);
        depth > MAX_DEPTH || self.left == 0
    }

    fn prim(prim: Prim, bits: u64) -> Data {
        match prim {
            Prim::Unit => Data::Unit,
            Prim::Bool => Data::Bool(bits != 0),
            Prim::Char => Data::Char(char::from_u32(bits as u32).expect("a valid character")),
            Prim::S8 => Data::Int((bits as i8).into()),
            Prim::S16 => Data::Int((bits as i16).into()),
            Prim::S32 => Data::Int((bits as i32).into()),
            Prim::S64 => Data::Int((bits as i64).into()),
            Prim::U8 | Prim::U16 | Prim::U32 | Prim::U64 => Data::Int(bits.into()),
            Prim::F32 => Data::F32(f32::from_bits(bits as u32)),
            Prim::F64 => Data::F64(f64::from_bits(bits)),
        }
    }

    /// Reads syntax as the form it stands for, if it isn't too large to show.
    fn syntax(&self, read: impl FnOnce(&mut syntax::Reader) -> Result<Tree, Problem>) -> Data {
        let mut reader = syntax::Reader::new(self.state, self.memory, 10 * MAX_PARTS);
        let place = nowhere();
        match read(&mut reader).and_then(|tree| tree.form(&|_| place)) {
            Ok(form) => Data::Syntax(form),
            Err(_) => Data::Hidden,
        }
    }

    fn flat(&mut self, ty: &Type, bits: &[u64], depth: usize) -> Data {
        if self.is_too_much(depth) {
            return Data::Hidden;
        }
        if self.state.is_syntax(ty) {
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
        self.call(ty, case, args)
    }

    fn memory(&mut self, ty: &Type, at: u32, depth: usize) -> Data {
        if self.is_too_much(depth) {
            return Data::Hidden;
        }
        if self.state.is_syntax(ty) {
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
        self.call(ty, case, args)
    }

    /// What kind of collection a type of the library is.
    fn opaque(&self, ty: &Type) -> Option<Collection> {
        let Type::Con(con @ Con::Named(_), _) = ty else { return None };
        self.state.collection(con)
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
    fn collection(&mut self, kind: Collection, ty: &Type, bits: &[u64], depth: usize) -> Data {
        if let Collection::Map | Collection::Set = kind {
            return self.map(kind, ty, bits, depth);
        }
        let &[size, _, root, nodes, tail, rest] = bits else { unreachable!("it is a vector") };
        let fields = self.state.record(ty).expect("it is a record");
        let mut items = Vec::new();
        self.leaves(&fields[2].ty, root as u32, nodes as u32, depth, &mut items);
        self.items(&fields[3].ty, tail as u32, rest as u32, depth, &mut items);
        let hidden = size as usize - items.len();
        Data::Items("[", items, "]", hidden)
    }

    /// Reads a map, or a set, which is a map from its items to nothing.
    fn map(&mut self, kind: Collection, ty: &Type, bits: &[u64], depth: usize) -> Data {
        let mut fields = self.state.record(ty).expect("it is a record");
        if kind == Collection::Set {
            fields = self.state.record(&fields[0].ty).expect("it is a map");
        }
        let node = self.state.record(&fields[1].ty).expect("it is a node");
        let (entries, nodes) = (&node[2].ty, &node[3].ty);
        let &[size, root] = bits else { unreachable!("it is a map") };
        // Where nodes are, the last one first.
        let mut open = vec![root as u32];
        let mut items = Vec::new();
        let Type::Con(_, parts) = nodes else { unreachable!() };
        let (node_size, _) = self.layouts().size_align(&parts[0]);
        while let Some(at) = open.pop() {
            let bits = self.record_bits(&fields[1].ty, at);
            let [first, count, children, others] = [2, 3, 4, 5].map(|i| bits[i] as u32);
            self.items(entries, first, count, depth, &mut items);
            if self.left == 0 || items.len() == MAX_ITEMS {
                break;
            }
            open.extend((0..others).rev().map(|i| children + i * node_size));
        }
        let hidden = size as usize - items.len();
        let parts = |item| match item {
            Data::Call(_, parts, _) => parts,
            hidden => vec![hidden],
        };
        match kind {
            Collection::Set => {
                let items = items.into_iter().map(|item| parts(item).swap_remove(0)).collect();
                Data::Items("#{", items, "}", hidden)
            }
            _ => Data::Entries(items.into_iter().map(parts).collect(), hidden),
        }
    }

    /// Reads the items below an array of nodes.
    fn leaves(&mut self, ty: &Type, at: u32, count: u32, depth: usize, items: &mut Vec<Data>) {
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
    fn items(&mut self, ty: &Type, at: u32, count: u32, depth: usize, items: &mut Vec<Data>) {
        let Type::Con(_, parts) = ty else { unreachable!() };
        let (size, _) = self.layouts().size_align(&parts[0]);
        for i in 0..count {
            if self.left == 0 || items.len() == MAX_ITEMS {
                break;
            }
            items.push(self.memory(&parts[0], at + i * size, depth + 1));
        }
    }

    fn call(&self, ty: &Type, case: usize, args: Vec<Data>) -> Data {
        let Type::Con(con, _) = ty else { unreachable!() };
        if self.state.resource(ty).is_some() {
            let name = self.state.constructor(self.namespace, con, 0).replacen("->", "", 1);
            return Data::Unreadable(format!("#<{name}>"));
        }
        if let Some(text) = self.state.unreadable(ty) {
            return Data::Unreadable(text.into());
        }
        if let (Con::Atom, [Data::Call(_, held, _)]) = (con, &args[..]) {
            return match held.is_empty() {
                true => Data::Interrupted,
                false => Data::Call("atom".into(), held.clone(), 0),
            };
        }
        if let (Con::Named(named), [Data::String(name, 0)]) = (con, &args[..])
            && self.state.is_opaque(named)
        {
            return Data::Keyword(name.clone());
        }
        if let (Some(_), [Data::Int(bits)]) = (self.state.flags(ty), &args[..]) {
            let fields = self.state.record(ty).expect("flags are a record");
            let is_set = |(i, _): &(usize, _)| bits >> i & 1 == 1;
            let set = fields.iter().enumerate().filter(is_set);
            let set = set.map(|(_, field)| Data::Keyword(field.name.clone())).collect();
            return Data::Call(self.state.constructor(self.namespace, con, case), set, 0);
        }
        // A constructor around nothing that is shown says little.
        if !args.is_empty() && args.iter().all(|arg| matches!(arg, Data::Hidden)) {
            return Data::Hidden;
        }
        Data::Call(self.state.constructor(self.namespace, con, case), args, 0)
    }

    /// A string, array or function, given its two words.
    fn block(&mut self, ty: &Type, a: u32, b: u32, depth: usize) -> Data {
        let Type::Con(con, _) = ty else { unreachable!() };
        match con {
            Con::Fn => Data::Function,
            Con::String => {
                let bytes = &self.memory[a as usize..][..b as usize];
                let text = std::str::from_utf8(bytes).expect("strings are UTF-8");
                let kept = &text[..text.floor_char_boundary(MAX_TEXT)];
                Data::String(kept.to_owned(), text.len() - kept.len())
            }
            Con::Array => {
                let mut items = Vec::new();
                self.items(ty, a, b, depth, &mut items);
                let hidden = b as usize - items.len();
                Data::Call("array".into(), items, hidden)
            }
            // A dynamic value.
            Con::Named(_) => self.call(ty, 0, Vec::new()),
            Con::Option | Con::Result | Con::Tuple | Con::Atom | Con::Weak | Con::Suspension(_) => {
                unreachable!("`{ty}` has cases, or no values")
            }
        }
    }
}

/// Writes a literal as Abel reads it.
fn write_literal(f: &mut fmt::Formatter<'_>, kind: Kind) -> fmt::Result {
    write!(f, "{}", Form::new(kind, nowhere()))
}

/// The span of a form that is only printed.
fn nowhere() -> Span {
    Span { file: Sources::default().add("", ""), start: 0, end: 0 }
}

impl fmt::Display for Data {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let float = |f: &mut fmt::Formatter<'_>, value: f64, text: String| match value {
            v if v.is_nan() => f.write_str("##NaN"),
            f64::INFINITY => f.write_str("##Inf"),
            f64::NEG_INFINITY => f.write_str("##-Inf"),
            _ => f.write_str(&text),
        };
        match self {
            Data::Unit => f.write_str("unit"),
            Data::Bool(value) => write!(f, "{value}"),
            Data::Char(c) => write_literal(f, Kind::Char(*c)),
            Data::Int(value) => write!(f, "{value}"),
            Data::F32(value) => float(f, (*value).into(), format!("{value:?}")),
            Data::F64(value) => float(f, *value, format!("{value:?}")),
            Data::String(text, hidden) => {
                write_literal(f, Kind::String(text.as_str().into()))?;
                match hidden {
                    0 => Ok(()),
                    n => write!(f, " #<{n} more bytes>"),
                }
            }
            Data::Call(name, args, hidden) => {
                write!(f, "({name}")?;
                for arg in args {
                    write!(f, " {arg}")?;
                }
                if *hidden > 0 {
                    write!(f, " #<{hidden} more>")?;
                }
                f.write_str(")")
            }
            Data::Items(open, items, close, hidden) => {
                let mut all: Vec<_> = items.iter().map(Data::to_string).collect();
                if *hidden > 0 {
                    all.push(format!("#<{hidden} more>"));
                }
                write!(f, "{open}{}{close}", all.join(" "))
            }
            Data::Entries(entries, hidden) => {
                let entry =
                    |parts: &Vec<Data>| parts.iter().map(Data::to_string).collect::<Vec<_>>();
                let mut all: Vec<_> = entries.iter().map(|e| entry(e).join(" ")).collect();
                if *hidden > 0 {
                    all.push(format!("#<{hidden} more>"));
                }
                write!(f, "{{{}}}", all.join(" "))
            }
            Data::Keyword(name) => {
                let text = format!(":{name}");
                let read = abel_syntax::read_all(Sources::default().add("", &*text), &text);
                match read.as_deref() {
                    Ok([Form { kind: Kind::Keyword(read), .. }]) if read.to_string() == *name => {
                        f.write_str(&text)
                    }
                    _ => write!(f, "(keyword {})", Data::String(name.clone(), 0)),
                }
            }
            Data::Function => f.write_str("#<function>"),
            Data::Unreadable(text) => f.write_str(text),
            Data::Interrupted => f.write_str("#<interrupted atom>"),
            Data::Syntax(form) => write!(f, "'{form}"),
            Data::Hidden => f.write_str("#<...>"),
        }
    }
}

/// Writes the value as Abel reads it, without its type.
impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.data.fmt(f)
    }
}
