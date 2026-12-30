//! Reads the results of evaluation from a program's memory, and prints them.

use crate::syntax::{self, Problem, Tree};
use abel_compiler::layout::Layouts;
use abel_compiler::{Con, Prim, State, Type};
use abel_syntax::{Form, Kind, Sources, Span};
use std::fmt;
use wasmtime::Val;

/// A result, or as much of it as is worth showing.
#[derive(Clone, Debug)]
pub struct Value {
    pub ty: Type,
    /// The type as Abel writes it. A type that has been redefined since is marked.
    shown_type: String,
    data: Data,
}

#[derive(Clone, Debug)]
enum Data {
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
    Function,
    /// An atom whose value is lost.
    Interrupted,
    /// A quoted form.
    Syntax(Form),
    /// A part that is too deep or too much to show.
    Hidden,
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

    fn call(&self, ty: &Type, case: usize, args: Vec<Data>) -> Data {
        let Type::Con(con, _) = ty else { unreachable!() };
        if let (Con::Atom, [Data::Call(_, held, _)]) = (con, &args[..]) {
            return match held.is_empty() {
                true => Data::Interrupted,
                false => Data::Call("atom".into(), held.clone(), 0),
            };
        }
        // A constructor around nothing that is shown says little.
        if !args.is_empty() && args.iter().all(|arg| matches!(arg, Data::Hidden)) {
            return Data::Hidden;
        }
        Data::Call(self.state.constructor(self.namespace, con, case), args, 0)
    }

    /// A string, array or function, given its two words.
    fn block(&mut self, ty: &Type, a: u32, b: u32, depth: usize) -> Data {
        let Type::Con(con, parts) = ty else { unreachable!() };
        match con {
            Con::Fn => Data::Function,
            Con::String => {
                let bytes = &self.memory[a as usize..][..b as usize];
                let text = std::str::from_utf8(bytes).expect("strings are UTF-8");
                let kept = &text[..text.floor_char_boundary(MAX_TEXT)];
                Data::String(kept.to_owned(), text.len() - kept.len())
            }
            _ => {
                let (size, _) = self.layouts().size_align(&parts[0]);
                let shown = b.min(MAX_ITEMS as u32);
                let mut items = Vec::new();
                for i in 0..shown {
                    if self.left == 0 {
                        break;
                    }
                    items.push(self.memory(&parts[0], a + i * size, depth + 1));
                }
                let hidden = b as usize - items.len();
                Data::Call("array".into(), items, hidden)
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
            Data::Unit => f.write_str("()"),
            Data::Bool(value) => write!(f, "{value}"),
            Data::Char(c) => write_literal(f, Kind::Char(*c)),
            Data::Int(value) => write!(f, "{value}"),
            Data::F32(value) => float(f, (*value).into(), format!("{value:?}")),
            Data::F64(value) => float(f, *value, format!("{value:?}")),
            Data::String(text, hidden) => {
                write_literal(f, Kind::String(text.as_str().into()))?;
                match hidden {
                    0 => Ok(()),
                    n => write!(f, "... {n} more bytes"),
                }
            }
            Data::Call(name, args, hidden) => {
                write!(f, "({name}")?;
                for arg in args {
                    write!(f, " {arg}")?;
                }
                if *hidden > 0 {
                    write!(f, " ... {hidden} more")?;
                }
                f.write_str(")")
            }
            Data::Function => f.write_str("#<function>"),
            Data::Interrupted => f.write_str("#<interrupted atom>"),
            Data::Syntax(form) => write!(f, "'{form}"),
            Data::Hidden => f.write_str("..."),
        }
    }
}

/// Writes the value as Abel reads it, without its type.
impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.data.fmt(f)
    }
}
