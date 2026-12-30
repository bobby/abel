//! Moves values of the type `Syntax` between memory and Rust.
//!
//! The layouts are those of the Abel types in `abel.syntax`. Memory is read as untyped
//! trees first, which are then turned into forms.

use crate::value::number;
use abel_compiler::layout::Layouts;
use abel_compiler::{Con, State, Type};
use abel_syntax::{Form, Kind, Span, Symbol};

/// Forms may not be nested deeper than the reader allows.
const MAX_DEPTH: usize = 200;

/// Why memory holds no form.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Problem {
    TooDeep,
    TooLarge,
    /// A map has a key without a value.
    OddMap,
}

/// A value without its type.
#[derive(Clone, Debug)]
pub enum Tree {
    Number(u64),
    Text(String),
    /// The fields of a record, or a case with its fields.
    Case(usize, Vec<Tree>),
    Array(Vec<Tree>),
}

/// Reads values, up to a number of parts.
pub struct Reader<'a> {
    pub state: &'a State,
    pub memory: &'a [u8],
    pub left: usize,
}

type Result<T> = std::result::Result<T, Problem>;

impl Reader<'_> {
    fn layouts(&self) -> Layouts<'_> {
        Layouts::new(self.state)
    }

    fn count(&mut self) -> Result<()> {
        self.left = self.left.checked_sub(1).ok_or(Problem::TooLarge)?;
        Ok(())
    }

    /// Reads a value from its flat parts.
    pub fn flat(&mut self, ty: &Type, bits: &[u64]) -> Result<Tree> {
        self.count()?;
        let Some(cases) = self.layouts().cases(ty) else {
            return match ty {
                Type::Prim(_) => Ok(Tree::Number(bits.first().copied().unwrap_or(0))),
                _ => self.block(ty, bits[0] as u32, bits[1] as u32, 0),
            };
        };
        let (case, mut rest) = match cases.tag {
            0 => (0, bits),
            _ => (bits[0] as usize, &bits[1..]),
        };
        let mut fields = Vec::new();
        for slot in &cases.cases[case] {
            let (own, after) = rest.split_at(self.layouts().flat_slot(slot).len());
            rest = after;
            fields.push(match slot.boxed {
                true => self.memory(&slot.ty, own[0] as u32, 0)?,
                false => self.flat(&slot.ty, own)?,
            });
        }
        Ok(Tree::Case(case, fields))
    }

    /// Reads a value from memory, given how many arrays contain it.
    pub fn memory(&mut self, ty: &Type, at: u32, depth: usize) -> Result<Tree> {
        self.count()?;
        let (size, _) = self.layouts().size_align(ty);
        let Some(cases) = self.layouts().cases(ty) else {
            return match ty {
                Type::Prim(_) => Ok(Tree::Number(number(self.memory, at, size))),
                _ => {
                    let [a, b] = [at, at + 4].map(|at| number(self.memory, at, 4) as u32);
                    self.block(ty, a, b, depth)
                }
            };
        };
        let case = number(self.memory, at, cases.tag) as usize;
        let offsets = self.layouts().offsets(&cases, case);
        let mut fields = Vec::new();
        for (slot, offset) in cases.cases[case].iter().zip(offsets) {
            let at = match slot.boxed {
                true => number(self.memory, at + offset, 4) as u32,
                false => at + offset,
            };
            fields.push(self.memory(&slot.ty, at, depth)?);
        }
        Ok(Tree::Case(case, fields))
    }

    fn block(&mut self, ty: &Type, at: u32, count: u32, depth: usize) -> Result<Tree> {
        let Type::Con(con, parts) = ty else { unreachable!("scalars have no blocks") };
        if *con == Con::String {
            let bytes = &self.memory[at as usize..][..count as usize];
            let text = std::str::from_utf8(bytes).expect("strings are UTF-8");
            return Ok(Tree::Text(text.to_owned()));
        }
        assert_eq!(*con, Con::Array, "syntax holds no functions");
        if depth == MAX_DEPTH {
            return Err(Problem::TooDeep);
        }
        let (size, _) = self.layouts().size_align(&parts[0]);
        let items = (0..count).map(|i| self.memory(&parts[0], at + i * size, depth + 1));
        Ok(Tree::Array(items.collect::<Result<_>>()?))
    }
}

impl Tree {
    fn number(&self) -> u64 {
        let Tree::Number(value) = self else { unreachable!("the types decide this") };
        *value
    }

    pub fn text(&self) -> &str {
        let Tree::Text(value) = self else { unreachable!("the types decide this") };
        value
    }

    /// The case with its fields.
    pub fn case(&self) -> (usize, &[Tree]) {
        let Tree::Case(case, fields) = self else { unreachable!("the types decide this") };
        (*case, fields)
    }

    fn items(&self) -> &[Tree] {
        let Tree::Array(items) = self else { unreachable!("the types decide this") };
        items
    }

    /// The form that a `Syntax` stands for. `place` decides its span, given its own.
    pub fn form(&self, place: &impl Fn(&Tree) -> Span) -> Result<Form> {
        let [kind, span, meta] = self.case().1 else { unreachable!("syntax has three parts") };
        let forms = |tree: &Tree| -> Result<Vec<Form>> {
            tree.items().iter().map(|item| item.form(place)).collect()
        };
        let (case, fields) = kind.case();
        let kind = match (KINDS[case], fields) {
            ("bool", [value]) => Kind::Bool(value.number() != 0),
            ("int", [value]) => Kind::Int((value.number() as i64).into()),
            ("unsigned", [value]) => Kind::Int(value.number().into()),
            ("float", [value]) => Kind::Float(value.text().into()),
            ("char", [value]) => {
                Kind::Char(char::from_u32(value.number() as u32).expect("a valid character"))
            }
            ("string", [value]) => Kind::String(value.text().into()),
            ("symbol", [namespace, name]) => Kind::Symbol(symbol(namespace, name)),
            ("keyword", [namespace, name]) => Kind::Keyword(symbol(namespace, name)),
            ("list", [items]) => Kind::List(forms(items)?),
            ("vector", [items]) => Kind::Vector(forms(items)?),
            ("map", [items]) if items.items().len() % 2 == 1 => return Err(Problem::OddMap),
            ("map", [items]) => Kind::Map(forms(items)?),
            ("set", [items]) => Kind::Set(forms(items)?),
            _ => unreachable!("the cases are those of `Kind`"),
        };
        Ok(Form { kind, span: place(span), meta: forms(meta)? })
    }
}

/// The cases of `Kind`, in order.
const KINDS: [&str; 12] = [
    "bool", "int", "unsigned", "float", "char", "string", "symbol", "keyword", "list", "vector",
    "map", "set",
];

fn symbol(namespace: &Tree, name: &Tree) -> Symbol {
    let namespace = namespace.case().1.first().map(|namespace| namespace.text().into());
    Symbol { namespace, name: name.text().into() }
}
