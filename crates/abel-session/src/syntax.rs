//! Moves values of the type `Syntax` between memory and Rust.
//!
//! The layouts are those of the Abel types in `abel.syntax`. Memory is read as untyped
//! trees first, which are then turned into forms.

use crate::read::number;
use abel_compiler::layout::{Cases, Layouts, Types};
use abel_compiler::{Con, Type};
use abel_syntax::{Form, Kind, Sources, Span, Symbol};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// Forms may not be nested deeper than the reader allows.
const MAX_DEPTH: usize = 200;

/// Why memory holds no form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Problem {
    TooDeep,
    TooLarge,
    /// A map has a key without a value.
    OddMap,
    /// A map or set has a form twice.
    Duplicate(String),
    /// A symbol, keyword or number that can't be written in source.
    Unreadable(String),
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

/// A type's layout in memory.
pub struct Layout {
    pub size: u32,
    pub align: u32,
    /// For records and variants, their parts with the offsets in each case.
    pub cases: Option<(Cases, Vec<Vec<u32>>)>,
}

/// The layouts of the types in a value. Each is needed many times.
pub struct Known<'a, T> {
    layouts: Layouts<'a, T>,
    known: HashMap<Type, Rc<Layout>>,
}

impl<'a, T: Types> Known<'a, T> {
    pub fn new(types: &'a T) -> Self {
        Self { layouts: Layouts::new(types), known: HashMap::new() }
    }

    pub fn get(&mut self, ty: &Type) -> Rc<Layout> {
        if let Some(layout) = self.known.get(ty) {
            return layout.clone();
        }
        let (size, align) = self.layouts.size_align(ty);
        let cases = self.layouts.cases(ty).map(|cases| {
            let count = cases.cases.len();
            let offsets = (0..count).map(|case| self.layouts.offsets(&cases, case)).collect();
            (cases, offsets)
        });
        let layout = Rc::new(Layout { size, align, cases });
        self.known.insert(ty.clone(), layout.clone());
        layout
    }
}

/// Reads values, up to a number of parts.
pub struct Reader<'a, T> {
    known: Known<'a, T>,
    memory: &'a [u8],
    left: usize,
}

type Result<T> = std::result::Result<T, Problem>;

impl<'a, T: Types> Reader<'a, T> {
    pub fn new(types: &'a T, memory: &'a [u8], left: usize) -> Self {
        Self { known: Known::new(types), memory, left }
    }

    fn count(&mut self) -> Result<()> {
        self.left = self.left.checked_sub(1).ok_or(Problem::TooLarge)?;
        Ok(())
    }

    /// Reads a value from its flat parts.
    pub fn flat(&mut self, ty: &Type, bits: &[u64]) -> Result<Tree> {
        self.count()?;
        let layout = self.known.get(ty);
        let Some((cases, _)) = &layout.cases else {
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
            let (own, after) = rest.split_at(self.known.layouts.flat_slot(slot).len());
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
        let layout = self.known.get(ty);
        let Some((cases, offsets)) = &layout.cases else {
            return match ty {
                Type::Prim(_) => Ok(Tree::Number(number(self.memory, at, layout.size))),
                _ => {
                    let [a, b] = [at, at + 4].map(|at| number(self.memory, at, 4) as u32);
                    self.block(ty, a, b, depth)
                }
            };
        };
        let case = number(self.memory, at, cases.tag) as usize;
        let mut fields = Vec::new();
        for (slot, offset) in cases.cases[case].iter().zip(&offsets[case]) {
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
        let size = self.known.get(&parts[0]).size;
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

    /// A `Span`, or `None` for one that is no place in the source.
    pub fn span(&self, sources: &Sources) -> Option<Span> {
        let [file, start, end] = self.case().1 else { unreachable!("a span has three parts") };
        sources.span(file.number() as u32, start.number() as u32, end.number() as u32)
    }

    /// The `Syntax` that stands for a form.
    pub fn from_form(form: &Form) -> Self {
        let text = |text: &str| vec![Tree::Text(text.to_owned())];
        let items = |forms: &[Form]| Tree::Array(forms.iter().map(Self::from_form).collect());
        let symbol = |symbol: &Symbol| {
            let namespace = match &symbol.namespace {
                Some(namespace) => Tree::Case(1, text(namespace)),
                None => Tree::Case(0, Vec::new()),
            };
            vec![namespace, Tree::Text(symbol.name.to_string())]
        };
        let (case, fields) = match &form.kind {
            Kind::Bool(value) => ("bool", vec![Tree::Number((*value).into())]),
            Kind::Int(value) => match i64::try_from(*value) {
                Ok(value) => ("int", vec![Tree::Number(value as u64)]),
                // The caller has made sure that it fits.
                Err(_) => ("unsigned", vec![Tree::Number(*value as u64)]),
            },
            Kind::Float(value) => ("float", text(value)),
            Kind::Char(c) => ("char", vec![Tree::Number(u32::from(*c).into())]),
            Kind::String(value) => ("string", text(value)),
            Kind::Symbol(value) => ("symbol", symbol(value)),
            Kind::Keyword(value) => ("keyword", symbol(value)),
            Kind::List(forms) => ("list", vec![items(forms)]),
            Kind::Vector(forms) => ("vector", vec![items(forms)]),
            Kind::Map(forms) => ("map", vec![items(forms)]),
            Kind::Set(forms) => ("set", vec![items(forms)]),
        };
        let case = KINDS.iter().position(|kind| *kind == case).unwrap();
        let place = [form.span.file.index(), form.span.start, form.span.end];
        let place = place.map(|part| Tree::Number(part.into())).into();
        Tree::Case(0, vec![Tree::Case(case, fields), Tree::Case(0, place), items(&form.meta)])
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
            ("float", [value]) if !is_float(value.text()) => {
                return Err(Problem::Unreadable(value.text().to_owned()));
            }
            ("float", [value]) => Kind::Float(value.text().into()),
            ("char", [value]) => {
                Kind::Char(char::from_u32(value.number() as u32).expect("a valid character"))
            }
            ("string", [value]) => Kind::String(value.text().into()),
            ("symbol", [namespace, name]) => Kind::Symbol(symbol(namespace, name)?),
            ("keyword", [namespace, name]) => Kind::Keyword(symbol(namespace, name)?),
            ("list", [items]) => Kind::List(forms(items)?),
            ("vector", [items]) => Kind::Vector(forms(items)?),
            ("map", [items]) if items.items().len() % 2 == 1 => return Err(Problem::OddMap),
            ("map", [items]) => Kind::Map(unique(forms(items)?, 2)?),
            ("set", [items]) => Kind::Set(unique(forms(items)?, 1)?),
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

fn symbol(namespace: &Tree, name: &Tree) -> Result<Symbol> {
    let namespace = namespace.case().1.first().map(|namespace| namespace.text().into());
    let symbol = Symbol { namespace, name: name.text().into() };
    match symbol.is_valid() {
        true => Ok(symbol),
        false => Err(Problem::Unreadable(symbol.to_string())),
    }
}

fn is_float(text: &str) -> bool {
    let read = abel_syntax::read_all(Sources::default().add("", text), text);
    matches!(read.as_deref(), Ok([Form { kind: Kind::Float(read), .. }]) if **read == *text)
}

/// Checks that no two keys are the same, given that every `step`th form is one.
fn unique(forms: Vec<Form>, step: usize) -> Result<Vec<Form>> {
    let mut seen = HashSet::new();
    for form in forms.iter().step_by(step).map(Form::to_string) {
        if seen.contains(&form) {
            return Err(Problem::Duplicate(form));
        }
        seen.insert(form);
    }
    Ok(forms)
}
