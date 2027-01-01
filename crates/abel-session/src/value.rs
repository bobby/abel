//! Prints the results of evaluation.

use crate::read::Tree;
use abel_compiler::patch::TypeTable;
use abel_compiler::{Collection, Con, State, Type};
use abel_syntax::{Form, Kind, Sources, Span};
use std::collections::BTreeSet;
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

impl Value {
    /// Reads a value from its flat form. The memory can be empty for scalars. Names are
    /// written as `namespace` can read them.
    pub fn read(state: &State, namespace: &str, ty: &Type, flat: &[Val], memory: &[u8]) -> Self {
        let mut types = TypeTable::default();
        types.add(&state.describe_types([ty], &BTreeSet::new()));
        Self::new(state, namespace, ty, Tree::read(&types, ty, flat, memory))
    }

    /// Writes names as `namespace` can read them.
    pub(crate) fn new(state: &State, namespace: &str, ty: &Type, tree: Tree) -> Self {
        let data = Namer { state, namespace }.name(tree);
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

/// Adds names to what was read from memory.
struct Namer<'a> {
    state: &'a State,
    /// The namespace that names are written for.
    namespace: &'a str,
}

impl Namer<'_> {
    fn all(&self, trees: Vec<Tree>) -> Vec<Data> {
        trees.into_iter().map(|tree| self.name(tree)).collect()
    }

    fn name(&self, tree: Tree) -> Data {
        match tree {
            Tree::Unit => Data::Unit,
            Tree::Bool(value) => Data::Bool(value),
            Tree::Char(value) => Data::Char(value),
            Tree::Int(value) => Data::Int(value),
            Tree::F32(value) => Data::F32(value),
            Tree::F64(value) => Data::F64(value),
            Tree::String(text, hidden) => Data::String(text, hidden),
            Tree::Case(ty, case, args) => self.case(&ty, case, self.all(args)),
            Tree::Items(kind, items, hidden) => {
                let items = self.all(items);
                match kind {
                    Collection::Array => Data::Call("array".into(), items, hidden),
                    Collection::Set => Data::Items("#{", items, "}", hidden),
                    Collection::Vec | Collection::Map => Data::Items("[", items, "]", hidden),
                }
            }
            Tree::Entries(entries, hidden) => {
                let entry = |parts| match self.all(parts) {
                    parts if parts.iter().all(|part| matches!(part, Data::Hidden)) => {
                        vec![Data::Hidden]
                    }
                    parts => parts,
                };
                Data::Entries(entries.into_iter().map(entry).collect(), hidden)
            }
            Tree::Function => Data::Function,
            Tree::Syntax(tree) => {
                let place = nowhere();
                match tree.and_then(|tree| tree.form(&|_| place)) {
                    Ok(form) => Data::Syntax(form),
                    Err(_) => Data::Hidden,
                }
            }
            Tree::Hidden => Data::Hidden,
        }
    }

    fn case(&self, ty: &Type, case: usize, args: Vec<Data>) -> Data {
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
                write!(f, "{{{}}}", all.join(", "))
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
