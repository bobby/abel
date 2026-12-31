use crate::Span;
use serde::{Deserialize, Serialize};
use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Symbol {
    pub namespace: Option<Box<str>>,
    pub name: Box<str>,
}

impl Symbol {
    pub fn plain(name: &str) -> Self {
        Self { namespace: None, name: name.into() }
    }
}

impl fmt::Display for Symbol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.namespace {
            Some(ns) => write!(f, "{ns}/{}", self.name),
            None => f.write_str(&self.name),
        }
    }
}

/// A piece of source, as data. Equality ignores where it came from.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Form {
    pub kind: Kind,
    pub span: Span,
    /// Metadata written with `^`, in order. Symbols and lists are types.
    pub meta: Vec<Form>,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Kind {
    Bool(bool),
    Int(i128),
    /// The literal as written, so that it can be converted to either width exactly.
    Float(Box<str>),
    Char(char),
    String(Box<str>),
    Symbol(Symbol),
    /// The name without its colon.
    Keyword(Symbol),
    List(Vec<Form>),
    Vector(Vec<Form>),
    /// Keys and values alternate.
    Map(Vec<Form>),
    Set(Vec<Form>),
}

impl PartialEq for Form {
    fn eq(&self, other: &Self) -> bool {
        self.kind == other.kind && self.meta == other.meta
    }
}

impl Form {
    pub fn new(kind: Kind, span: Span) -> Self {
        Self { kind, span, meta: Vec::new() }
    }

    pub fn symbol(&self) -> Option<&Symbol> {
        match &self.kind {
            Kind::Symbol(symbol) => Some(symbol),
            _ => None,
        }
    }

    /// The name of a symbol that has no namespace.
    pub fn name(&self) -> Option<&str> {
        self.symbol().filter(|s| s.namespace.is_none()).map(|s| &*s.name)
    }

    pub fn list(&self) -> Option<&[Form]> {
        match &self.kind {
            Kind::List(items) => Some(items),
            _ => None,
        }
    }

    /// What the form is, for messages.
    pub fn describe(&self) -> &'static str {
        match self.kind {
            Kind::Bool(_) => "a boolean",
            Kind::Int(_) => "an integer",
            Kind::Float(_) => "a decimal number",
            Kind::Char(_) => "a character",
            Kind::String(_) => "a string",
            Kind::Symbol(_) => "a symbol",
            Kind::Keyword(_) => "a keyword",
            Kind::List(_) => "a list",
            Kind::Vector(_) => "a vector",
            Kind::Map(_) => "a map",
            Kind::Set(_) => "a set",
        }
    }
}

pub(crate) const CHAR_NAMES: [(&str, char); 6] = [
    ("newline", '\n'),
    ("space", ' '),
    ("tab", '\t'),
    ("return", '\r'),
    ("backspace", '\u{8}'),
    ("formfeed", '\u{c}'),
];

/// Writes a character literal that reads back as the same character.
pub(crate) fn write_char(f: &mut fmt::Formatter<'_>, c: char) -> fmt::Result {
    if let Some((name, _)) = CHAR_NAMES.iter().find(|(_, value)| *value == c) {
        return write!(f, "\\{name}");
    }
    match c.is_control() || c.is_whitespace() {
        true => write!(f, "\\u{:04X}", c as u32),
        false => write!(f, "\\{c}"),
    }
}

impl fmt::Display for Form {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let items = |f: &mut fmt::Formatter<'_>, open: &str, items: &[Form], close: &str| {
            f.write_str(open)?;
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    f.write_str(" ")?;
                }
                write!(f, "{item}")?;
            }
            f.write_str(close)
        };
        for meta in &self.meta {
            write!(f, "^{meta} ")?;
        }
        match &self.kind {
            Kind::Bool(value) => write!(f, "{value}"),
            Kind::Int(value) => write!(f, "{value}"),
            Kind::Float(text) => f.write_str(text),
            Kind::Char(c) => write_char(f, *c),
            Kind::String(text) => {
                f.write_str("\"")?;
                for c in text.chars() {
                    match c {
                        '"' => f.write_str("\\\"")?,
                        '\\' => f.write_str("\\\\")?,
                        '\n' => f.write_str("\\n")?,
                        '\r' => f.write_str("\\r")?,
                        '\t' => f.write_str("\\t")?,
                        c if c.is_control() => write!(f, "\\u{:04X}", c as u32)?,
                        c => write!(f, "{c}")?,
                    }
                }
                f.write_str("\"")
            }
            Kind::Symbol(symbol) => write!(f, "{symbol}"),
            Kind::Keyword(symbol) => write!(f, ":{symbol}"),
            Kind::List(list) => items(f, "(", list, ")"),
            Kind::Vector(vector) => items(f, "[", vector, "]"),
            Kind::Map(map) => items(f, "{", map, "}"),
            Kind::Set(set) => items(f, "#{", set, "}"),
        }
    }
}
