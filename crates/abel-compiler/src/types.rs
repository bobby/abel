use std::fmt;
use std::sync::Arc;

/// The scalar types, and `unit` for functions that return nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(u8)]
pub enum Prim {
    S8,
    S16,
    S32,
    S64,
    U8,
    U16,
    U32,
    U64,
    F32,
    F64,
    Char,
    Bool,
    Unit,
}

impl Prim {
    pub const ALL: [Prim; 13] = [
        Prim::S8,
        Prim::S16,
        Prim::S32,
        Prim::S64,
        Prim::U8,
        Prim::U16,
        Prim::U32,
        Prim::U64,
        Prim::F32,
        Prim::F64,
        Prim::Char,
        Prim::Bool,
        Prim::Unit,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Prim::S8 => "s8",
            Prim::S16 => "s16",
            Prim::S32 => "s32",
            Prim::S64 => "s64",
            Prim::U8 => "u8",
            Prim::U16 => "u16",
            Prim::U32 => "u32",
            Prim::U64 => "u64",
            Prim::F32 => "f32",
            Prim::F64 => "f64",
            Prim::Char => "char",
            Prim::Bool => "bool",
            Prim::Unit => "unit",
        }
    }

    pub fn from_name(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|p| p.name() == name)
    }

    pub fn is_int(self) -> bool {
        Mask::INT.contains(self)
    }

    pub fn is_float(self) -> bool {
        Mask::FLOAT.contains(self)
    }

    /// Whether an integer type is signed.
    pub fn is_signed(self) -> bool {
        matches!(self, Prim::S8 | Prim::S16 | Prim::S32 | Prim::S64)
    }

    /// Width of a number.
    pub fn bits(self) -> u32 {
        match self {
            Prim::S8 | Prim::U8 => 8,
            Prim::S16 | Prim::U16 => 16,
            Prim::S32 | Prim::U32 | Prim::F32 => 32,
            Prim::S64 | Prim::U64 | Prim::F64 => 64,
            Prim::Char | Prim::Bool | Prim::Unit => unreachable!(),
        }
    }

    /// Smallest and largest values of an integer type.
    pub fn range(self) -> (i128, i128) {
        match self.is_signed() {
            true => (-(1 << (self.bits() - 1)), (1 << (self.bits() - 1)) - 1),
            false => (0, (1 << self.bits()) - 1),
        }
    }
}

impl fmt::Display for Prim {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// The set of scalar types that something might still have.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mask(u16);

impl Mask {
    pub const SIGNED_INT: Mask = Mask(0b1111);
    pub const INT: Mask = Mask(0xff);
    pub const FLOAT: Mask = Mask(0b11 << 8);
    pub const NUMBER: Mask = Mask(Self::INT.0 | Self::FLOAT.0);
    /// Numbers that can be negated.
    pub const SIGNED: Mask = Mask(Self::SIGNED_INT.0 | Self::FLOAT.0);
    pub const S64_OR_F64: Mask = Mask(Mask::of(Prim::S64).0 | Mask::of(Prim::F64).0);
    pub const ORDERED: Mask = Mask(Self::NUMBER.0 | Mask::of(Prim::Char).0);

    pub const fn of(prim: Prim) -> Mask {
        Mask(1 << prim as u16)
    }

    pub fn contains(self, prim: Prim) -> bool {
        self.0 & Mask::of(prim).0 != 0
    }

    /// The types in both sets, or `None` if there are none.
    pub fn meet(self, other: Mask) -> Option<Mask> {
        (self.0 & other.0 != 0).then_some(Mask(self.0 & other.0))
    }

    pub fn is_within(self, other: Mask) -> bool {
        self.0 & !other.0 == 0
    }

    pub fn single(self) -> Option<Prim> {
        self.0.is_power_of_two().then(|| Prim::ALL[self.0.trailing_zeros() as usize])
    }
}

impl fmt::Display for Mask {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(prim) = self.single() {
            return write!(f, "`{prim}`");
        }
        f.write_str(match *self {
            Mask::SIGNED_INT => "a signed integer",
            Mask::INT => "an integer",
            Mask::FLOAT => "a decimal number",
            Mask::NUMBER | Mask::S64_OR_F64 => "a number",
            Mask::SIGNED => "a signed number",
            Mask::ORDERED => "a number or character",
            _ => {
                let names: Vec<_> = Prim::ALL
                    .into_iter()
                    .filter(|p| self.contains(*p))
                    .map(|p| format!("`{p}`"))
                    .collect();
                return f.write_str(&names.join(" or "));
            }
        })
    }
}

/// A complete type.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Type {
    Prim(Prim),
    /// A constructor applied to types.
    Con(Con, Arc<[Type]>),
}

/// What builds a type from others.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Con {
    /// A function. The parts are its parameters, then its result.
    Fn,
    /// A record or variant.
    Named(Arc<Named>),
    Option,
    /// The parts are the types of a success and of an error.
    Result,
    Tuple,
    Array,
    String,
}

/// Identifies a record or variant type. Redefining a type gives it a new identity.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypeId(pub(crate) u32);

/// The identity of a type, with its name for messages.
#[derive(Clone, Debug)]
pub struct Named {
    pub id: TypeId,
    pub name: String,
}

impl PartialEq for Named {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}

impl Eq for Named {}

impl std::hash::Hash for Named {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.id.hash(state);
    }
}

impl Con {
    /// Writes the constructor applied to parts that are written already.
    pub(crate) fn show(&self, parts: &[String]) -> String {
        let name = match (self, parts) {
            (Con::Fn, [params @ .., ret]) => return format!("(Fn [{}] {ret})", params.join(" ")),
            (Con::Fn, []) => unreachable!("a function has a result"),
            (Con::Named(named), _) => &named.name,
            (Con::Option, _) => "Option",
            (Con::Result, _) => "Result",
            (Con::Tuple, _) => "Tuple",
            (Con::Array, _) => "Array",
            (Con::String, _) => "string",
        };
        match parts {
            [] => name.to_owned(),
            parts => format!("({name} {})", parts.join(" ")),
        }
    }
}

impl Type {
    pub const UNIT: Type = Type::Prim(Prim::Unit);

    pub fn new(con: Con, parts: impl IntoIterator<Item = Type>) -> Self {
        Type::Con(con, parts.into_iter().collect())
    }

    pub fn string() -> Self {
        Type::new(Con::String, [])
    }

    /// The record or variant it is.
    pub fn named(&self) -> Option<&Named> {
        match self {
            Type::Con(Con::Named(named), _) => Some(named),
            _ => None,
        }
    }

    /// The scalar type, for places that allow nothing else.
    pub fn prim(&self) -> Prim {
        match self {
            Type::Prim(prim) => *prim,
            Type::Con(..) => panic!("`{self}` isn't a scalar type"),
        }
    }
}

impl From<Prim> for Type {
    fn from(prim: Prim) -> Self {
        Type::Prim(prim)
    }
}

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Type::Prim(prim) => prim.fmt(f),
            Type::Con(con, parts) => {
                f.write_str(&con.show(&parts.iter().map(Type::to_string).collect::<Vec<_>>()))
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Signature {
    pub params: Vec<Type>,
    pub ret: Type,
}

/// Writes the function's type.
impl fmt::Display for Signature {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let parts: Vec<_> = self.params.iter().chain([&self.ret]).map(Type::to_string).collect();
        f.write_str(&Con::Fn.show(&parts))
    }
}
