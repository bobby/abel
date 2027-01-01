use crate::DefId;
use crate::modes::{Modes, write_modes};
use crate::op::Op;
use abel_syntax::Span;
use serde::{Deserialize, Serialize};
use std::fmt;
use std::sync::Arc;

/// The scalar types, and `unit` for functions that return nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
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
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Mask(u16);

impl Mask {
    pub const SIGNED_INT: Mask = Mask(0b1111);
    pub const INT: Mask = Mask(0xff);
    pub const FLOAT: Mask = Mask(0b11 << 8);
    pub const NUMBER: Mask = Mask(Self::INT.0 | Self::FLOAT.0);
    /// Numbers that can be negated.
    pub const SIGNED: Mask = Mask(Self::SIGNED_INT.0 | Self::FLOAT.0);
    /// What a name that starts as an integer literal can be.
    pub(crate) const NAMED: Mask =
        Mask(Mask::of(Prim::S64).0 | Mask::of(Prim::U64).0 | Mask::of(Prim::F64).0);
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

    /// The types that `keep` accepts, or `None` if it accepts none.
    pub(crate) fn filter(self, keep: impl Fn(Prim) -> bool) -> Option<Mask> {
        let all = Prim::ALL.into_iter().filter(|prim| self.contains(*prim) && keep(*prim));
        let mask = all.fold(0, |mask, prim| mask | Mask::of(prim).0);
        (mask != 0).then_some(Mask(mask))
    }

    pub fn is_within(self, other: Mask) -> bool {
        self.0 & !other.0 == 0
    }

    /// Whether this is the undecided type of a name that starts as an integer literal.
    pub(crate) fn is_named(self) -> bool {
        self.is_within(Mask::NAMED) && self.contains(Prim::S64) && self.single().is_none()
    }

    pub(crate) fn with(self, prims: impl IntoIterator<Item = Prim>) -> Mask {
        prims.into_iter().fold(self, |all, prim| Mask(all.0 | Mask::of(prim).0))
    }

    /// The sets of up to `max` of its types, apart from the empty one.
    pub(crate) fn subsets(self, max: usize) -> impl Iterator<Item = Mask> {
        let all = (1..=self.0).filter(move |set| set & !self.0 == 0);
        all.filter(move |set| set.count_ones() as usize <= max).map(Mask)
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
            Mask::NUMBER => "a number",
            mask if mask.is_named() => "a number",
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

/// A type of collection that functions such as `conj` work with. If nothing decides
/// between several, it is the first.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[repr(u8)]
pub enum Collection {
    Vec,
    Map,
    Set,
    Array,
}

impl Collection {
    pub(crate) const ALL: [Collection; 4] =
        [Collection::Vec, Collection::Map, Collection::Set, Collection::Array];

    pub fn name(self) -> &'static str {
        match self {
            Collection::Vec => "Vec",
            Collection::Map => "Map",
            Collection::Set => "Set",
            Collection::Array => "Array",
        }
    }
}

/// The types of collections that something might still have.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Collections(u8);

impl Collections {
    pub const ANY: Collections = Collections(0b1111);
    /// Those whose items have positions.
    pub const ORDERED: Collections =
        Collections(1 << Collection::Vec as u8 | 1 << Collection::Array as u8);
    /// Those whose items have keys.
    pub const KEYED: Collections = Collections(Self::ORDERED.0 | 1 << Collection::Map as u8);

    pub const fn of(kind: Collection) -> Self {
        Collections(1 << kind as u8)
    }

    pub fn contains(self, kind: Collection) -> bool {
        self.0 & Self::of(kind).0 != 0
    }

    pub fn meet(self, other: Self) -> Option<Self> {
        (self.0 & other.0 != 0).then_some(Self(self.0 & other.0))
    }

    pub fn first(self) -> Collection {
        Collection::ALL.into_iter().find(|kind| self.contains(*kind)).expect("it is never empty")
    }

    pub fn single(self) -> Option<Collection> {
        self.0.is_power_of_two().then(|| self.first())
    }
}

impl fmt::Display for Collections {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if *self == Self::ANY {
            return f.write_str("a collection");
        }
        let names = Collection::ALL.into_iter().filter(|kind| self.contains(*kind));
        let names: Vec<_> = names.map(|kind| format!("`{}`", kind.name())).collect();
        write!(f, "a {}", names.join(" or "))
    }
}

/// What is known about a variable that stands for a collection.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Items {
    pub kinds: Collections,
    /// What finds a part of it: a position, or a key of a map, or an item of a set.
    pub key: Type,
    pub value: Type,
    /// What it consists of. Those of a map are tuples of a key and a value.
    pub item: Type,
}

/// A complete type.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Type {
    Prim(Prim),
    /// A constructor applied to types.
    Con(Con, #[serde(with = "crate::snapshot::shared")] Arc<[Type]>),
    /// A parameter of a generic function or type, by position.
    Var(u32),
}

/// What builds a type from others.
///
/// A new one must follow the rules for every kind of value in section 3.9 of DESIGN.md.
/// The matches that decide about printing, reading and comparing name every constructor,
/// so that none is forgotten.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Con {
    /// A function. The parts are its parameters, its result, and a `Suspension`.
    Fn,
    /// Whether a function may suspend. It is only part of functions.
    Suspension(bool),
    /// A record or variant.
    Named(#[serde(with = "crate::snapshot::shared")] Arc<Named>),
    Option,
    /// The parts are the types of a success and of an error.
    Result,
    Tuple,
    Array,
    String,
    /// A mutable reference.
    Atom,
    /// A reference to an atom that doesn't keep it.
    Weak,
}

/// How a part is written that says that a function may suspend.
const SUSPENDS: &str = "~>";

/// Identifies a record or variant type. Redefining a type gives it a new identity.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct TypeId(pub(crate) u32);

/// The identity of a type, with its name for messages.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Named {
    pub id: TypeId,
    pub name: String,
}

impl Named {
    pub(crate) fn new(id: TypeId, name: &str) -> Self {
        Self { id, name: name.to_owned() }
    }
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
            (Con::Fn, [params @ .., ret, suspension]) => {
                let params = params.join(" ");
                return match &**suspension {
                    SUSPENDS => format!("(Fn [{params}] (~> {ret}))"),
                    _ => format!("(Fn [{params}] {ret})"),
                };
            }
            (Con::Fn, _) => unreachable!("a function has a result"),
            (Con::Suspension(true), _) => SUSPENDS,
            (Con::Suspension(false), _) => "",
            (Con::Named(named), _) => &named.name,
            (Con::Option, _) => "Option",
            (Con::Result, _) => "Result",
            (Con::Tuple, _) => "Tuple",
            (Con::Array, _) => "Array",
            (Con::String, _) => "string",
            (Con::Atom, _) => "Atom",
            (Con::Weak, _) => "Weak",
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

    pub(crate) fn suspension(suspends: bool) -> Self {
        Type::new(Con::Suspension(suspends), [])
    }

    /// Whether it is a function that may suspend.
    pub(crate) fn suspends(&self) -> bool {
        let Type::Con(Con::Fn, parts) = self else { return false };
        parts.last() == Some(&Type::suspension(true))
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

    /// Replaces variables by types.
    pub fn substitute(&self, args: &[Type]) -> Type {
        match self {
            Type::Prim(_) => self.clone(),
            Type::Var(index) => args[*index as usize].clone(),
            Type::Con(_, parts) if parts.is_empty() => self.clone(),
            Type::Con(con, parts) => {
                Type::new(con.clone(), parts.iter().map(|part| part.substitute(args)))
            }
        }
    }

    /// Whether a variable is part of it.
    pub(crate) fn mentions(&self, var: u32) -> bool {
        match self {
            Type::Prim(_) => false,
            Type::Var(index) => *index == var,
            Type::Con(_, parts) => parts.iter().any(|part| part.mentions(var)),
        }
    }

    /// Whether it is made of more than `limit` types.
    pub(crate) fn is_larger_than(&self, limit: usize) -> bool {
        let (mut count, mut open) = (0, vec![self]);
        while let Some(ty) = open.pop() {
            count += 1;
            if count > limit {
                return true;
            }
            if let Type::Con(_, parts) = ty {
                open.extend(parts.iter());
            }
        }
        false
    }

    /// The scalar type, for places that allow nothing else.
    pub fn prim(&self) -> Prim {
        match self {
            Type::Prim(prim) => *prim,
            _ => panic!("`{self}` isn't a scalar type"),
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
            Type::Var(index) => f.write_str(&variable(*index)),
            Type::Con(con, parts) => {
                f.write_str(&con.show(&parts.iter().map(Type::to_string).collect::<Vec<_>>()))
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Signature {
    pub params: Vec<Type>,
    pub ret: Type,
    /// Whether it may suspend, as a part of its type.
    pub(crate) suspension: Type,
}

impl Signature {
    /// Whether calling the function may suspend.
    pub fn suspends(&self) -> bool {
        self.suspension == Type::suspension(true)
    }

    pub(crate) fn new(params: Vec<Type>, ret: Type, suspends: bool) -> Self {
        Self { params, ret, suspension: Type::suspension(suspends) }
    }

    /// The type of the function as a value.
    pub(crate) fn ty(&self) -> Type {
        let rest = [&self.ret, &self.suspension];
        Type::new(Con::Fn, self.params.iter().chain(rest).cloned())
    }
}

/// Writes the function's type.
impl fmt::Display for Signature {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.ty().fmt(f)
    }
}

/// The name of a type variable in messages.
fn variable(index: u32) -> String {
    match char::from_u32('a' as u32 + index).filter(char::is_ascii_lowercase) {
        Some(letter) => letter.to_string(),
        None => format!("a{index}"),
    }
}

/// The type of a function that works for several types.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Generic {
    /// What each variable in the signature can stand for.
    pub vars: Vec<Limits>,
    pub signature: Signature,
    /// Protocols that types made from the variables must implement. Once the function is
    /// compiled, these types are the variables themselves.
    pub(crate) needs: Vec<Need>,
}

/// Identifies a protocol.
#[derive(Debug, Serialize, Deserialize)]
pub(crate) struct ProtocolName {
    pub id: DefId,
    pub name: String,
}

/// A type that must implement a protocol.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub(crate) struct Need {
    pub protocol: Arc<ProtocolName>,
    pub ty: Type,
    /// The calls that lead to this, outermost first.
    pub why: Vec<(Span, String)>,
}

/// Where a requirement comes from makes no difference to a function's type.
impl PartialEq for Need {
    fn eq(&self, other: &Self) -> bool {
        self.protocol.id == other.protocol.id && self.ty == other.ty
    }
}

/// What a type variable can stand for.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct Limits {
    /// Only these types.
    pub mask: Option<Mask>,
    /// Types whose values `=` can compare.
    pub equality: bool,
    /// Types whose values `<` can compare.
    pub order: bool,
    /// Types whose values `read-string` can make.
    pub readable: bool,
    /// For a variable that says whether a function may suspend: other such variables. If
    /// one of those functions may, so may this one.
    pub suspension: Option<Vec<u32>>,
    /// Only these collections.
    pub items: Option<Items>,
}

impl Limits {
    /// What values must be able to do, and an operation that needs it.
    pub(crate) fn abilities(&mut self) -> [(&mut bool, Op); 3] {
        [
            (&mut self.equality, Op::Eq),
            (&mut self.order, Op::Lt),
            (&mut self.readable, Op::Readable),
        ]
    }

    /// A type that the variable can stand for, unless that depends on other variables.
    pub(crate) fn sample(&self) -> Option<Type> {
        if self.items.is_some() {
            return None;
        }
        if self.suspension.is_some() {
            return Some(Type::suspension(false));
        }
        let allowed = |prim: &Prim| self.mask.is_none_or(|mask| mask.contains(*prim));
        [Prim::S64, Prim::F64, Prim::U64, Prim::F32].into_iter().find(allowed).map(Type::from)
    }
}

impl Generic {
    /// Whether anything but the parts of a collection depends on a variable.
    fn is_used(&self, var: u32) -> bool {
        let Signature { params, ret, .. } = &self.signature;
        let limits = &self.vars[var as usize];
        params.iter().chain([ret]).any(|ty| ty.mentions(var))
            || limits.mask.is_some()
            || limits.equality
            || limits.order
            || limits.readable
    }

    /// The signature for some types.
    pub fn specialize(&self, args: &[Type]) -> Signature {
        Signature {
            params: self.signature.params.iter().map(|ty| ty.substitute(args)).collect(),
            ret: self.signature.ret.substitute(args),
            suspension: self.signature.suspension.substitute(args),
        }
    }
}

/// Writes the function's type, followed by what limits its variables.
impl fmt::Display for Generic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.show(&Modes::Plain))
    }
}

impl Generic {
    /// Writes the function's type with what it borrows, followed by what limits its variables.
    pub(crate) fn show(&self, modes: &Modes) -> String {
        // Name only those that are shown.
        let mut names = 0..;
        let mut name = |index| match self.is_used(index) {
            true => Type::Var(names.next().unwrap()),
            false => Type::Var(index),
        };
        let names: Vec<_> = (0..self.vars.len() as u32).map(&mut name).collect();
        let ty = self.specialize(&names).ty();
        let mut shown = write_modes(&ty, modes, &|ty| ty.to_string());
        let mut limits = Vec::new();
        for (var, name) in self.vars.iter().zip(&names) {
            limits.extend(var.mask.map(|mask| format!("{name} is {mask}")));
            if let Some(Items { kinds, key, value, item }) = &var.items {
                // Say only what the rest of the type depends on.
                let shown = |ty: &Type| match ty {
                    Type::Var(index) => self.is_used(*index),
                    _ => true,
                };
                let mut text = format!("{name} is {kinds}");
                if shown(item) {
                    text += &format!(" of {}", item.substitute(&names));
                }
                let parts = [("keys", key), ("values", value)].into_iter();
                let has_keys = kinds.meet(Collections::ORDERED) != Some(*kinds);
                let parts = parts.filter(|(_, ty)| has_keys && shown(ty) && *ty != item);
                let parts: Vec<_> =
                    parts.map(|(what, ty)| format!("{what} {}", ty.substitute(&names))).collect();
                if !parts.is_empty() {
                    text += &format!(" with {}", parts.join(" and "));
                }
                limits.push(text);
            }
            limits.extend(var.equality.then(|| format!("{name} works with `=`")));
            limits.extend(var.order.then(|| format!("{name} works with `<`")));
            limits.extend(var.readable.then(|| format!("{name} works with `read-string`")));
        }
        limits.extend((self.needs.iter()).map(|need| {
            format!("{} implements `{}`", need.ty.substitute(&names), need.protocol.name)
        }));
        if !limits.is_empty() {
            shown += &format!(", where {}", limits.join(" and "));
        }
        if let Type::Var(_) = self.signature.suspension {
            shown += ", which suspends if a function it is given does";
        }
        shown
    }
}
