use crate::types::{Mask, Prim};

/// Operations that compile to WebAssembly instructions. Operands are evaluated in
/// order, and all of them have one type unless noted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Add,
    Sub,
    Mul,
    /// Division of decimal numbers.
    Div,
    /// Integer division, rounding toward zero.
    Quot,
    /// Remainder with the sign of the dividend.
    Rem,
    /// Remainder with the sign of the divisor.
    Mod,
    Neg,
    Abs,
    Min,
    Max,
    WrappingAdd,
    WrappingSub,
    WrappingMul,
    AddOverflows,
    SubOverflows,
    MulOverflows,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    BitAnd,
    BitOr,
    BitXor,
    BitNot,
    /// Shifts take an amount of any integer type.
    Shl,
    Shr,
    Sqrt,
    Floor,
    Ceil,
    Trunc,
    /// Conversion that traps if the value doesn't fit.
    Convert(Prim),
    /// Integer conversion that keeps the low bits.
    Wrap(Prim),
}

/// How a built-in name applies its operation.
#[derive(Clone, Copy, Debug)]
pub enum Builtin {
    /// Exactly the operation's own arity.
    Exact(Op, usize),
    /// Two or more operands, combined from the left.
    Fold(Op),
    /// Two or more operands, comparing each with the next.
    Chain(Op),
    /// `-`: negation or subtraction.
    Minus,
    /// The operation with a constant second operand.
    With(Op, i128),
    /// Comparison with zero.
    Zero(Op),
    Not,
}

pub const BUILTINS: &[(&str, Builtin)] = {
    use Builtin::*;
    &[
        ("+", Fold(Op::Add)),
        ("-", Minus),
        ("*", Fold(Op::Mul)),
        ("/", Fold(Op::Div)),
        ("quot", Exact(Op::Quot, 2)),
        ("rem", Exact(Op::Rem, 2)),
        ("mod", Exact(Op::Mod, 2)),
        ("abs", Exact(Op::Abs, 1)),
        ("min", Fold(Op::Min)),
        ("max", Fold(Op::Max)),
        ("inc", With(Op::Add, 1)),
        ("dec", With(Op::Sub, 1)),
        ("wrapping-add", Exact(Op::WrappingAdd, 2)),
        ("wrapping-sub", Exact(Op::WrappingSub, 2)),
        ("wrapping-mul", Exact(Op::WrappingMul, 2)),
        ("add-overflows?", Exact(Op::AddOverflows, 2)),
        ("sub-overflows?", Exact(Op::SubOverflows, 2)),
        ("mul-overflows?", Exact(Op::MulOverflows, 2)),
        ("=", Chain(Op::Eq)),
        ("not=", Exact(Op::Ne, 2)),
        ("<", Chain(Op::Lt)),
        ("<=", Chain(Op::Le)),
        (">", Chain(Op::Gt)),
        (">=", Chain(Op::Ge)),
        ("zero?", Zero(Op::Eq)),
        ("pos?", Zero(Op::Gt)),
        ("neg?", Zero(Op::Lt)),
        ("not", Not),
        ("bit-and", Fold(Op::BitAnd)),
        ("bit-or", Fold(Op::BitOr)),
        ("bit-xor", Fold(Op::BitXor)),
        ("bit-not", Exact(Op::BitNot, 1)),
        ("bit-shift-left", Exact(Op::Shl, 2)),
        ("bit-shift-right", Exact(Op::Shr, 2)),
        ("sqrt", Exact(Op::Sqrt, 1)),
        ("floor", Exact(Op::Floor, 1)),
        ("ceil", Exact(Op::Ceil, 1)),
        ("trunc", Exact(Op::Trunc, 1)),
        ("s8", Exact(Op::Convert(Prim::S8), 1)),
        ("s16", Exact(Op::Convert(Prim::S16), 1)),
        ("s32", Exact(Op::Convert(Prim::S32), 1)),
        ("s64", Exact(Op::Convert(Prim::S64), 1)),
        ("u8", Exact(Op::Convert(Prim::U8), 1)),
        ("u16", Exact(Op::Convert(Prim::U16), 1)),
        ("u32", Exact(Op::Convert(Prim::U32), 1)),
        ("u64", Exact(Op::Convert(Prim::U64), 1)),
        ("f32", Exact(Op::Convert(Prim::F32), 1)),
        ("f64", Exact(Op::Convert(Prim::F64), 1)),
        ("char", Exact(Op::Convert(Prim::Char), 1)),
        ("wrapping-s8", Exact(Op::Wrap(Prim::S8), 1)),
        ("wrapping-s16", Exact(Op::Wrap(Prim::S16), 1)),
        ("wrapping-s32", Exact(Op::Wrap(Prim::S32), 1)),
        ("wrapping-s64", Exact(Op::Wrap(Prim::S64), 1)),
        ("wrapping-u8", Exact(Op::Wrap(Prim::U8), 1)),
        ("wrapping-u16", Exact(Op::Wrap(Prim::U16), 1)),
        ("wrapping-u32", Exact(Op::Wrap(Prim::U32), 1)),
        ("wrapping-u64", Exact(Op::Wrap(Prim::U64), 1)),
    ]
};

pub fn builtin(name: &str) -> Option<Builtin> {
    BUILTINS.iter().find(|(n, _)| *n == name).map(|(_, b)| *b)
}

impl Op {
    /// The operand types the operation accepts.
    pub fn accepts(self) -> Mask {
        match self {
            Op::Add | Op::Sub | Op::Mul | Op::Min | Op::Max => Mask::NUMBER,
            Op::Div | Op::Sqrt | Op::Floor | Op::Ceil | Op::Trunc => Mask::FLOAT,
            Op::Neg | Op::Abs => Mask::SIGNED,
            Op::Quot
            | Op::Rem
            | Op::Mod
            | Op::WrappingAdd
            | Op::WrappingSub
            | Op::WrappingMul
            | Op::AddOverflows
            | Op::SubOverflows
            | Op::MulOverflows
            | Op::BitAnd
            | Op::BitOr
            | Op::BitXor
            | Op::BitNot
            | Op::Shl
            | Op::Shr
            | Op::Wrap(_) => Mask::INT,
            Op::Eq | Op::Ne => Mask::EQUATABLE,
            Op::Lt | Op::Le | Op::Gt | Op::Ge => Mask::ORDERED,
            Op::Convert(Prim::Char) => Mask::INT,
            Op::Convert(to) if to.is_float() => Mask::NUMBER,
            Op::Convert(_) => Mask::ORDERED,
        }
    }

    /// The result type, if it isn't the operands' type.
    pub fn result(self) -> Option<Prim> {
        match self {
            Op::AddOverflows
            | Op::SubOverflows
            | Op::MulOverflows
            | Op::Eq
            | Op::Ne
            | Op::Lt
            | Op::Le
            | Op::Gt
            | Op::Ge => Some(Prim::Bool),
            Op::Convert(to) | Op::Wrap(to) => Some(to),
            _ => None,
        }
    }
}
