//! Typed code: every expression has a concrete type and every name is resolved.

use crate::op::Op;
use crate::types::Prim;
use crate::{DefId, LocalId};
use abel_syntax::Span;

/// The code of one definition. The first function is the definition itself (or a
/// value's initializer), and the others are its local functions.
#[derive(Debug)]
pub struct Code {
    pub functions: Vec<Function>,
    /// Types of all locals, shared by the functions.
    pub locals: Vec<Prim>,
}

#[derive(Debug)]
pub struct Function {
    pub name: String,
    /// Captured locals come first.
    pub params: Vec<LocalId>,
    pub ret: Prim,
    pub body: Expr,
}

/// Identifies a loop within a definition.
pub type LoopId = u32;

#[derive(Debug)]
pub struct Expr {
    pub ty: Prim,
    pub span: Span,
    pub kind: ExprKind,
}

#[derive(Debug)]
pub enum ExprKind {
    Unit,
    Bool(bool),
    Char(char),
    Int(i128),
    /// Bits of an `f32` or `f64`.
    Float(u64),
    Local(LocalId),
    Value(DefId),
    Op(Op, Vec<Expr>),
    Call(Callee, Vec<Expr>),
    Let(Vec<(LocalId, Expr)>, Box<Expr>),
    /// All but the last are evaluated for their effects.
    Do(Vec<Expr>, Box<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    /// A function that uses `recur` on itself has a loop with no bindings around its
    /// body, and `Recur` names the parameters.
    Loop(LoopId, Vec<(LocalId, Expr)>, Box<Expr>),
    Recur(LoopId, Vec<LocalId>, Vec<Expr>),
}

#[derive(Clone, Copy, Debug)]
pub enum Callee {
    Def(DefId),
    /// An index into the definition's functions.
    Local(usize),
}
