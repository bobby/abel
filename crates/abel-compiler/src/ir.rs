//! Typed code: every expression has a concrete type and every name is resolved.
//!
//! `infer` produces it without regard to memory. `lower` then decides which uses move a value
//! and where values are dropped, among other things.

use crate::modes::{Declared, Modes};
use crate::op::Op;
use crate::types::Type;
use crate::wit::Import;
use crate::{DefId, LocalId};
use abel_syntax::Span;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// The code of one definition. The first function is the definition itself (or a
/// value's initializer), and the others are its local functions.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Code {
    pub functions: Vec<Function>,
    /// Types of all locals, shared by the functions.
    pub locals: Vec<Type>,
    /// Their names, or nothing for those that the source doesn't name. Later phases add
    /// locals without names.
    pub names: Vec<String>,
    /// What was written about who owns their values.
    pub declared: BTreeMap<LocalId, Declared>,
}

impl Code {
    /// Code that is one function.
    pub(crate) fn of(function: Function, locals: Vec<Type>) -> Self {
        let functions = vec![function];
        Self { functions, locals, names: Vec::new(), declared: BTreeMap::new() }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Function {
    pub name: String,
    /// How many of the parameters are captured locals, which come first.
    pub captures: usize,
    pub params: Vec<LocalId>,
    pub ret: Type,
    /// What the result's type says about functions in it, if it has an annotation.
    pub ret_modes: Option<Modes>,
    /// Whether it is compiled so that it can wait. See `suspend`.
    pub suspends: bool,
    /// Whether it is a copy of a function of the library, which others may have in their code.
    pub is_library: bool,
    pub body: Expr,
}

/// Identifies a loop within a definition.
pub type LoopId = u32;

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Expr {
    pub ty: Type,
    pub span: Span,
    pub kind: ExprKind,
}

/// What reading a local does to the value's reference count.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Use {
    /// The local keeps its value, so the reader gets its own reference.
    Copy,
    /// The reader takes over the local's reference.
    Move,
    /// The reader only looks at the value while the local keeps it.
    Borrow,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum ExprKind {
    Unit,
    Bool(bool),
    Char(char),
    Int(i128),
    /// Bits of an `f32` or `f64`.
    Float(u64),
    String(Arc<str>),
    Local(LocalId, Use),
    /// The value of a definition, which stays there.
    Value(DefId, Use),
    Op(Op, Vec<Expr>),
    Call(Callee, Vec<Expr>),
    /// Calls a function value, which comes first.
    CallValue(Vec<Expr>),
    /// A call of something that may suspend.
    Await(Box<Await>),
    /// A function value. The expressions are what it captures.
    Closure(Callee, Vec<Expr>),
    /// Makes a dynamic value from what its methods capture, which is the same for all of them.
    /// Each comes with whether it may suspend. Only `lower` makes these: before, it is a record
    /// of functions.
    Dynamic(Vec<(Callee, bool)>, Vec<Expr>),
    /// A record or tuple, or the given case of a variant.
    Make(usize, Vec<Expr>),
    Array(Vec<Expr>),
    /// Part of a local's value.
    Project(Place),
    /// Whether a local's value has a certain shape.
    Matches(Place, Pattern),
    Let(LocalId, Box<Expr>, Box<Expr>),
    /// All but the last are evaluated for their effects.
    Do(Vec<Expr>, Box<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Loop(Loop),
    Recur(LoopId, Vec<LocalId>, Vec<Expr>),
    /// Leaves the function.
    Return(Box<Expr>),
    /// Calls an import with the function's parameters, which it drops. Nothing else is
    /// in such a function.
    /// Calls an import, given which parameters are handles that it gives back.
    Import(Arc<Import>, Arc<[bool]>),
    /// Drops locals, then evaluates the expression.
    Drop(Vec<LocalId>, Box<Expr>),
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Loop {
    pub id: LoopId,
    /// The locals that `recur` sets. A function that uses `recur` on itself has a loop
    /// over its own parameters around its body.
    pub params: Vec<LocalId>,
    /// Initial values, which are left out for a function's parameters.
    pub values: Vec<Expr>,
    pub body: Box<Expr>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Await {
    /// A `Call` or a `CallValue`.
    pub call: Expr,
    /// Identifies this place in the function, starting from 1. A tail call has none,
    /// since nothing follows it.
    pub point: Option<u32>,
    /// The locals that still have a value and are needed later.
    pub kept: Vec<LocalId>,
}

/// A path into a local's value.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Place {
    pub local: LocalId,
    /// The case and the field to take at each step. Records have one case.
    pub path: Vec<(usize, usize)>,
    /// Whether this is the last use of the local, so that it must be dropped.
    pub last: bool,
    /// Whether the part is only looked at while the local keeps it.
    pub borrowed: bool,
    /// Whether the part leaves the local, whose last use comes soon after.
    pub taken: bool,
    /// At the last use, the paths of the parts that were taken before.
    pub gone: Vec<Vec<(usize, usize)>>,
}

impl Place {
    pub fn new(local: LocalId, path: Vec<(usize, usize)>) -> Self {
        Self { local, path, last: false, borrowed: false, taken: false, gone: Vec::new() }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Pattern {
    Any,
    Bool(bool),
    Char(char),
    Int(i128),
    String(Arc<str>),
    /// A case of a variant, or a record or tuple, with patterns for some fields.
    Case(usize, Vec<(usize, Pattern)>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Callee {
    Def(DefId),
    /// An index into the definition's functions.
    Local(usize),
}

impl Expr {
    pub fn new(ty: Type, span: Span, kind: ExprKind) -> Self {
        Self { ty, span, kind }
    }

    /// Whether it doesn't matter when this is evaluated.
    pub fn is_settled(&self) -> bool {
        matches!(
            self.kind,
            ExprKind::Unit
                | ExprKind::Bool(_)
                | ExprKind::Char(_)
                | ExprKind::Int(_)
                | ExprKind::Float(_)
                | ExprKind::Local(..)
        )
    }

    /// Calls `visit` on each direct part, in the order they are evaluated.
    pub fn parts(&self, visit: &mut dyn FnMut(&Expr)) {
        match &self.kind {
            ExprKind::Op(_, all)
            | ExprKind::Call(_, all)
            | ExprKind::CallValue(all)
            | ExprKind::Closure(_, all)
            | ExprKind::Dynamic(_, all)
            | ExprKind::Make(_, all)
            | ExprKind::Array(all)
            | ExprKind::Recur(_, _, all) => all.iter().for_each(visit),
            ExprKind::Let(_, value, body) => {
                visit(value);
                visit(body);
            }
            ExprKind::Do(first, last) => {
                first.iter().for_each(&mut *visit);
                visit(last);
            }
            ExprKind::If(condition, then, other) => {
                visit(condition);
                visit(then);
                visit(other);
            }
            ExprKind::Loop(l) => {
                l.values.iter().for_each(&mut *visit);
                visit(&l.body);
            }
            ExprKind::Await(wait) => visit(&wait.call),
            ExprKind::Return(value) | ExprKind::Drop(_, value) => visit(value),
            ExprKind::Unit
            | ExprKind::Bool(_)
            | ExprKind::Char(_)
            | ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::String(_)
            | ExprKind::Local(..)
            | ExprKind::Value(..)
            | ExprKind::Import(..)
            | ExprKind::Project(_)
            | ExprKind::Matches(..) => {}
        }
    }

    /// The same as `parts`, to change them.
    pub fn parts_mut(&mut self, visit: &mut dyn FnMut(&mut Expr)) {
        match &mut self.kind {
            ExprKind::Op(_, all)
            | ExprKind::Call(_, all)
            | ExprKind::CallValue(all)
            | ExprKind::Closure(_, all)
            | ExprKind::Dynamic(_, all)
            | ExprKind::Make(_, all)
            | ExprKind::Array(all)
            | ExprKind::Recur(_, _, all) => all.iter_mut().for_each(visit),
            ExprKind::Let(_, value, body) => {
                visit(value);
                visit(body);
            }
            ExprKind::Do(first, last) => {
                first.iter_mut().for_each(&mut *visit);
                visit(last);
            }
            ExprKind::If(condition, then, other) => {
                visit(condition);
                visit(then);
                visit(other);
            }
            ExprKind::Loop(l) => {
                l.values.iter_mut().for_each(&mut *visit);
                visit(&mut l.body);
            }
            ExprKind::Await(wait) => visit(&mut wait.call),
            ExprKind::Return(value) | ExprKind::Drop(_, value) => visit(value),
            ExprKind::Unit
            | ExprKind::Bool(_)
            | ExprKind::Char(_)
            | ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::String(_)
            | ExprKind::Local(..)
            | ExprKind::Value(..)
            | ExprKind::Import(..)
            | ExprKind::Project(_)
            | ExprKind::Matches(..) => {}
        }
    }
}

/// Finds the locals that an expression reads and those it binds.
pub(crate) fn locals_in(expr: &Expr, used: &mut BTreeSet<LocalId>, bound: &mut BTreeSet<LocalId>) {
    match &expr.kind {
        ExprKind::Drop(locals, _) => used.extend(locals),
        ExprKind::Local(local, _) => {
            used.insert(*local);
        }
        ExprKind::Project(place) | ExprKind::Matches(place, _) => {
            used.insert(place.local);
        }
        ExprKind::Let(local, ..) => {
            bound.insert(*local);
        }
        ExprKind::Loop(l) => bound.extend(&l.params),
        _ => {}
    }
    expr.parts(&mut |part| locals_in(part, used, bound));
}
