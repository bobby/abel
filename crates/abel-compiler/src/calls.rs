//! What may be called while a value is computed.
//!
//! A value can hold functions that nothing calls yet, such as the handlers in a table of routes. So
//! this doesn't follow everything that is named, but only what runs. A function value counts as
//! called if something that runs calls a function value of its type. The methods of dynamic values are
//! told apart.
//!
//! One case isn't found: a value that calls what the computation of another has put into an atom. Such
//! a call does work unless it has to wait, and that is an error by the function's type.

use crate::DefId;
use crate::ir::{Callee, Expr, ExprKind, Function};
use crate::op::Op;
use crate::state::{DefKind, State};
use crate::types::{Con, Type};

/// A definition, and the position of a function in its code.
type Target = (DefId, usize);

/// What tells function values apart.
#[derive(PartialEq)]
struct Shape {
    /// For a method of a dynamic value, the type of that and the position of the method.
    method: Option<(Type, usize)>,
    /// The parameters and the result.
    parts: Vec<Type>,
}

impl Shape {
    /// Whether one could be the other. Nothing is known about a variable.
    fn fits(&self, other: &Self) -> bool {
        self.method == other.method && fits(&self.parts, &other.parts)
    }
}

#[derive(Default)]
pub(crate) struct Calls {
    /// What may be called, each with the position of what calls it.
    all: Vec<(Target, usize)>,
    /// The function values that were made.
    made: Vec<(Shape, Target)>,
    /// Those that were called, with the position of what does it.
    called: Vec<(Shape, usize)>,
}

impl Calls {
    /// Starts with what computes a value.
    pub fn of(state: &State, value: DefId) -> Self {
        let mut calls = Self { all: vec![((value, 0), 0)], ..Self::default() };
        let mut next = 0;
        while let Some(((id, index), _)) = calls.all.get(next).copied() {
            if let Some(function) = function(state, (id, index)) {
                calls.visit(state, &function.body, next);
            }
            next += 1;
        }
        calls
    }

    /// Each definition whose code may run, with those through which it is called, from the inside.
    pub fn definitions(&self) -> impl Iterator<Item = (DefId, Vec<DefId>)> {
        self.all.iter().map(|((id, _), by)| {
            let mut through = Vec::new();
            let mut at = *by;
            while at != 0 {
                let ((user, _), by) = self.all[at];
                // A local function and what contains it are the same to a reader.
                if user != *id && through.last() != Some(&user) {
                    through.push(user);
                }
                at = by;
            }
            (*id, through)
        })
    }

    fn call(&mut self, target: Target, by: usize) {
        if !self.all.iter().any(|(known, _)| *known == target) {
            self.all.push((target, by));
        }
    }

    fn make(&mut self, state: &State, target: Target, method: Option<(Type, usize)>) {
        if self.made.iter().any(|(shape, known)| *known == target && shape.method == method) {
            return;
        }
        let Some(code) = state.code(target.0) else { return };
        let function = &code.functions[target.1];
        let params = function.params[function.captures..].iter();
        let params = params.map(|param| &code.locals[param.0 as usize]);
        let parts = params.chain([&function.ret]).map(plain).collect();
        let shape = Shape { method, parts };
        let by = self.called.iter().find(|(called, _)| called.fits(&shape)).map(|(_, by)| *by);
        self.made.push((shape, target));
        if let Some(by) = by {
            self.call(target, by);
        }
    }

    fn call_value(&mut self, ty: &Type, method: Option<(Type, usize)>, by: usize) {
        let Type::Con(Con::Fn, parts) = ty else { return };
        let parts = parts[..parts.len() - 1].iter().map(plain).collect();
        let shape = Shape { method, parts };
        if self.called.iter().any(|(known, _)| *known == shape) {
            return;
        }
        let made = self.made.iter().filter(|(made, _)| made.fits(&shape));
        let targets: Vec<_> = made.map(|(_, target)| *target).collect();
        self.called.push((shape, by));
        for target in targets {
            self.call(target, by);
        }
    }

    fn visit(&mut self, state: &State, expr: &Expr, at: usize) {
        let own = self.all[at].0.0;
        let target = |callee: &Callee| match callee {
            Callee::Def(id) => (*id, 0),
            Callee::Local(index) => (own, *index),
        };
        match &expr.kind {
            // What it holds was made when it was computed.
            ExprKind::Value(id, _) => self.call((*id, 0), at),
            ExprKind::Call(callee, _) => self.call(target(callee), at),
            ExprKind::CallValue(all) => {
                let method = match &all[0].kind {
                    ExprKind::Project(place) => {
                        let local =
                            state.code(own).map(|code| &code.locals[place.local.0 as usize]);
                        let value = local.filter(|ty| state.dynamic_protocol(ty).is_some());
                        value.zip(place.path.last()).map(|(ty, (_, field))| (plain(ty), *field))
                    }
                    _ => None,
                };
                self.call_value(&all[0].ty, method, at);
            }
            ExprKind::Closure(callee, _) => self.make(state, target(callee), None),
            ExprKind::Make(_, methods) if state.dynamic_protocol(&expr.ty).is_some() => {
                for (field, method) in methods.iter().enumerate() {
                    if let ExprKind::Closure(callee, _) = &method.kind {
                        self.make(state, target(callee), Some((plain(&expr.ty), field)));
                    }
                    method.parts(&mut |part| self.visit(state, part, at));
                }
                return;
            }
            ExprKind::Op(Op::Replace(id), _) => self.call((*id, 0), at),
            // These call what they are given, or give it another type to call it later.
            ExprKind::Op(
                Op::TaskStart | Op::TaskStartRoot | Op::Finally | Op::OnDrop | Op::BoundHide,
                all,
            ) => all.iter().for_each(|part| self.call_value(&part.ty, None, at)),
            _ => {}
        }
        expr.parts(&mut |part| self.visit(state, part, at));
    }
}

fn function(state: &State, (id, index): Target) -> Option<&Function> {
    state.code(id)?.functions.get(index)
}

/// A type without what it says about waiting: a function that never waits can take the place of one
/// that may.
fn plain(ty: &Type) -> Type {
    match ty {
        Type::Con(Con::Suspension(_), _) => Type::suspension(false),
        Type::Con(con, parts) if !parts.is_empty() => {
            Type::new(con.clone(), parts.iter().map(plain))
        }
        _ => ty.clone(),
    }
}

fn fits(a: &[Type], b: &[Type]) -> bool {
    a.len() == b.len()
        && a.iter().zip(b).all(|pair| match pair {
            (Type::Var(_), _) | (_, Type::Var(_)) => true,
            (Type::Con(a, all), Type::Con(b, others)) => a == b && fits(all, others),
            (a, b) => a == b,
        })
}

impl State {
    fn code(&self, id: DefId) -> Option<&crate::ir::Code> {
        match &self.def(id).kind {
            Some(DefKind::Function { code, .. } | DefKind::Value { code, .. }) => Some(code),
            _ => None,
        }
    }
}
