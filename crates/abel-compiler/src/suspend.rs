//! Prepares functions that wait for other components.
//!
//! So far this is an experiment: an async export can call async imports, one after the
//! other. Such a function is split where it waits. `linearize` puts each call that may
//! suspend directly in a `let` of its own, on the path that every call of the function
//! takes. `own` can then treat the call like any other: when it starts, exactly the
//! locals that the rest of the function mentions still have a value, so those are what
//! must be saved. `emit::suspend` generates the parts.

use crate::ir::{Callee, Code, Expr, ExprKind, Use};
use crate::own::locals_in;
use crate::state::State;
use crate::types::Type;
use crate::{DefId, LocalId};
use abel_syntax::{Diagnostic, Span};
use std::collections::BTreeSet;

/// How the core name of an async export starts.
pub const LIFT: &str = "[async-lift]";

impl State {
    /// Whether calling a definition may suspend.
    pub(crate) fn suspends(&self, id: DefId) -> bool {
        self.is_async_export(id) || self.import(id).is_some_and(|import| import.suspends)
    }

    pub(crate) fn is_async_export(&self, id: DefId) -> bool {
        // A function that is being specialized now isn't among the definitions yet.
        let def = self.defs.get(id.0 as usize);
        def.and_then(|def| def.export_name.as_ref()).is_some_and(|name| name.starts_with(LIFT))
    }
}

/// The definition that an expression calls or refers to, if that may suspend.
fn suspending(state: &State, expr: &Expr) -> Option<DefId> {
    match expr.kind {
        ExprKind::Call(Callee::Def(id), _) | ExprKind::Closure(Callee::Def(id), _) => {
            state.suspends(id).then_some(id)
        }
        _ => None,
    }
}

fn find(state: &State, expr: &Expr) -> Option<(DefId, Span)> {
    let mut found = suspending(state, expr).map(|id| (id, expr.span));
    expr.parts(&mut |part| found = found.or_else(|| find(state, part)));
    found
}

/// Whether code waits for something.
pub(crate) fn waits(state: &State, code: &Code) -> bool {
    code.functions.iter().any(|f| find(state, &f.body).is_some())
}

/// The next call that may suspend, from the start of a function's body or from what
/// follows another such call. Returns the local for its result, the call and what
/// follows it.
pub(crate) fn next<'a>(state: &State, mut expr: &'a Expr) -> Option<(LocalId, &'a Expr, &'a Expr)> {
    loop {
        expr = match &expr.kind {
            ExprKind::Let(local, value, rest) if suspending(state, value).is_some() => {
                return Some((*local, value, rest));
            }
            ExprKind::Let(_, _, rest) | ExprKind::Do(_, rest) | ExprKind::Drop(_, rest) => rest,
            _ => return None,
        }
    }
}

/// The locals that an expression needs from outside.
pub(crate) fn needs(expr: &Expr) -> BTreeSet<LocalId> {
    let (mut used, mut bound) = (BTreeSet::new(), BTreeSet::new());
    locals_in(expr, &mut used, &mut bound);
    used.difference(&bound).copied().collect()
}

pub(crate) fn linearize(
    state: &State,
    id: Option<DefId>,
    code: &mut Code,
) -> Result<(), Diagnostic> {
    let (main, others) = code.functions.split_first_mut().unwrap();
    let is_export = id.is_some_and(|id| state.is_async_export(id));
    let mut outside = others.iter().find_map(|f| find(state, &f.body));
    if !is_export {
        outside = outside.or_else(|| find(state, &main.body));
    }
    if let Some((callee, span)) = outside {
        let message =
            format!("`{}` may suspend, which isn't supported here yet", name(state, callee));
        return Err(Diagnostic::at(span, message, "").note(
            "for now, only the body of a function that implements an async export can call it",
        ));
    }
    if find(state, &main.body).is_none() {
        return Ok(());
    }
    let mut pass = Pass { state, locals: &mut code.locals, bindings: Vec::new() };
    let unit = Expr::new(Type::UNIT, main.body.span, ExprKind::Unit);
    let mut body = pass.expr(std::mem::replace(&mut main.body, unit))?;
    for (local, value) in pass.bindings.into_iter().rev() {
        let (ty, span) = (body.ty.clone(), body.span);
        body = Expr::new(ty, span, ExprKind::Let(local, Box::new(value), Box::new(body)));
    }
    main.body = body;
    Ok(())
}

fn name(state: &State, id: DefId) -> &str {
    &state.def(id).name
}

struct Pass<'a> {
    state: &'a State,
    locals: &'a mut Vec<Type>,
    /// What to evaluate first, in order.
    bindings: Vec<(LocalId, Expr)>,
}

impl Pass<'_> {
    /// Gives a value a local, returning an expression that reads it.
    fn bind(&mut self, value: Expr) -> Expr {
        if value.is_settled() {
            return value;
        }
        self.locals.push(value.ty.clone());
        let local = LocalId(self.locals.len() as u32 - 1);
        let read = Expr::new(value.ty.clone(), value.span, ExprKind::Local(local, Use::Copy));
        self.bindings.push((local, value));
        read
    }

    /// Moves everything up to the last call that may suspend to `bindings`, returning
    /// what remains.
    fn expr(&mut self, mut expr: Expr) -> Result<Expr, Diagnostic> {
        let Some((callee, span)) = find(self.state, &expr) else { return Ok(expr) };
        let is_call = suspending(self.state, &expr).is_some();
        match &mut expr.kind {
            ExprKind::Closure(Callee::Def(id), _) if self.state.suspends(*id) => {
                let message =
                    format!("`{}` may suspend, so it can't be a value yet", name(self.state, *id));
                Err(Diagnostic::at(expr.span, message, ""))
            }
            ExprKind::Call(Callee::Def(id), _) if self.state.is_async_export(*id) => {
                let message =
                    format!("the async export `{}` can't be called yet", name(self.state, *id));
                Err(Diagnostic::at(expr.span, message, ""))
            }
            ExprKind::Op(_, all)
            | ExprKind::Call(_, all)
            | ExprKind::CallValue(all)
            | ExprKind::Closure(_, all)
            | ExprKind::Make(_, all)
            | ExprKind::Array(all) => {
                let last = all.iter().rposition(|e| find(self.state, e).is_some());
                // Nothing may be left to do between the call's arguments and the call.
                let count = if is_call { all.len() } else { last.unwrap() + 1 };
                for operand in &mut all[..count] {
                    let unit = Expr::new(Type::UNIT, operand.span, ExprKind::Unit);
                    let value = self.expr(std::mem::replace(operand, unit))?;
                    *operand = self.bind(value);
                }
                Ok(if is_call { self.bind(expr) } else { expr })
            }
            ExprKind::Let(..) => {
                let ExprKind::Let(local, value, body) = expr.kind else { unreachable!() };
                let value = self.expr(*value)?;
                self.bindings.push((local, value));
                self.expr(*body)
            }
            ExprKind::Do(..) => {
                let ExprKind::Do(first, last) = expr.kind else { unreachable!() };
                for value in first {
                    let value = self.expr(value)?;
                    self.bind(value);
                }
                self.expr(*last)
            }
            ExprKind::If(condition, then, other)
                if find(self.state, then).is_none() && find(self.state, other).is_none() =>
            {
                let unit = Expr::new(Type::UNIT, condition.span, ExprKind::Unit);
                **condition = self.expr(std::mem::replace(condition, unit))?;
                Ok(expr)
            }
            ExprKind::Return(value) => {
                let unit = Expr::new(Type::UNIT, value.span, ExprKind::Unit);
                **value = self.expr(std::mem::replace(value, unit))?;
                Ok(expr)
            }
            _ => {
                let message = format!(
                    "`{}` may suspend, which isn't supported here yet",
                    name(self.state, callee)
                );
                Err(Diagnostic::at(span, message, "")
                    .note("for now, it can't be called in a branch or a loop"))
            }
        }
    }
}
