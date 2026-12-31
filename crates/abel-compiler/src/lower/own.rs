//! Decides who owns each reference.
//!
//! Every counted value has one owner at a time: a local, or the expression being
//! evaluated. Functions own their arguments. Working backwards from the end of a
//! function, the first use found of a local is its last one, and takes over its
//! reference; earlier uses make a new one. A local that one branch needs and another
//! doesn't is dropped at the start of the branch that doesn't, so exactly the locals
//! that are still needed own a value at any point. Tail calls and early returns need
//! nothing more.

use crate::LocalId;
use crate::ir::{Code, Expr, ExprKind, LoopId, Place, Use};
use crate::layout::Layouts;
use std::collections::{BTreeSet, HashMap};

type Live = BTreeSet<LocalId>;

struct Pass<'a> {
    layouts: Layouts<'a>,
    code_locals: &'a mut Vec<crate::types::Type>,
    /// What stays alive when each loop repeats.
    loops: HashMap<LoopId, Live>,
}

pub fn own(layouts: Layouts, code: &mut Code) {
    for function in &mut code.functions {
        let mut pass = Pass { layouts, code_locals: &mut code.locals, loops: HashMap::new() };
        pass.spill(&mut function.body);
        let mut live = Live::new();
        pass.expr(&mut function.body, &mut live);
        let unused = pass.counted(&function.params).filter(|p| !live.contains(p)).collect();
        drop_first(unused, &mut function.body);
        debug_assert!(live.iter().all(|l| function.params.contains(l)), "{live:?}");
    }
}

/// Makes an expression drop some locals before anything else.
fn drop_first(locals: Vec<LocalId>, expr: &mut Expr) {
    if !locals.is_empty() {
        let (ty, span) = (expr.ty.clone(), expr.span);
        *expr = Expr::new(ty, span, ExprKind::Drop(locals, Box::new(take(expr))));
    }
}

fn take(expr: &mut Expr) -> Expr {
    let unit = Expr::new(crate::types::Type::UNIT, expr.span, ExprKind::Unit);
    std::mem::replace(expr, unit)
}

/// Makes an expression evaluate some values first.
fn bind_all(bindings: Vec<(LocalId, Expr)>, expr: &mut Expr) {
    for (local, value) in bindings.into_iter().rev() {
        let (ty, span) = (expr.ty.clone(), expr.span);
        let kind = ExprKind::Let(local, Box::new(value), Box::new(take(expr)));
        *expr = Expr::new(ty, span, kind);
    }
}

impl Pass<'_> {
    fn is_counted(&self, local: LocalId) -> bool {
        self.layouts.is_counted(&self.code_locals[local.0 as usize])
    }

    fn counted<'l>(&'l self, locals: &'l [LocalId]) -> impl Iterator<Item = LocalId> + 'l {
        locals.iter().copied().filter(|l| self.is_counted(*l))
    }

    /// Returning early abandons what is on the stack, and so does waiting. Where an operand
    /// can do that, this gives it and those before it a local each, so that nothing is on
    /// the stack then. Returns whether the expression can.
    fn spill(&mut self, expr: &mut Expr) -> bool {
        let operands = match &mut expr.kind {
            ExprKind::Op(_, all)
            | ExprKind::Call(_, all)
            | ExprKind::CallValue(all)
            | ExprKind::Closure(_, all)
            | ExprKind::Make(_, all)
            | ExprKind::Array(all)
            | ExprKind::Recur(_, _, all) => all,
            ExprKind::Let(_, value, body) => {
                let (a, b) = (self.spill(value), self.spill(body));
                return a || b;
            }
            ExprKind::Do(first, last) => {
                let any = self.spill_all(first);
                return self.spill(last) || any;
            }
            ExprKind::If(condition, then, other) => {
                let all = [condition, then, other].map(|e| self.spill(e));
                return all.contains(&true);
            }
            ExprKind::Loop(l) => {
                let any = self.spill_all(&mut l.values);
                return self.spill(&mut l.body) || any;
            }
            ExprKind::Return(value) => {
                self.spill(value);
                return true;
            }
            ExprKind::Await(wait) => {
                // Only the call itself may be left to do.
                self.spill(&mut wait.call);
                let mut bindings = Vec::new();
                while let ExprKind::Let(local, value, inner) = &mut wait.call.kind {
                    bindings.push((*local, take(value)));
                    wait.call = take(inner);
                }
                bind_all(bindings, expr);
                return true;
            }
            _ => return false,
        };
        let returns: Vec<bool> = operands.iter_mut().map(|e| self.spill(e)).collect();
        let Some(last) = returns.iter().rposition(|r| *r) else { return false };
        let mut bindings = Vec::new();
        for (index, operand) in operands[..=last].iter_mut().enumerate() {
            // Those before it must still be evaluated first.
            if index == last || !operand.is_settled() {
                self.code_locals.push(operand.ty.clone());
                let local = LocalId(self.code_locals.len() as u32 - 1);
                let read = ExprKind::Local(local, Use::Copy);
                let read = Expr::new(operand.ty.clone(), operand.span, read);
                bindings.push((local, std::mem::replace(operand, read)));
            }
        }
        bind_all(bindings, expr);
        true
    }

    fn spill_all(&mut self, exprs: &mut [Expr]) -> bool {
        let returns: Vec<bool> = exprs.iter_mut().map(|e| self.spill(e)).collect();
        returns.contains(&true)
    }

    fn all(&mut self, exprs: &mut [Expr], live: &mut Live) {
        for expr in exprs.iter_mut().rev() {
            self.expr(expr, live);
        }
    }

    fn place(&self, place: &mut Place, live: &mut Live) {
        place.last = self.is_counted(place.local) && live.insert(place.local);
    }

    /// Takes the locals that are needed after `expr` and leaves those needed before it.
    fn expr(&mut self, expr: &mut Expr, live: &mut Live) {
        match &mut expr.kind {
            ExprKind::Local(local, usage) => {
                *usage = match self.is_counted(*local) && live.insert(*local) {
                    true => Use::Move,
                    false => Use::Copy,
                };
            }
            ExprKind::Project(place) | ExprKind::Matches(place, _) => self.place(place, live),
            ExprKind::Op(op, args) => {
                // An operation that only looks at a value needn't own it, if a local
                // keeps it until the operation is done.
                let after = live.clone();
                self.all(args, live);
                for (index, arg) in args.iter_mut().enumerate() {
                    match &mut arg.kind {
                        ExprKind::Local(local, usage)
                            if op.borrows(index) && after.contains(local) =>
                        {
                            *usage = Use::Borrow;
                        }
                        ExprKind::Project(place)
                            if op.borrows(index) && after.contains(&place.local) =>
                        {
                            place.borrowed = true;
                        }
                        _ => {}
                    }
                }
            }
            ExprKind::Call(_, args)
            | ExprKind::CallValue(args)
            | ExprKind::Closure(_, args)
            | ExprKind::Make(_, args)
            | ExprKind::Array(args) => self.all(args, live),
            ExprKind::Let(local, value, body) => {
                self.expr(body, live);
                if self.is_counted(*local) && !live.remove(local) {
                    drop_first(vec![*local], body);
                }
                self.expr(value, live);
            }
            ExprKind::Do(first, last) => {
                self.expr(last, live);
                self.all(first, live);
            }
            ExprKind::If(condition, then, other) => {
                let mut other_live = live.clone();
                self.expr(then, live);
                self.expr(other, &mut other_live);
                drop_first(other_live.difference(live).copied().collect(), then);
                drop_first(live.difference(&other_live).copied().collect(), other);
                live.append(&mut other_live);
                self.expr(condition, live);
            }
            ExprKind::Loop(l) => {
                let mut kept = live.clone();
                let (mut used, mut bound) = (Live::new(), Live::new());
                locals_in(&l.body, &mut used, &mut bound);
                bound.extend(&l.params);
                kept.extend(used.difference(&bound).filter(|l| self.is_counted(**l)));
                self.loops.insert(l.id, kept);
                self.expr(&mut l.body, live);
                let params: Vec<_> = self.counted(&l.params).collect();
                let unused = params.iter().copied().filter(|p| !live.contains(p)).collect();
                drop_first(unused, &mut l.body);
                live.extend(&params);
                for (param, value) in l.params.iter().zip(&mut l.values).rev() {
                    live.remove(param);
                    self.expr(value, live);
                }
            }
            ExprKind::Recur(id, _, args) => {
                *live = self.loops[id].clone();
                self.all(args, live);
            }
            ExprKind::Await(wait) => self.expr(&mut wait.call, live),
            ExprKind::Return(value) => {
                live.clear();
                self.expr(value, live);
            }
            ExprKind::Unit
            | ExprKind::Bool(_)
            | ExprKind::Char(_)
            | ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::String(_)
            | ExprKind::Value(_) => {}
            ExprKind::Drop(..) => unreachable!("this pass runs once"),
            ExprKind::Import(..) => unreachable!("imports aren't compiled from source"),
        }
    }
}

/// Finds the locals that an expression reads and those it binds.
pub(crate) fn locals_in(expr: &Expr, used: &mut Live, bound: &mut Live) {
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
