//! Decides who owns each reference.
//!
//! Every counted value has one owner at a time: a local, or the expression being
//! evaluated. Functions own their arguments. Working backwards from the end of a
//! function, the first use found of a local is its last one, and takes over its
//! reference; earlier uses make a new one. A local that one branch needs and another
//! doesn't is dropped at the start of the branch that doesn't, so exactly the locals
//! that are still needed own a value at any point. Tail calls and early returns need
//! nothing more.
//!
//! Where a value is taken apart at its last use, its parts move out of it. A box that nothing else
//! refers to is then only freed, and the next box of that size gets its memory.
//!
//! Locals that `borrow` found to be borrowed own nothing. What a call only borrows is dropped after
//! it, if it isn't needed any more.

use super::borrow::is_constant;
use crate::LocalId;
use crate::ir::{Callee, Code, Expr, ExprKind, LoopId, Place, Use, locals_in};
use crate::layout::Layouts;
use crate::state::State;
use crate::types::Type;
use std::collections::{BTreeSet, HashMap, HashSet};

type Live = BTreeSet<LocalId>;

/// What `borrow` found out, for one function.
pub(super) struct Lent<'a> {
    pub state: &'a State,
    pub session: bool,
    /// Whether to leave out everything that only saves work.
    pub naive: bool,
    /// The locals that don't own their values.
    pub locals: HashSet<LocalId>,
    /// Whether a function borrows a parameter.
    pub by: &'a dyn Fn(Callee, usize) -> bool,
}

struct Pass<'a> {
    layouts: Layouts<'a>,
    lent: Lent<'a>,
    code_locals: &'a mut Vec<Type>,
    /// What stays alive when each loop repeats.
    loops: HashMap<LoopId, Live>,
}

pub fn own<'a>(code: &mut Code, lent: impl Fn(usize) -> Lent<'a>) {
    for (index, function) in code.functions.iter_mut().enumerate() {
        let lent = lent(index);
        let mut pass = Pass {
            layouts: Layouts::new(lent.state),
            lent,
            code_locals: &mut code.locals,
            loops: HashMap::new(),
        };
        pass.spill(&mut function.body);
        let mut live = Live::new();
        pass.expr(&mut function.body, &mut live);
        if !pass.lent.naive {
            pass.take_parts(&mut function.body);
        }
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
    let unit = Expr::new(Type::UNIT, expr.span, ExprKind::Unit);
    std::mem::replace(expr, unit)
}

/// Makes whoever gets the value of an expression only look at it.
fn lend(expr: &mut Expr) {
    match &mut expr.kind {
        ExprKind::Local(_, usage) | ExprKind::Value(_, usage) => *usage = Use::Borrow,
        ExprKind::Project(place) => place.borrowed = true,
        ExprKind::Let(_, _, value) | ExprKind::Do(_, value) | ExprKind::Drop(_, value) => {
            lend(value);
        }
        ExprKind::If(_, then, other) => {
            lend(then);
            lend(other);
        }
        ExprKind::Loop(l) => lend(&mut l.body),
        _ => {}
    }
}

/// Visits values that are evaluated directly one after another and only name something: those of
/// locals, and then the arguments of what follows, which it returns.
fn parts_taken<'e>(expr: &'e mut Expr, visit: &mut impl FnMut(&mut Expr)) -> &'e mut Expr {
    let is_name = |value: &Expr| value.is_settled() || matches!(value.kind, ExprKind::Project(_));
    let is_step = match &expr.kind {
        ExprKind::Let(_, value, _) => is_name(value),
        ExprKind::Drop(..) => true,
        _ => false,
    };
    if !is_step {
        if let ExprKind::Make(_, args)
        | ExprKind::Array(args)
        | ExprKind::Call(_, args)
        | ExprKind::Closure(_, args)
        | ExprKind::Dynamic(_, args)
        | ExprKind::Recur(_, _, args) = &mut expr.kind
        {
            args.iter_mut().take_while(|arg| is_name(arg)).for_each(visit);
        }
        return expr;
    }
    match &mut expr.kind {
        ExprKind::Let(_, value, body) => {
            visit(value);
            parts_taken(body, visit)
        }
        ExprKind::Drop(_, body) => parts_taken(body, visit),
        _ => unreachable!(),
    }
}

/// Makes an expression evaluate some values first.
pub(super) fn bind_all(bindings: Vec<(LocalId, Expr)>, expr: &mut Expr) {
    for (local, value) in bindings.into_iter().rev() {
        let (ty, span) = (expr.ty.clone(), expr.span);
        let kind = ExprKind::Let(local, Box::new(value), Box::new(take(expr)));
        *expr = Expr::new(ty, span, kind);
    }
}

impl Pass<'_> {
    /// Whether a local has a reference of its own.
    fn is_owner(&self, local: LocalId) -> bool {
        !self.lent.locals.contains(&local)
            && self.layouts.is_counted(&self.code_locals[local.0 as usize])
    }

    fn new_local(&mut self, ty: &Type) -> LocalId {
        self.code_locals.push(ty.clone());
        LocalId(self.code_locals.len() as u32 - 1)
    }

    /// Whether an argument can be lent as it is.
    fn has_name(&self, arg: &Expr) -> bool {
        matches!(arg.kind, ExprKind::Local(..) | ExprKind::Project(_))
            || is_constant(self.lent.state, arg, self.lent.session)
    }

    /// Which arguments of a call the function only borrows.
    fn borrows(&self, callee: Callee, args: &[Expr]) -> Vec<bool> {
        let is_lent = |(index, arg): (usize, &Expr)| {
            self.layouts.is_counted(&arg.ty) && (self.lent.by)(callee, index)
        };
        args.iter().enumerate().map(is_lent).collect()
    }

    fn counted<'l>(&'l self, locals: &'l [LocalId]) -> impl Iterator<Item = LocalId> + 'l {
        locals.iter().copied().filter(|l| self.is_owner(*l))
    }

    /// Returning early abandons what is on the stack, and so does waiting. Where an operand
    /// can do that, this gives it and those before it a local each, so that nothing is on
    /// the stack then. Returns whether the expression can.
    ///
    /// An argument that is lent to a function also gets a local, which keeps it until the call
    /// is done.
    fn spill(&mut self, expr: &mut Expr) -> bool {
        let lent = match &expr.kind {
            ExprKind::Call(callee, args) => self.borrows(*callee, args),
            _ => Vec::new(),
        };
        let operands = match &mut expr.kind {
            ExprKind::Op(_, all)
            | ExprKind::Call(_, all)
            | ExprKind::CallValue(all)
            | ExprKind::Closure(_, all)
            | ExprKind::Dynamic(_, all)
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
        let is_lent =
            |index: usize| lent.get(index) == Some(&true) && !self.has_name(&operands[index]);
        let needs_local = |index: &usize| returns[*index] || is_lent(*index);
        let Some(last) = (0..operands.len()).rev().find(needs_local) else { return false };
        let mut bindings = Vec::new();
        for (index, operand) in operands[..=last].iter_mut().enumerate() {
            // Those before it must still be evaluated first.
            if index == last || !operand.is_settled() {
                let local = self.new_local(&operand.ty);
                let read = ExprKind::Local(local, Use::Copy);
                let read = Expr::new(operand.ty.clone(), operand.span, read);
                bindings.push((local, std::mem::replace(operand, read)));
            }
        }
        bind_all(bindings, expr);
        returns.contains(&true)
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

    /// A local gets a value, and may only borrow it.
    fn name(&self, local: LocalId, value: &mut Expr) {
        if self.lent.locals.contains(&local) {
            lend(value);
        }
    }

    /// Where locals get parts of a value one after another and that isn't needed afterwards, each
    /// of them takes its part, instead of sharing it with a value that is about to be dropped.
    fn take_parts(&self, expr: &mut Expr) {
        let mut places = Vec::new();
        parts_taken(expr, &mut |value| {
            places.push(match &value.kind {
                ExprKind::Project(place) => place.clone(),
                ExprKind::Local(local, _) => Place::new(*local, Vec::new()),
                _ => return,
            });
        });
        for index in 0..places.len() {
            let place = &places[index];
            let same = |other: &&Place| other.local == place.local;
            let later: Vec<_> = places[index + 1..].iter().filter(same).collect();
            let is_apart = |other: &&Place| {
                !other.path.starts_with(&place.path) && !place.path.starts_with(&other.path)
            };
            let can = !place.last
                && !place.borrowed
                && self.is_owner(place.local)
                && later.last().is_some_and(|last| last.last)
                && later.iter().all(is_apart)
                && !self.is_in_box(place);
            places[index].taken = can;
        }
        for index in 0..places.len() {
            if places[index].last {
                let local = places[index].local;
                let taken = places[..index].iter().filter(|p| p.taken && p.local == local);
                places[index].gone = taken.map(|p| p.path.clone()).collect();
            }
        }
        let mut places = places.into_iter();
        let rest = parts_taken(expr, &mut |value| match &mut value.kind {
            ExprKind::Project(place) => *place = places.next().unwrap(),
            ExprKind::Local(..) => _ = places.next(),
            _ => {}
        });
        rest.parts_mut(&mut |part| self.take_parts(part));
    }

    /// Whether a box holds more than the part, or the part is a method, which shares what the
    /// others hold.
    fn is_in_box(&self, place: &Place) -> bool {
        let mut ty = self.code_locals[place.local.0 as usize].clone();
        for (step, (case, index)) in place.path.iter().enumerate() {
            let Some(mut cases) = self.layouts.cases(&ty) else { return true };
            let slot = cases.cases[*case].swap_remove(*index);
            if slot.boxed && step + 1 < place.path.len() {
                return true;
            }
            ty = slot.ty;
        }
        false
    }

    fn place(&self, place: &mut Place, live: &mut Live) {
        place.last = self.is_owner(place.local) && live.insert(place.local);
    }

    /// Takes the locals that are needed after `expr` and leaves those needed before it.
    fn expr(&mut self, expr: &mut Expr, live: &mut Live) {
        match &mut expr.kind {
            ExprKind::Local(local, usage) => {
                *usage = match self.is_owner(*local) && live.insert(*local) {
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
                    if let ExprKind::Local(local, _) | ExprKind::Project(Place { local, .. }) =
                        &arg.kind
                        && op.borrows(index)
                        && (after.contains(local) || self.lent.locals.contains(local))
                    {
                        lend(arg);
                    } else if op.borrows(index)
                        && is_constant(self.lent.state, arg, self.lent.session)
                    {
                        lend(arg);
                    }
                }
            }
            ExprKind::Call(callee, args) => {
                let borrows = self.borrows(*callee, args);
                // What is lent must stay until the call is done, also if another argument
                // is the same value.
                let mut kept = Live::new();
                for (arg, _) in args.iter().zip(&borrows).filter(|(_, lent)| **lent) {
                    if let ExprKind::Local(local, _) | ExprKind::Project(Place { local, .. }) =
                        &arg.kind
                        && self.is_owner(*local)
                        && live.insert(*local)
                    {
                        kept.insert(*local);
                    }
                }
                self.all(args, live);
                args.iter_mut().zip(borrows).filter(|(_, lent)| *lent).for_each(|(a, _)| lend(a));
                if !kept.is_empty() {
                    let (ty, span) = (expr.ty.clone(), expr.span);
                    let result = self.new_local(&ty);
                    let usage = if self.is_owner(result) { Use::Move } else { Use::Copy };
                    let mut read = Expr::new(ty.clone(), span, ExprKind::Local(result, usage));
                    drop_first(kept.into_iter().collect(), &mut read);
                    let kind = ExprKind::Let(result, Box::new(take(expr)), Box::new(read));
                    *expr = Expr::new(ty, span, kind);
                }
            }
            ExprKind::CallValue(args)
            | ExprKind::Closure(_, args)
            | ExprKind::Dynamic(_, args)
            | ExprKind::Make(_, args)
            | ExprKind::Array(args) => self.all(args, live),
            ExprKind::Let(local, value, body) => {
                self.expr(body, live);
                if self.is_owner(*local) && !live.remove(local) {
                    drop_first(vec![*local], body);
                }
                self.expr(value, live);
                self.name(*local, value);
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
                kept.extend(used.difference(&bound).filter(|l| self.is_owner(**l)));
                self.loops.insert(l.id, kept);
                self.expr(&mut l.body, live);
                let params: Vec<_> = self.counted(&l.params).collect();
                let unused = params.iter().copied().filter(|p| !live.contains(p)).collect();
                drop_first(unused, &mut l.body);
                live.extend(&params);
                for (param, value) in l.params.iter().zip(&mut l.values).rev() {
                    live.remove(param);
                    self.expr(value, live);
                    self.name(*param, value);
                }
            }
            ExprKind::Recur(id, params, args) => {
                *live = self.loops[id].clone();
                self.all(args, live);
                params.iter().zip(args).for_each(|(param, value)| self.name(*param, value));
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
            | ExprKind::Value(..) => {}
            ExprKind::Drop(..) => unreachable!("this pass runs once"),
            ExprKind::Import(..) => unreachable!("imports aren't compiled from source"),
        }
    }
}
