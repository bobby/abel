//! Finds out what functions that wait must save.
//!
//! A function that may suspend leaves in the middle and is entered again later, when its
//! WebAssembly locals are gone. `infer` marks each call that may suspend with `Await`,
//! and `own` makes sure that nothing else is on the stack there. `plan` then numbers these
//! places and finds the locals to save at each. `emit::suspend` generates the code.

use crate::ir::{Code, Expr, ExprKind, LoopId, locals_in};
use crate::state::State;
use crate::{DefId, LocalId};
use std::collections::{BTreeSet, HashMap};

/// How the core name of an async export starts.
pub const LIFT: &str = "[async-lift]";

type Live = BTreeSet<LocalId>;

impl State {
    pub(crate) fn is_async_import(&self, id: DefId) -> bool {
        self.import(id).is_some_and(|import| import.suspends)
    }
}

/// Plans the functions of a definition whose ownership is decided.
pub(crate) fn plan(code: &mut Code) {
    for function in code.functions.iter_mut().filter(|f| f.suspends) {
        number(&mut function.body, true, &mut 0);
        save(&mut function.body, &mut Live::new(), &mut HashMap::new());
    }
}

/// Numbers the calls after which the function goes on, in the order of the code.
fn number(expr: &mut Expr, tail: bool, last: &mut u32) {
    match &mut expr.kind {
        ExprKind::Await(wait) => {
            if !tail {
                *last += 1;
                wait.point = Some(*last);
            }
        }
        ExprKind::Let(_, value, body) => {
            number(value, false, last);
            number(body, tail, last);
        }
        ExprKind::Do(first, body) => {
            first.iter_mut().for_each(|expr| number(expr, false, last));
            number(body, tail, last);
        }
        ExprKind::If(condition, then, other) => {
            number(condition, false, last);
            number(then, tail, last);
            number(other, tail, last);
        }
        ExprKind::Loop(l) => {
            l.values.iter_mut().for_each(|expr| number(expr, false, last));
            number(&mut l.body, tail, last);
        }
        ExprKind::Drop(_, body) => number(body, tail, last),
        ExprKind::Return(value) => number(value, true, last),
        // `own` moved those in the operands of other expressions to a `let`.
        _ => debug_assert!(first_point(expr).is_none()),
    }
}

/// The first place in an expression where the function can continue.
pub(crate) fn first_point(expr: &Expr) -> Option<u32> {
    if let ExprKind::Await(wait) = &expr.kind {
        return wait.point;
    }
    let mut found = None;
    expr.parts(&mut |part| found = found.or_else(|| first_point(part)));
    found
}

/// Visits the places in an expression where the function can continue.
pub(crate) fn points<'a>(expr: &'a Expr, all: &mut Vec<&'a crate::ir::Await>) {
    match &expr.kind {
        ExprKind::Await(wait) if wait.point.is_some() => all.push(wait),
        ExprKind::Let(_, value, body) => {
            points(value, all);
            points(body, all);
        }
        ExprKind::Do(first, body) => {
            first.iter().for_each(|expr| points(expr, all));
            points(body, all);
        }
        ExprKind::If(condition, then, other) => {
            [condition, then, other].into_iter().for_each(|expr| points(expr, all));
        }
        ExprKind::Loop(l) => {
            l.values.iter().for_each(|expr| points(expr, all));
            points(&l.body, all);
        }
        ExprKind::Drop(_, body) | ExprKind::Return(body) => points(body, all),
        _ => {}
    }
}

/// Takes the locals that are needed after `expr` and leaves those needed before it, as
/// `own` does, but for locals of all types. A counted local that is needed still has its
/// value, and all others were moved or dropped.
fn save(expr: &mut Expr, live: &mut Live, loops: &mut HashMap<LoopId, Live>) {
    let all = |exprs: &mut [Expr], live: &mut Live, loops: &mut HashMap<LoopId, Live>| {
        exprs.iter_mut().rev().for_each(|expr| save(expr, live, loops));
    };
    match &mut expr.kind {
        ExprKind::Local(local, _) => {
            live.insert(*local);
        }
        ExprKind::Project(place) | ExprKind::Matches(place, _) => {
            live.insert(place.local);
        }
        ExprKind::Op(_, args)
        | ExprKind::Call(_, args)
        | ExprKind::CallValue(args)
        | ExprKind::Closure(_, args)
        | ExprKind::Dynamic(_, args)
        | ExprKind::Make(_, args)
        | ExprKind::Array(args) => all(args, live, loops),
        ExprKind::Await(wait) => {
            wait.kept = live.iter().copied().collect();
            save(&mut wait.call, live, loops);
        }
        ExprKind::Let(local, value, body) => {
            save(body, live, loops);
            live.remove(local);
            save(value, live, loops);
        }
        ExprKind::Do(first, last) => {
            save(last, live, loops);
            all(first, live, loops);
        }
        ExprKind::Drop(locals, body) => {
            save(body, live, loops);
            live.extend(locals.iter());
        }
        ExprKind::If(condition, then, other) => {
            let mut other_live = live.clone();
            save(then, live, loops);
            save(other, &mut other_live, loops);
            live.append(&mut other_live);
            save(condition, live, loops);
        }
        ExprKind::Loop(l) => {
            let (mut used, mut bound) = (Live::new(), Live::new());
            locals_in(&l.body, &mut used, &mut bound);
            bound.extend(&l.params);
            loops.insert(l.id, live.union(&(&used - &bound)).copied().collect());
            save(&mut l.body, live, loops);
            live.extend(&l.params);
            for (param, value) in l.params.iter().zip(&mut l.values).rev() {
                live.remove(param);
                save(value, live, loops);
            }
        }
        ExprKind::Recur(id, _, args) => {
            *live = loops[id].clone();
            all(args, live, loops);
        }
        ExprKind::Return(value) => {
            live.clear();
            save(value, live, loops);
        }
        ExprKind::Unit
        | ExprKind::Bool(_)
        | ExprKind::Char(_)
        | ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::String(_)
        | ExprKind::Value(..)
        | ExprKind::Import(..) => {}
    }
}
