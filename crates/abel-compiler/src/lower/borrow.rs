//! Finds out what can be borrowed.
//!
//! A parameter is borrowed if the function only looks at its value: then the caller keeps it,
//! and nobody counts. So is a local that names a part of something borrowed, such as the rest
//! of a list, because that part stays as long as the whole does.
//!
//! Functions depend on each other here, also on themselves, so the analysis starts with the
//! assumption that everything is borrowed and takes that back where it is wrong, until
//! nothing changes. It knows all functions of a component. In a session, where a function
//! can be replaced by another one, only local functions borrow.
//!
//! Something that nobody else refers to can be changed in place, but only by its owner. So a
//! function also owns a value if it changes a part of it, or if it uses its parts to make a new
//! value of the same type. It can still borrow one whose parts it only returns or stores.
//!
//! These always own their parameters:
//!
//! - Functions that are called from outside.
//! - Functions that can wait. What they need is kept in a frame, which has to own it.
//! - A parameter that would turn a loop of tail calls into one that needs more and more of the
//!   stack: whoever lends a value must still drop it after the call.

use self::Purpose::{Change, Keep};
use super::Owner;
use crate::LocalId;
use crate::ir::{Callee, Code, Expr, ExprKind, LoopId};
use crate::layout::Layouts;
use crate::op::Op;
use crate::state::State;
use crate::types::{Con, Type};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

/// A function: a definition or the entry, and an index into its functions.
type Function = (Owner, usize);

/// What is borrowed. Local functions use the names of what they capture, so a local is only
/// identified together with its function.
#[derive(Default)]
pub(super) struct Borrowed {
    locals: HashMap<Function, HashSet<LocalId>>,
}

impl Borrowed {
    /// The locals of a function that don't own their values.
    pub fn locals(&self, function: Function) -> HashSet<LocalId> {
        self.locals.get(&function).cloned().unwrap_or_default()
    }

    pub fn has(&self, function: Function, local: LocalId) -> bool {
        self.locals.get(&function).is_some_and(|locals| locals.contains(&local))
    }
}

/// What the owner of a value does with it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Purpose {
    Keep,
    /// It may change the value in place if nothing else refers to it.
    Change,
}

/// How the value of an expression is used.
#[derive(Clone, Copy)]
enum Want {
    /// It gets an owner.
    Own(Purpose),
    /// Something looks at it, and then it isn't needed any more.
    Look,
    /// This local is to be another name for it.
    Name(LocalId),
}

pub(super) struct Analysis<'a> {
    state: &'a State,
    params: HashMap<Function, &'a [LocalId]>,
    /// Whether other definitions can be replaced while this code is in use.
    session: bool,
    borrowed: HashSet<(Function, LocalId)>,
    /// The locals whose owner changes them.
    changing: HashSet<(Function, LocalId)>,
    /// The types of what the current function makes from parts.
    makes: Vec<Type>,
    types: &'a [Type],
    /// Functions that can call each other in turn without using more of the stack, by the
    /// number of their group.
    groups: HashMap<Function, usize>,
    current: Function,
    loops: HashMap<LoopId, Vec<LocalId>>,
    changed: bool,
}

/// Finds what is borrowed in some definitions, of which `roots` are called from outside.
pub(super) fn analyze<'a>(
    state: &'a State,
    all: &'a [(Owner, Arc<Code>)],
    roots: &HashSet<Owner>,
    session: bool,
) -> Borrowed {
    let (groups, values) = tail_calls(all);
    let mut analysis = Analysis {
        state,
        params: HashMap::new(),
        session,
        borrowed: HashSet::new(),
        changing: HashSet::new(),
        makes: Vec::new(),
        types: &[],
        groups,
        current: (None, 0),
        loops: HashMap::new(),
        changed: true,
    };
    let layouts = Layouts::new(state);
    let mut awaited = HashSet::new();
    for (owner, code) in all {
        code.functions.iter().for_each(|f| find_awaited(&f.body, *owner, &mut awaited));
    }
    for (owner, code) in all {
        for (index, function) in code.functions.iter().enumerate() {
            let id = (*owner, index);
            analysis.params.insert(id, &function.params);
            if function.suspends
                || awaited.contains(&id)
                || matches!(function.body.kind, ExprKind::Import(..))
            {
                continue;
            }
            let mut locals = Vec::new();
            names(&function.body, &mut locals);
            let is_called_from_outside = index == 0 && roots.contains(owner);
            let is_in_loop = analysis.groups.contains_key(&id) && values.contains(&id);
            match is_called_from_outside || is_in_loop {
                true => locals.retain(|local| !function.params.contains(local)),
                false => locals.extend(&function.params),
            }
            locals.retain(|local| layouts.is_counted(&code.locals[local.0 as usize]));
            analysis.borrowed.extend(locals.into_iter().map(|local| (id, local)));
        }
    }
    while std::mem::take(&mut analysis.changed) {
        for (owner, code) in all {
            for (index, function) in code.functions.iter().enumerate() {
                analysis.current = (*owner, index);
                analysis.types = &code.locals;
                analysis.makes.clear();
                makes(&function.body, &mut analysis.makes);
                analysis.expr(&function.body, Want::Own(Keep), true);
            }
        }
    }
    let mut found = Borrowed::default();
    for (function, local) in analysis.borrowed {
        found.locals.entry(function).or_default().insert(local);
    }
    found
}

/// Whether the value of an expression is there as long as the program. In a session, it can be
/// replaced, and strings are made when they are needed.
pub(super) fn is_constant(state: &State, expr: &Expr, session: bool) -> bool {
    match expr.kind {
        ExprKind::String(_) => !session,
        // Those that `with-redefs` changes have no other owner.
        ExprKind::Value(id, _) => !session && state.replaced_import(id).is_none(),
        _ => false,
    }
}

/// Finds the locals that name the value of an expression.
fn names(expr: &Expr, all: &mut Vec<LocalId>) {
    match &expr.kind {
        ExprKind::Let(local, ..) => all.push(*local),
        ExprKind::Loop(l) => all.extend(&l.params),
        _ => {}
    }
    expr.parts(&mut |part| names(part, all));
}

/// Finds the types of the values that an expression makes from parts.
fn makes(expr: &Expr, all: &mut Vec<Type>) {
    if let ExprKind::Make(_, parts) = &expr.kind
        && !parts.is_empty()
        && !all.contains(&expr.ty)
    {
        all.push(expr.ty.clone());
    }
    expr.parts(&mut |part| makes(part, all));
}

impl Analysis<'_> {
    /// Takes back that a local is borrowed.
    fn own(&mut self, function: Function, local: LocalId, purpose: Purpose) {
        self.changed |= self.borrowed.remove(&(function, local));
        if purpose == Change {
            self.changed |= self.changing.insert((function, local));
        }
    }

    /// What a local's value is needed for.
    fn want(&self, function: Function, local: LocalId) -> Want {
        match (function, local) {
            id if self.borrowed.contains(&id) => Want::Name(local),
            id if self.changing.contains(&id) => Want::Own(Change),
            _ => Want::Own(Keep),
        }
    }

    fn is_borrowed(&self, local: LocalId) -> bool {
        self.borrowed.contains(&(self.current, local))
    }

    /// Whether the value of an operand stays as long as the function runs.
    fn stays(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Local(local, _) => self.is_borrowed(*local),
            ExprKind::Project(place) => self.is_borrowed(place.local),
            _ => !Layouts::new(self.state).is_counted(&expr.ty),
        }
    }

    fn all(&mut self, exprs: &[Expr], want: Want) {
        exprs.iter().for_each(|expr| self.expr(expr, want, false));
    }

    fn expr(&mut self, expr: &Expr, want: Want, tail: bool) {
        match &expr.kind {
            ExprKind::Local(local, _) => match want {
                Want::Own(purpose) => self.own(self.current, *local, purpose),
                Want::Look => {}
                Want::Name(name) => {
                    if !self.is_borrowed(*local) {
                        self.own(self.current, name, Keep);
                    }
                }
            },
            ExprKind::Project(place) => match want {
                Want::Own(purpose) => {
                    let whole = &self.types[place.local.0 as usize];
                    let is_counted = Layouts::new(self.state).is_counted(&expr.ty);
                    if is_counted && (purpose == Change || self.makes.contains(whole)) {
                        self.own(self.current, place.local, Change);
                    }
                }
                Want::Look => {}
                Want::Name(name) => {
                    if !self.is_borrowed(place.local) {
                        self.own(self.current, name, Keep);
                    }
                }
            },
            ExprKind::Value(..) | ExprKind::String(_) => {
                if let Want::Name(name) = want
                    && !is_constant(self.state, expr, self.session)
                {
                    self.own(self.current, name, Keep);
                }
            }
            ExprKind::Let(local, value, body) => {
                self.named(*local, value);
                self.expr(body, want, tail);
            }
            ExprKind::Do(first, last) => {
                self.all(first, Want::Own(Keep));
                self.expr(last, want, tail);
            }
            ExprKind::If(condition, then, other) => {
                self.expr(condition, Want::Own(Keep), false);
                self.expr(then, want, tail);
                self.expr(other, want, tail);
            }
            ExprKind::Loop(l) => {
                l.params.iter().zip(&l.values).for_each(|(param, value)| self.named(*param, value));
                self.loops.insert(l.id, l.params.clone());
                self.expr(&l.body, want, tail);
            }
            ExprKind::Recur(id, _, args) => {
                let params = self.loops[id].clone();
                params.into_iter().zip(args).for_each(|(param, value)| self.named(param, value));
            }
            ExprKind::Return(value) => self.expr(value, Want::Own(Keep), true),
            ExprKind::Drop(..) => unreachable!("this pass comes before `own`"),
            other => {
                match other {
                    ExprKind::Op(op, args) => {
                        for (index, arg) in args.iter().enumerate() {
                            let want = match op.borrows(index) {
                                true => Want::Look,
                                // Arrays and strings grow and change in place.
                                false if index == 0 && is_array(&arg.ty) => Want::Own(Change),
                                false => Want::Own(Keep),
                            };
                            self.argument(arg, want);
                        }
                    }
                    ExprKind::Call(callee, args) => self.call(*callee, args, tail),
                    ExprKind::CallValue(parts) => {
                        self.expr(&parts[0], Want::Own(Keep), false);
                        self.all(&parts[1..], Want::Own(Change));
                    }
                    _ => expr.parts(&mut |part| self.expr(part, Want::Own(Keep), false)),
                }
                // Nothing else keeps the result, unless there is none.
                let leaves = matches!(other, ExprKind::Op(Op::Fail(_), _));
                if let Want::Name(name) = want
                    && !leaves
                {
                    self.own(self.current, name, Keep);
                }
            }
        }
    }

    /// A local gets a value.
    fn named(&mut self, local: LocalId, value: &Expr) {
        self.expr(value, self.want(self.current, local), false);
    }

    fn argument(&mut self, arg: &Expr, want: Want) {
        let has_name = matches!(arg.kind, ExprKind::Local(..) | ExprKind::Project(_));
        let want = match want {
            // `own` gives other arguments a local that owns them.
            Want::Look | Want::Name(_) => {
                if has_name {
                    Want::Look
                } else {
                    Want::Own(Keep)
                }
            }
            own => own,
        };
        self.expr(arg, want, false);
    }

    fn call(&mut self, callee: Callee, args: &[Expr], tail: bool) {
        let function = match callee {
            Callee::Local(index) => (self.current.0, index),
            Callee::Def(id) => (Some(id), 0),
        };
        let params = self.params.get(&function).copied();
        let group = self.groups.get(&self.current);
        let is_loop = tail && group.is_some() && group == self.groups.get(&function);
        for (index, arg) in args.iter().enumerate() {
            let Some(params) = params else {
                self.expr(arg, Want::Own(Change), false);
                continue;
            };
            let param = params[index];
            if is_loop && !self.stays(arg) {
                self.own(function, param, Keep);
            }
            self.argument(arg, self.want(function, param));
        }
    }
}

fn is_array(ty: &Type) -> bool {
    matches!(ty, Type::Con(Con::Array | Con::String, _))
}

/// Finds the groups of functions that can go around in a circle of tail calls, and the
/// functions that are used as values.
fn tail_calls(all: &[(Owner, Arc<Code>)]) -> (HashMap<Function, usize>, HashSet<Function>) {
    let mut calls: Vec<(Function, Vec<Function>, Vec<Type>)> = Vec::new();
    let mut values: Vec<(Type, Function)> = Vec::new();
    for (owner, code) in all {
        for (index, function) in code.functions.iter().enumerate() {
            let (mut direct, mut through) = (Vec::new(), Vec::new());
            last(&function.body, *owner, true, &mut direct, &mut through, &mut values);
            calls.push(((*owner, index), direct, through));
        }
    }
    let numbers: HashMap<Function, usize> =
        calls.iter().enumerate().map(|(number, (function, ..))| (*function, number)).collect();
    let mut by_type: HashMap<&Type, Vec<usize>> = HashMap::new();
    for (ty, function) in &values {
        by_type.entry(ty).or_default().extend(numbers.get(function));
    }
    let next: Vec<Vec<usize>> = (calls.iter())
        .map(|(_, direct, through)| {
            let direct = direct.iter().filter_map(|function| numbers.get(function));
            let through = through.iter().filter_map(|ty| by_type.get(ty)).flatten();
            direct.chain(through).copied().collect()
        })
        .collect();
    let groups = circles(&next);
    let groups = calls.iter().zip(groups).filter_map(|((id, ..), group)| Some((*id, group?)));
    (groups.collect(), values.iter().map(|(_, function)| *function).collect())
}

/// Finds the functions that an expression calls as ones that may wait. Not all of them do: a
/// protocol's method can wait if any implementation does.
fn find_awaited(expr: &Expr, owner: Owner, all: &mut HashSet<Function>) {
    if let ExprKind::Await(wait) = &expr.kind
        && let ExprKind::Call(callee, _) = wait.call.kind
    {
        all.insert(match callee {
            Callee::Local(index) => (owner, index),
            Callee::Def(id) => (Some(id), 0),
        });
    }
    expr.parts(&mut |part| find_awaited(part, owner, all));
}

/// Finds what an expression calls last, and the function values that it makes.
fn last(
    expr: &Expr,
    owner: Owner,
    tail: bool,
    direct: &mut Vec<Function>,
    through: &mut Vec<Type>,
    values: &mut Vec<(Type, Function)>,
) {
    let function = |callee: Callee| match callee {
        Callee::Local(index) => (owner, index),
        Callee::Def(id) => (Some(id), 0),
    };
    let mut visit = |part: &Expr, tail: bool| last(part, owner, tail, direct, through, values);
    match &expr.kind {
        ExprKind::Let(_, value, body) => {
            visit(value, false);
            return visit(body, tail);
        }
        ExprKind::Do(first, body) => {
            first.iter().for_each(|part| visit(part, false));
            return visit(body, tail);
        }
        ExprKind::If(condition, then, other) => {
            visit(condition, false);
            visit(then, tail);
            return visit(other, tail);
        }
        ExprKind::Loop(l) => {
            l.values.iter().for_each(|part| visit(part, false));
            return visit(&l.body, tail);
        }
        ExprKind::Return(value) => return visit(value, true),
        ExprKind::Await(wait) => return visit(&wait.call, tail),
        _ => expr.parts(&mut |part| visit(part, false)),
    }
    match &expr.kind {
        ExprKind::Call(callee, _) if tail => direct.push(function(*callee)),
        ExprKind::CallValue(parts) if tail => through.push(parts[0].ty.clone()),
        ExprKind::Closure(callee, _) => values.push((expr.ty.clone(), function(*callee))),
        _ => {}
    }
}

/// Numbers the groups of nodes of a graph that lead to each other. A node that doesn't lead
/// to itself has none.
fn circles(next: &[Vec<usize>]) -> Vec<Option<usize>> {
    // Tarjan's algorithm, without recursion.
    const NEW: usize = usize::MAX;
    let mut groups = vec![None; next.len()];
    let (mut order, mut low) = (vec![NEW; next.len()], vec![NEW; next.len()]);
    let (mut count, mut stack, mut is_open) = (0, Vec::new(), vec![false; next.len()]);
    for start in 0..next.len() {
        if order[start] != NEW {
            continue;
        }
        let mut path = vec![(start, 0)];
        while let Some((node, position)) = path.pop() {
            if position == 0 {
                (order[node], low[node]) = (count, count);
                count += 1;
                stack.push(node);
                is_open[node] = true;
            } else {
                let child = next[node][position - 1];
                if is_open[child] {
                    low[node] = low[node].min(low[child]);
                }
            }
            if let Some(child) = next[node].get(position) {
                path.push((node, position + 1));
                if order[*child] == NEW {
                    path.push((*child, 0));
                }
                continue;
            }
            if low[node] == order[node] {
                let at = stack.iter().rposition(|n| *n == node).unwrap();
                let group = stack.split_off(at);
                group.iter().for_each(|n| is_open[*n] = false);
                if group.len() > 1 || next[node].contains(&node) {
                    group.iter().for_each(|n| groups[*n] = Some(node));
                }
            }
        }
    }
    groups
}

#[cfg(test)]
mod tests {
    use super::circles;

    #[test]
    fn groups_are_what_leads_back() {
        let next = [vec![1, 4], vec![2], vec![1, 3], vec![], vec![4], vec![0, 0]];
        let found = circles(&next);
        assert_eq!(found[1], found[2]);
        assert!(found[1].is_some() && found[4].is_some() && found[1] != found[4]);
        assert_eq!([found[0], found[3], found[5]], [None; 3]);
    }
}
