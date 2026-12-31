//! Compiles functions for the functions that they are given.
//!
//! A pipeline such as `(transduce (comp (map inc) (filter even?)) + 0 items)` consists of small
//! functions that call each other through values. This pass follows function values from where
//! they are made to where they are called:
//!
//! - A call of a known function is direct. If it is small, its code takes the place of the call.
//! - A function that is given known functions is copied for them. The copy gets what those
//!   captured instead of the values, so nothing is allocated for them.
//! - A small function that returns a function takes the place of its call, so that the result
//!   is known as well.
//!
//! A function that is only called in one place also takes the place of that call, whatever it is
//! given, unless it leaves early. That saves passing its arguments, and a frame if it waits.
//!
//! What is copied becomes a local function of the definition that needs it, and `emit` leaves
//! only one of those that are the same. Limits keep the code small: for what takes the place of one
//! call, for all that does in one function, for all copies in a definition, and for all copies in a
//! program.
//!
//! Functions that wait aren't copied for others, and in sessions, where any function can be replaced
//! and compiling must be quick, nothing is copied.

use super::Owner;
use super::own::bind_all;
use crate::ir::{Callee, Code, Expr, ExprKind, Function, Loop, LoopId, Place, Use, locals_in};
use crate::layout::Layouts;
use crate::state::State;
use crate::types::{Con, Type};
use crate::{DefId, LocalId};
use abel_syntax::Span;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::Arc;

/// The most parts that code can have to take the place of a call.
const SMALL: usize = 40;
/// How many parts can take the place of calls in one function.
const MOST_REPLACED: usize = 500;
/// How many parts the copies for known functions can have, for each definition.
const MOST_COPIED: usize = 1000;
/// How many functions a known function can consist of, for a copy.
const MOST_NESTED: usize = 24;
/// Function values refer to a list of functions while their code isn't copied yet.
const LATER: usize = 1 << 30;

/// Where a function comes from: a definition or the entry, and an index into its functions.
pub(super) type Origin = (Owner, usize);

/// A function value that is known: where its function comes from and what it captured.
struct Known {
    origin: Origin,
    captures: Vec<Expr>,
}

/// What a copy knows about an argument.
#[derive(Clone, PartialEq, Eq, Hash)]
struct Shape {
    origin: Origin,
    captures: Vec<(Type, Option<Shape>)>,
}

/// Code that is being copied.
struct Frame {
    owner: Owner,
    /// The new locals.
    locals: HashMap<LocalId, LocalId>,
    /// The new names of loops.
    loops: HashMap<LoopId, LoopId>,
    /// What to blame for failures, instead of the code itself.
    span: Option<Span>,
}

/// When a function's code takes the place of a call.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Replace {
    /// If it is small and is given known functions.
    Known,
    /// If it is small.
    Small,
    /// This is its only call.
    Always,
}

impl Frame {
    fn new(owner: Owner, span: Option<Span>) -> Self {
        Self { owner, locals: HashMap::new(), loops: HashMap::new(), span }
    }
}

type Bindings = Vec<(LocalId, Expr)>;

struct Pass<'a> {
    state: &'a State,
    /// The functions that are called in one place.
    once: &'a HashSet<Origin>,
    loops: LoopId,
    typed: &'a dyn Fn(Owner) -> &'a Arc<Code>,
    functions: Vec<Option<Function>>,
    locals: Vec<Type>,
    copies: HashMap<(Origin, Vec<Option<Shape>>), usize>,
    /// How many copies each function has.
    counts: HashMap<Origin, usize>,
    /// Copies whose code is still to be made.
    open: Vec<(usize, Origin, Vec<Option<Shape>>)>,
    known: HashMap<LocalId, Known>,
    /// The functions of function values.
    values: Vec<Origin>,
    /// The function that is being copied, and those that take the place of calls in it.
    inside: Vec<Origin>,
    is_library: bool,
    span: Span,
    /// How many parts took the place of calls in the current function.
    replaced: usize,
    copied: usize,
    most_copied: usize,
}

/// How many parts all copies in a program can have. Most of them take the place of the function
/// that they are a copy of.
pub(super) fn budget<'a>(all: impl Iterator<Item = &'a Arc<Code>>) -> usize {
    let parts = |code: &Arc<Code>| -> usize {
        code.functions.iter().map(|function| size(&function.body, usize::MAX)).sum()
    };
    1000 + all.map(parts).sum::<usize>()
}

/// Rewrites the code of a definition. `budget` is what is left for the program.
pub(super) fn specialize<'a>(
    state: &'a State,
    typed: &'a dyn Fn(Owner) -> &'a Arc<Code>,
    owner: Owner,
    once: &'a HashSet<Origin>,
    budget: &mut usize,
) -> Arc<Code> {
    let code = typed(owner);
    if let ExprKind::Import(..) = code.functions[0].body.kind {
        return code.clone();
    }
    let mut pass = Pass {
        state,
        once,
        loops: 0,
        typed,
        functions: Vec::new(),
        locals: Vec::new(),
        copies: HashMap::new(),
        counts: HashMap::new(),
        open: Vec::new(),
        known: HashMap::new(),
        values: Vec::new(),
        inside: Vec::new(),
        is_library: false,
        span: code.functions[0].body.span,
        replaced: 0,
        copied: 0,
        most_copied: MOST_COPIED.min(*budget),
    };
    pass.plain((owner, 0));
    while let Some((index, origin, shapes)) = pass.open.pop() {
        let function = pass.copy(origin, &shapes);
        pass.functions[index] = Some(function);
    }
    *budget = budget.saturating_sub(pass.copied);
    Arc::new(Code {
        functions: pass.functions.into_iter().map(Option::unwrap).collect(),
        locals: pass.locals,
        names: Vec::new(),
        declared: Default::default(),
    })
}

/// Finds the functions that only one place in some code calls, and that aren't values.
pub(super) fn called_once<'a>(
    all: impl Iterator<Item = (Owner, &'a Arc<Code>)>,
) -> HashSet<Origin> {
    fn count(expr: &Expr, owner: Owner, all: &mut HashMap<Origin, usize>) {
        let found = match &expr.kind {
            ExprKind::Call(callee, _) => Some((callee, 1)),
            ExprKind::Closure(callee, _) => Some((callee, 2)),
            _ => None,
        };
        if let Some((callee, times)) = found {
            *all.entry(origin(*callee, owner)).or_default() += times;
        }
        expr.parts(&mut |part| count(part, owner, all));
    }
    let mut counts = HashMap::new();
    for (owner, code) in all {
        code.functions.iter().for_each(|function| count(&function.body, owner, &mut counts));
    }
    counts.into_iter().filter(|(_, count)| *count == 1).map(|(origin, _)| origin).collect()
}

/// Leaves out versions of a generic function for types that look the same to it. `emit` makes one
/// function of those, which it can't if each takes the place of a call. Small ones may do so: a few
/// of them are no longer than the calls and one function.
pub(super) fn leave_shared<'a>(
    state: &State,
    all: impl Iterator<Item = (Owner, &'a Arc<Code>)>,
    once: &mut HashSet<Origin>,
) {
    let mut versions = HashMap::<_, Vec<DefId>>::new();
    for (owner, code) in all {
        if let Some(id) = owner
            && let Some(instance) = &state.def(id).instance
            && !fits(&code.functions[0].body)
        {
            let args: Vec<_> =
                instance.args.iter().map(|ty| Layouts::new(state).flat(ty)).collect();
            versions.entry((instance.generic, args)).or_default().push(id);
        }
    }
    for id in versions.into_values().filter(|ids| ids.len() > 1).flatten() {
        once.remove(&(Some(id), 0));
    }
}

fn origin(callee: Callee, owner: Owner) -> Origin {
    match callee {
        Callee::Local(index) => (owner, index),
        Callee::Def(id) => (Some(id), 0),
    }
}

fn is_function(ty: &Type) -> bool {
    matches!(ty, Type::Con(Con::Fn, _))
}

/// The number of parts of an expression, up to a limit.
fn size(expr: &Expr, limit: usize) -> usize {
    let mut all = 1;
    expr.parts(&mut |part| {
        if all <= limit {
            all += size(part, limit - all.min(limit));
        }
    });
    all
}

/// Whether code can take the place of a call: it is small, doesn't leave its function and does
/// not repeat.
fn fits(expr: &Expr) -> bool {
    fn is_plain(expr: &Expr) -> bool {
        let mut all = !matches!(
            expr.kind,
            ExprKind::Loop(_)
                | ExprKind::Recur(..)
                | ExprKind::Return(_)
                | ExprKind::Await(_)
                | ExprKind::Import(..)
        );
        expr.parts(&mut |part| all = all && is_plain(part));
        all
    }
    size(expr, SMALL) <= SMALL && is_plain(expr)
}

/// Whether code stays in its function, so that it can be a part of another.
fn stays(expr: &Expr) -> bool {
    let mut all = !matches!(expr.kind, ExprKind::Return(_) | ExprKind::Import(..));
    expr.parts(&mut |part| all = all && stays(part));
    all
}

impl<'a> Pass<'a> {
    fn new_local(&mut self, ty: &Type) -> LocalId {
        self.locals.push(ty.clone());
        LocalId(self.locals.len() as u32 - 1)
    }

    fn function(&self, origin: Origin) -> &'a Function {
        &(self.typed)(origin.0).functions[origin.1]
    }

    fn is_library(&self, owner: Owner) -> bool {
        owner.is_some_and(|id| self.state.is_library(self.state.origin(id)))
    }

    /// The index of a copy that knows nothing about its arguments.
    fn plain(&mut self, origin: Origin) -> usize {
        let shapes = vec![None; self.function(origin).params.len()];
        self.copy_for(origin, shapes)
    }

    fn copy_for(&mut self, origin: Origin, shapes: Vec<Option<Shape>>) -> usize {
        if let Some(index) = self.copies.get(&(origin, shapes.clone())) {
            return *index;
        }
        *self.counts.entry(origin).or_default() += 1;
        let index = self.functions.len();
        self.functions.push(None);
        self.copies.insert((origin, shapes.clone()), index);
        self.open.push((index, origin, shapes));
        index
    }

    fn copy(&mut self, origin: Origin, shapes: &[Option<Shape>]) -> Function {
        let code: &'a Code = (self.typed)(origin.0);
        let function = &code.functions[origin.1];
        self.inside = vec![origin];
        self.replaced = 0;
        self.is_library = self.is_library(origin.0);
        self.span = function.body.span;
        let mut frame = Frame::new(origin.0, None);
        let (mut params, mut bindings) = (Vec::new(), Vec::new());
        for (param, shape) in function.params.iter().zip(shapes) {
            let ty = &code.locals[param.0 as usize];
            let new = self.receive(ty, shape.as_ref(), &mut params, &mut bindings);
            frame.locals.insert(*param, new);
        }
        let mut body = self.expr(&function.body, &mut frame);
        bind_all(bindings, &mut body);
        prune(&mut body, &mut HashSet::new());
        self.finish(&mut body);
        let is_plain = shapes.iter().all(Option::is_none);
        Function {
            name: function.name.clone(),
            captures: if is_plain { function.captures } else { 0 },
            params,
            ret: function.ret.clone(),
            ret_modes: None,
            suspends: function.suspends,
            is_library: self.is_library,
            body,
        }
    }

    /// Makes the parameters for an argument, and returns the local that has its value.
    fn receive(
        &mut self,
        ty: &Type,
        shape: Option<&Shape>,
        params: &mut Vec<LocalId>,
        bindings: &mut Bindings,
    ) -> LocalId {
        let Some(shape) = shape else {
            let param = self.new_local(ty);
            params.push(param);
            return param;
        };
        let mut captures = Vec::new();
        for (ty, shape) in &shape.captures {
            let local = self.receive(ty, shape.as_ref(), params, bindings);
            captures.push(Expr::new(ty.clone(), self.span, ExprKind::Local(local, Use::Copy)));
        }
        let value = self.closure(ty, self.span, shape.origin, captures);
        self.bind_known(value, shape.origin, bindings)
    }

    fn closure(&mut self, ty: &Type, span: Span, origin: Origin, captures: Vec<Expr>) -> Expr {
        let callee = match origin {
            (Some(id), 0) => Callee::Def(id),
            _ => {
                self.values.push(origin);
                Callee::Local(LATER + self.values.len() - 1)
            }
        };
        Expr::new(ty.clone(), span, ExprKind::Closure(callee, captures))
    }

    /// Gives a function value whose captures only name something a local.
    fn bind_known(&mut self, value: Expr, origin: Origin, bindings: &mut Bindings) -> LocalId {
        let ExprKind::Closure(_, captures) = &value.kind else { unreachable!() };
        let known = Known { origin, captures: captures.clone() };
        let local = self.new_local(&value.ty);
        self.known.insert(local, known);
        bindings.push((local, value));
        local
    }

    /// Copies the functions of the values that are left.
    fn finish(&mut self, expr: &mut Expr) {
        if let ExprKind::Closure(Callee::Local(index), _) = &mut expr.kind {
            *index = self.plain(self.values[*index - LATER]);
        }
        expr.parts_mut(&mut |part| self.finish(part));
    }

    fn known(&self, expr: &Expr) -> Option<&Known> {
        match &expr.kind {
            ExprKind::Local(local, _) => self.known.get(local),
            _ => None,
        }
    }

    fn shape(&self, expr: &Expr, left: &mut usize) -> Option<Shape> {
        let known = self.known(expr)?;
        *left = left.checked_sub(1)?;
        let captures = known.captures.iter();
        let captures = captures.map(|capture| (capture.ty.clone(), self.shape(capture, left)));
        Some(Shape { origin: known.origin, captures: captures.collect() })
    }

    /// The arguments of a copy for one argument of the function.
    fn leaves(&self, arg: &Expr, shape: Option<&Shape>, all: &mut Vec<Expr>) {
        let Some(shape) = shape else { return all.push(arg.clone()) };
        let known = self.known(arg).unwrap();
        for (capture, (_, shape)) in known.captures.iter().zip(&shape.captures) {
            self.leaves(capture, shape.as_ref(), all);
        }
    }

    fn origin(&self, callee: Callee, frame: &Frame) -> Origin {
        origin(callee, frame.owner)
    }

    /// How to call a function without knowing anything about its arguments.
    fn callee(&mut self, origin: Origin) -> Callee {
        match origin {
            (Some(id), 0) => Callee::Def(id),
            _ => Callee::Local(self.plain(origin)),
        }
    }

    /// Copies an expression.
    fn expr(&mut self, expr: &Expr, frame: &mut Frame) -> Expr {
        let span = frame.span.unwrap_or(expr.span);
        let place = |place: &Place, frame: &Frame| Place {
            local: frame.locals[&place.local],
            ..place.clone()
        };
        let kind = match &expr.kind {
            ExprKind::Let(..) | ExprKind::Call(..) | ExprKind::CallValue(_) => {
                let mut bindings = Vec::new();
                let mut value = self.value(expr, frame, &mut bindings);
                bind_all(bindings, &mut value);
                return value;
            }
            ExprKind::Closure(callee, captures) => {
                let captures = self.all(captures, frame);
                return self.closure(&expr.ty, span, self.origin(*callee, frame), captures);
            }
            ExprKind::Await(wait) if self.replaces(&wait.call, frame) => {
                return self.expr(&wait.call, frame);
            }
            ExprKind::Await(wait) => {
                // The call stays as it is.
                let mut wait = wait.clone();
                match &mut wait.call.kind {
                    ExprKind::Call(callee, args) => {
                        *callee = self.callee(self.origin(*callee, frame));
                        *args = self.all(args, frame);
                    }
                    kind => {
                        let kind_ = std::mem::replace(kind, ExprKind::Unit);
                        let mut call = Expr::new(Type::UNIT, span, kind_);
                        call.parts_mut(&mut |part| *part = self.expr(part, frame));
                        *kind = call.kind;
                    }
                }
                wait.call.span = frame.span.unwrap_or(wait.call.span);
                ExprKind::Await(wait)
            }
            ExprKind::Local(local, usage) => ExprKind::Local(frame.locals[local], *usage),
            ExprKind::Project(part) => ExprKind::Project(place(part, frame)),
            ExprKind::Matches(part, pattern) => {
                ExprKind::Matches(place(part, frame), pattern.clone())
            }
            ExprKind::Loop(l) => {
                let mut l = l.clone();
                self.loops += 1;
                frame.loops.insert(l.id, self.loops);
                l.id = self.loops;
                // Without values, these are the function's parameters. Values can refer to the
                // locals before them.
                let mut values = l.values.iter_mut();
                for param in &mut l.params {
                    if let Some(value) = values.next() {
                        *value = self.expr(value, frame);
                        let new = self.new_local(&value.ty);
                        frame.locals.insert(*param, new);
                    }
                    *param = frame.locals[param];
                }
                *l.body = self.expr(&l.body, frame);
                ExprKind::Loop(l)
            }
            ExprKind::Recur(id, params, args) => {
                let args = self.all(args, frame);
                ExprKind::Recur(
                    frame.loops[id],
                    params.iter().map(|p| frame.locals[p]).collect(),
                    args,
                )
            }
            _ => {
                let mut new = expr.clone();
                new.span = span;
                new.parts_mut(&mut |part| *part = self.expr(part, frame));
                return new;
            }
        };
        Expr::new(expr.ty.clone(), span, kind)
    }

    fn all(&mut self, exprs: &[Expr], frame: &mut Frame) -> Vec<Expr> {
        exprs.iter().map(|expr| self.expr(expr, frame)).collect()
    }

    /// Copies an expression whose value gets a name. What must be evaluated before it is added
    /// to `bindings`. If it is a known function, the result is a local.
    fn value(&mut self, expr: &Expr, frame: &mut Frame, bindings: &mut Bindings) -> Expr {
        let span = frame.span.unwrap_or(expr.span);
        match &expr.kind {
            ExprKind::Let(local, value, body) => {
                let value = self.value(value, frame, bindings);
                let new = match (self.known(&value), &value.kind) {
                    (Some(_), ExprKind::Local(known, _)) => *known,
                    _ => {
                        let new = self.new_local(&value.ty);
                        bindings.push((new, value));
                        new
                    }
                };
                frame.locals.insert(*local, new);
                self.value(body, frame, bindings)
            }
            ExprKind::Closure(callee, captures) => {
                let origin = self.origin(*callee, frame);
                let captures = self.names(captures, frame, bindings);
                let value = self.closure(&expr.ty, span, origin, captures);
                let local = self.bind_known(value, origin, bindings);
                Expr::new(expr.ty.clone(), span, ExprKind::Local(local, Use::Copy))
            }
            ExprKind::Call(callee, args) => {
                let origin = self.origin(*callee, frame);
                let is_special = is_function(&expr.ty) || args.iter().any(|a| is_function(&a.ty));
                let is_only_call = self.is_only_call(origin);
                if !(is_special || is_only_call) {
                    let args = self.all(args, frame);
                    let kind = ExprKind::Call(self.callee(origin), args);
                    return Expr::new(expr.ty.clone(), span, kind);
                }
                let args = self.names(args, frame, bindings);
                let replace = match is_only_call {
                    true => Replace::Always,
                    false if is_function(&expr.ty) => Replace::Small,
                    false => Replace::Known,
                };
                self.call(origin, args, (&expr.ty, span), replace, bindings)
            }
            ExprKind::CallValue(parts) => {
                let function = self.value(&parts[0], frame, bindings);
                let Some(known) = self.known(&function) else {
                    let mut all = vec![function];
                    all.extend(self.all(&parts[1..], frame));
                    return Expr::new(expr.ty.clone(), span, ExprKind::CallValue(all));
                };
                let (origin, mut args) = (known.origin, known.captures.clone());
                args.extend(self.names(&parts[1..], frame, bindings));
                self.call(origin, args, (&expr.ty, span), Replace::Small, bindings)
            }
            _ => self.expr(expr, frame),
        }
    }

    /// Evaluates expressions in order, so that what is left only names their values.
    fn names(&mut self, exprs: &[Expr], frame: &mut Frame, bindings: &mut Bindings) -> Vec<Expr> {
        let mut all = Vec::new();
        for expr in exprs {
            let value = self.value(expr, frame, bindings);
            all.push(match value.is_settled() {
                true => value,
                false => {
                    let local = self.new_local(&value.ty);
                    let kind = ExprKind::Local(local, Use::Copy);
                    let name = Expr::new(value.ty.clone(), value.span, kind);
                    bindings.push((local, value));
                    name
                }
            });
        }
        all
    }

    /// Whether a call is the only one of a function whose code can take its place.
    fn replaces(&self, call: &Expr, frame: &Frame) -> bool {
        match call.kind {
            ExprKind::Call(callee, _) => self.is_only_call(self.origin(callee, frame)),
            _ => false,
        }
    }

    fn is_only_call(&self, origin: Origin) -> bool {
        self.once.contains(&origin)
            // If the calling function has several copies, it isn't.
            && self.inside.iter().all(|inside| self.counts.get(inside).is_none_or(|n| *n == 1))
            && self.has_room(origin)
            && stays(&self.function(origin).body)
    }

    /// Whether the code of a function could take the place of a call here.
    fn has_room(&self, origin: Origin) -> bool {
        self.replaced <= MOST_REPLACED
            && self.inside.len() < MOST_NESTED
            && !self.inside.contains(&origin)
    }

    /// Calls a function with arguments that only name something.
    fn call(
        &mut self,
        origin: Origin,
        args: Vec<Expr>,
        (ty, span): (&Type, Span),
        replace: Replace,
        bindings: &mut Bindings,
    ) -> Expr {
        let function = self.function(origin);
        let is_known = args.iter().any(|arg| self.known(arg).is_some());
        let can_copy = !function.suspends
            && !matches!(function.body.kind, ExprKind::Import(..))
            && self.copied <= self.most_copied;
        let is_small = can_copy
            && (replace == Replace::Small || is_known)
            && self.has_room(origin)
            && fits(&function.body);
        if replace == Replace::Always || is_small {
            let size = size(&function.body, MOST_REPLACED);
            self.replaced += size;
            if replace != Replace::Always {
                self.copied += size;
            }
            let is_blamed = self.is_library(origin.0) && !self.is_library;
            let mut frame = Frame::new(origin.0, is_blamed.then_some(span));
            if let ExprKind::Loop(l) = &function.body.kind
                && l.values.is_empty()
            {
                // Its parameters become those of an ordinary loop.
                for (param, arg) in function.params.iter().zip(&args) {
                    let new = self.new_local(&arg.ty);
                    frame.locals.insert(*param, new);
                }
                self.loops += 1;
                let id = self.loops;
                frame.loops.insert(l.id, id);
                let params = l.params.iter().map(|param| frame.locals[param]).collect();
                self.inside.push(origin);
                let body = Box::new(self.expr(&l.body, &mut frame));
                self.inside.pop();
                let l = Loop { id, params, values: args, body };
                return Expr::new(ty.clone(), span, ExprKind::Loop(l));
            }
            let mut used = BTreeSet::new();
            locals_in(&function.body, &mut used, &mut BTreeSet::new());
            for (param, arg) in function.params.iter().zip(args) {
                let local = match arg.kind {
                    // One that isn't used must be dropped here. Until then, it can keep something
                    // open.
                    ExprKind::Local(local, _) if used.contains(param) => local,
                    _ => {
                        let local = self.new_local(&arg.ty);
                        bindings.push((local, arg));
                        local
                    }
                };
                frame.locals.insert(*param, local);
            }
            self.inside.push(origin);
            let result = self.value(&function.body, &mut frame, bindings);
            self.inside.pop();
            return result;
        }
        // A function that repeats itself with other arguments can get other functions, too.
        let repeats = match &function.body.kind {
            ExprKind::Loop(l) if l.values.is_empty() => &l.params[..],
            _ => &[],
        };
        let shapes: Vec<_> = (args.iter().zip(&function.params))
            .map(|(arg, param)| match can_copy && !repeats.contains(param) {
                true => self.shape(arg, &mut MOST_NESTED.clone()),
                false => None,
            })
            .collect();
        if shapes.iter().all(Option::is_none) {
            let kind = ExprKind::Call(self.callee(origin), args);
            return Expr::new(ty.clone(), span, kind);
        }
        let mut leaves = Vec::new();
        args.iter().zip(&shapes).for_each(|(a, shape)| self.leaves(a, shape.as_ref(), &mut leaves));
        if !self.copies.contains_key(&(origin, shapes.clone())) {
            self.copied += size(&function.body, MOST_COPIED);
        }
        let index = self.copy_for(origin, shapes);
        Expr::new(ty.clone(), span, ExprKind::Call(Callee::Local(index), leaves))
    }
}

/// Leaves out constants and function values that nothing uses. Others can be the last use of a
/// local, which decides when that is dropped. Takes the locals that are used after the expression.
fn prune(expr: &mut Expr, used: &mut HashSet<LocalId>) {
    if let ExprKind::Let(local, value, body) = &mut expr.kind {
        prune(body, used);
        let is_constant = value.is_settled() && !matches!(value.kind, ExprKind::Local(..));
        let is_closure = matches!(value.kind, ExprKind::Closure(..));
        if used.contains(local) || !(is_constant || is_closure) {
            return prune(value, used);
        }
        *expr = std::mem::replace(body, Expr::new(Type::UNIT, value.span, ExprKind::Unit));
        return;
    }
    if let ExprKind::Local(local, _)
    | ExprKind::Project(Place { local, .. })
    | ExprKind::Matches(Place { local, .. }, _) = &expr.kind
    {
        used.insert(*local);
    }
    expr.parts_mut(&mut |part| prune(part, used));
}
