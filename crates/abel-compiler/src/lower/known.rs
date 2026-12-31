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
//! What is copied becomes a local function of the definition that needs it, and `emit` leaves
//! only one of those that are the same. Limits keep the code small: for what takes the place of one
//! call, for all that does in one function, for all copies in a definition, and for all copies in a
//! program.
//!
//! Functions that wait are called as before, and in sessions, where any function can be replaced
//! and compiling must be quick, nothing is copied.

use super::Owner;
use super::own::bind_all;
use crate::LocalId;
use crate::ir::{Callee, Code, Expr, ExprKind, Function, Place, Use};
use crate::state::State;
use crate::types::{Con, Type};
use abel_syntax::Span;
use std::collections::{HashMap, HashSet};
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
type Origin = (Owner, usize);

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
    /// What to blame for failures, instead of the code itself.
    span: Option<Span>,
}

type Bindings = Vec<(LocalId, Expr)>;

struct Pass<'a> {
    state: &'a State,
    typed: &'a dyn Fn(Owner) -> &'a Arc<Code>,
    functions: Vec<Option<Function>>,
    locals: Vec<Type>,
    copies: HashMap<(Origin, Vec<Option<Shape>>), usize>,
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
    budget: &mut usize,
) -> Arc<Code> {
    let code = typed(owner);
    if let ExprKind::Import(..) = code.functions[0].body.kind {
        return code.clone();
    }
    let mut pass = Pass {
        state,
        typed,
        functions: Vec::new(),
        locals: Vec::new(),
        copies: HashMap::new(),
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
        let mut frame = Frame { owner: origin.0, locals: HashMap::new(), span: None };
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
        match callee {
            Callee::Local(index) => (frame.owner, index),
            Callee::Def(id) => (Some(id), 0),
        }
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
                ExprKind::Recur(*id, params.iter().map(|p| frame.locals[p]).collect(), args)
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
                if !is_special || self.copied > self.most_copied {
                    let args = self.all(args, frame);
                    let kind = ExprKind::Call(self.callee(origin), args);
                    return Expr::new(expr.ty.clone(), span, kind);
                }
                let args = self.names(args, frame, bindings);
                self.call(origin, args, (&expr.ty, span), is_function(&expr.ty), bindings)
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
                self.call(origin, args, (&expr.ty, span), true, bindings)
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

    /// Calls a function with arguments that only name something. `replace` says whether its
    /// code should take the place of the call, if it can.
    fn call(
        &mut self,
        origin: Origin,
        args: Vec<Expr>,
        (ty, span): (&Type, Span),
        replace: bool,
        bindings: &mut Bindings,
    ) -> Expr {
        let function = self.function(origin);
        let is_known = args.iter().any(|arg| self.known(arg).is_some());
        let can_copy = !function.suspends
            && !matches!(function.body.kind, ExprKind::Import(..))
            && self.copied <= self.most_copied;
        if can_copy
            && (replace || is_known)
            && self.replaced <= MOST_REPLACED
            && self.inside.len() < MOST_NESTED
            && !self.inside.contains(&origin)
            && fits(&function.body)
        {
            let size = size(&function.body, SMALL);
            self.replaced += size;
            self.copied += size;
            let is_blamed = self.is_library(origin.0) && !self.is_library;
            let mut frame =
                Frame { owner: origin.0, locals: HashMap::new(), span: is_blamed.then_some(span) };
            for (param, arg) in function.params.iter().zip(args) {
                let local = match arg.kind {
                    ExprKind::Local(local, _) => local,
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

/// Leaves out values that nothing uses. Takes the locals that are used after the expression.
fn prune(expr: &mut Expr, used: &mut HashSet<LocalId>) {
    if let ExprKind::Let(local, value, body) = &mut expr.kind {
        prune(body, used);
        let has_no_effect = matches!(value.kind, ExprKind::Closure(..) | ExprKind::Project(_));
        if used.contains(local) || !(has_no_effect || value.is_settled()) {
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
