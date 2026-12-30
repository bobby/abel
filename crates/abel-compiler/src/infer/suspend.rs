//! Which functions may suspend.
//!
//! Whether a function may suspend is a part of its type, next to its result. A function
//! may suspend if anything that it calls may, so each call adds a lower bound. Bounds
//! don't affect other types, and are solved after those.
//!
//! Each mention of a function as a value has a part of its own, bounded by that of the
//! function. A function that can't suspend can therefore be used where one may.

use super::{Engine, Node, Reason, Shape, Ty};
use crate::DefId;
use crate::ir::{Await, Expr, ExprKind};
use crate::resolve::ATOMIC_IS_STEADY;
use crate::types::{Con, Generic, Type};
use abel_syntax::{Diagnostic, Span};

/// What is called or used as a value.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Target {
    /// A function of a definition that is being inferred.
    Function(usize, usize),
    Def(DefId),
    Value,
}

/// `user` may suspend if `used` may.
pub(super) struct Bound {
    user: Ty,
    used: Ty,
    /// The function that contains the call, if it is one.
    caller: Option<(usize, usize)>,
    target: Target,
    name: String,
    span: Span,
    is_atomic: bool,
}

/// Why something may suspend: a call, why its callee may, and so on.
pub(crate) type Chain = Vec<(Span, String)>;

/// The name of a function that is called without one.
pub(super) const THIS: &str = "this function";

/// More steps than this don't help to understand a message.
pub(super) const MAX_STEPS: usize = 8;

/// Marks a call if it may suspend.
pub(super) fn await_if(suspends: bool, call: ExprKind, ty: &Type, span: Span) -> ExprKind {
    if !suspends {
        return call;
    }
    let call = Expr::new(ty.clone(), span, call);
    ExprKind::Await(Box::new(Await { call, point: None, kept: Vec::new() }))
}

impl<'a> Engine<'a> {
    pub(super) fn unknown_suspension(&mut self) -> Ty {
        self.new_type(Shape::Suspension, None)
    }

    pub(super) fn known_suspension(&mut self, suspends: bool, span: Span, text: String) -> Ty {
        let shape = Shape::Con(Con::Suspension(suspends), Vec::new());
        self.new_type(shape, Some(Reason { span, text }))
    }

    fn suspends(&self, ty: Ty) -> Option<bool> {
        match self.shape(ty) {
            Shape::Con(Con::Suspension(suspends), _) => Some(*suspends),
            _ => None,
        }
    }

    /// Records a call in the current function.
    pub(super) fn called(&mut self, target: Target, name: &str, used: Ty, span: Span) {
        let caller = (self.current, self.function);
        let user = self.types[caller.0].suspensions[caller.1];
        let name = name.to_owned();
        if let Some((head, why)) = self.steady {
            let user = self.known_suspension(false, head, why.to_owned());
            let is_atomic = why == ATOMIC_IS_STEADY;
            self.bounds.push(Bound { user, used, caller: None, target, name, span, is_atomic });
            // The caller doesn't suspend because of this.
            return;
        }
        let caller = Some(caller);
        self.bounds.push(Bound { user, used, caller, target, name, span, is_atomic: false });
    }

    /// Returns the part for a mention of a function as a value.
    pub(super) fn mentioned(&mut self, target: Target, name: &str, used: Ty, span: Span) -> Ty {
        let user = self.unknown_suspension();
        let name = name.to_owned();
        self.bounds.push(Bound { user, used, caller: None, target, name, span, is_atomic: false });
        user
    }

    /// Adds the bounds between the variables of a generic function that is used.
    pub(super) fn bound_vars(&mut self, id: DefId, generic: &Generic, vars: &[Ty], span: Span) {
        for (user, limits) in vars.iter().zip(&generic.vars) {
            for used in limits.suspension.iter().flatten() {
                self.bounds.push(Bound {
                    user: *user,
                    used: vars[*used as usize],
                    caller: None,
                    target: Target::Value,
                    name: self.state.def(id).name.clone(),
                    span,
                    is_atomic: false,
                });
            }
        }
    }

    /// Finds out what follows from the bounds.
    pub(super) fn solve_suspension(&mut self) {
        while self.spread(true) || self.spread(false) {}
    }

    /// Spreads that something suspends to its users, or that something can't to what it
    /// uses. Returns whether that decided anything.
    fn spread(&mut self, suspends: bool) -> bool {
        let mut changed = false;
        loop {
            let mut again = false;
            let mut index = 0;
            while index < self.bounds.len() {
                let Bound { user, used, span, ref name, .. } = self.bounds[index];
                let (from, to) = if suspends { (used, user) } else { (user, used) };
                index += 1;
                if self.suspends(from) != Some(suspends) || self.suspends(to).is_some() {
                    continue;
                }
                let reason = match suspends {
                    true => Some(Reason { span, text: format!("`{name}` may suspend") }),
                    false => self.root(from).2.clone(),
                };
                let shape = Shape::Con(Con::Suspension(suspends), Vec::new());
                let root = self.root(to).0;
                self.nodes[root.0] = Node::Root(shape, reason);
                again = true;
            }
            if !again {
                return changed;
            }
            changed = true;
        }
    }

    /// Reports what suspends although it promises not to.
    pub(super) fn check_suspension(&mut self) {
        for index in 0..self.bounds.len() {
            let Bound { user, used, caller, ref name, is_atomic, .. } = self.bounds[index];
            if self.suspends(user) != Some(false) || self.suspends(used) != Some(true) {
                continue;
            }
            let message = match caller {
                Some((def, function)) => {
                    let caller = &self.inputs[def].body.functions[function].name;
                    match &name[..] {
                        THIS => {
                            format!("`{caller}` can't suspend, but it calls a function that may")
                        }
                        _ => format!("`{caller}` can't suspend, but it calls `{name}`, which may"),
                    }
                }
                None if is_atomic && name == THIS => {
                    "`atomic` can't suspend, but it calls a function that may".to_owned()
                }
                None if is_atomic => {
                    format!("`atomic` can't suspend, but it calls `{name}`, which may")
                }
                None => format!("expected a function that can't suspend, but `{name}` may"),
            };
            let mut chain = self.chain(index, &mut Vec::new()).into_iter();
            let (span, text) = chain.next().unwrap();
            let mut diagnostic = Diagnostic::at(span, message, text);
            let reason = self.root(user).2.clone().map(|reason| (reason.span, reason.text));
            for (span, text) in reason.into_iter().chain(chain) {
                if diagnostic.labels.iter().all(|label| label.span != span) {
                    diagnostic = diagnostic.label(span, text);
                }
            }
            if let Some((def, function)) = caller
                && let Some(ret) = &self.inputs[def].body.functions[function].ret
            {
                diagnostic = diagnostic
                    .note(format!("write the result as `^(~> {})` if it may suspend", ret.ty));
            }
            self.diagnostics.push(diagnostic);
        }
    }

    /// Why the user in a bound may suspend, given that what it uses may.
    fn chain(&self, index: usize, seen: &mut Vec<usize>) -> Chain {
        let Bound { used, target, ref name, span, .. } = self.bounds[index];
        let mut chain = vec![(
            span,
            match &name[..] {
                THIS => format!("{name} may suspend"),
                _ => format!("`{name}` may suspend"),
            },
        )];
        if seen.contains(&index) || seen.len() == MAX_STEPS {
            return chain;
        }
        seen.push(index);
        match target {
            Target::Function(def, function) => {
                chain.extend(self.why(def, function, seen));
                return chain;
            }
            Target::Def(id) if self.state.import(id).is_some() => {
                chain[0].1 = format!("`{name}` is an async import");
                return chain;
            }
            // How the library waits says nothing about the program.
            Target::Def(id) if self.state.is_library(self.state.origin(id)) => return chain,
            Target::Def(id) if !self.state.def(id).suspension.is_empty() => {
                chain.extend(self.state.def(id).suspension.iter().cloned());
                chain.truncate(MAX_STEPS);
                return chain;
            }
            _ => {}
        }
        // It depends on another function that it was given.
        let root = self.root(used).0;
        let source = self.bounds.iter().position(|bound| {
            bound.caller.is_none()
                && self.root(bound.user).0 == root
                && self.suspends(bound.used) == Some(true)
        });
        match (source, self.root(used).2) {
            (Some(source), _) => chain.extend(self.chain(source, seen)),
            (None, Some(reason)) => chain.push((reason.span, reason.text.clone())),
            _ => {}
        }
        chain
    }

    /// Why a function may suspend.
    pub(super) fn why(&self, def: usize, function: usize, seen: &mut Vec<usize>) -> Chain {
        if self.suspends(self.types[def].suspensions[function]) != Some(true) {
            return Vec::new();
        }
        let call = self.bounds.iter().position(|bound| {
            bound.caller == Some((def, function)) && self.suspends(bound.used) == Some(true)
        });
        match (call, &self.inputs[def].body.functions[function].ret) {
            (Some(call), _) => self.chain(call, seen),
            (None, Some(ret)) => vec![(ret.span, "declared to suspend here".into())],
            _ => Vec::new(),
        }
    }

    /// Makes parts equal that needn't differ, so that fewer functions are generic. What a
    /// function only returns gets the least that its bounds allow.
    pub(super) fn simplify_suspension(&mut self) {
        let (mut given, mut returned) = (Vec::new(), Vec::new());
        for (index, input) in self.inputs.iter().enumerate().filter(|(_, input)| !input.concrete) {
            let types = &self.types[index];
            for param in &input.body.functions[0].params {
                self.sides(types.locals[param.0 as usize], &mut returned, &mut given);
            }
            self.sides(types.returns[0], &mut given, &mut returned);
            self.sides(types.suspensions[0], &mut given, &mut returned);
        }
        for ty in returned {
            if given.contains(&ty) || self.root(ty).0 != ty {
                continue;
            }
            match self.lower_bounds(ty, &given)[..] {
                [] => {
                    let shape = Shape::Con(Con::Suspension(false), Vec::new());
                    self.nodes[ty.0] = Node::Root(shape, None);
                }
                [only] => self.nodes[ty.0] = Node::Same(only),
                _ => {}
            }
        }
    }

    /// Collects the undecided parts of what a function is given and of what it returns.
    fn sides(&self, ty: Ty, given: &mut Vec<Ty>, returned: &mut Vec<Ty>) {
        match self.root(ty) {
            (root, Shape::Suspension, _) if !returned.contains(&root) => returned.push(root),
            (_, Shape::Con(Con::Fn, parts), _) => {
                let (params, rest) = parts.split_at(parts.len() - 2);
                params.iter().for_each(|part| self.sides(*part, returned, given));
                rest.iter().for_each(|part| self.sides(*part, given, returned));
            }
            (_, Shape::Con(_, parts), _) => {
                parts.iter().for_each(|part| self.sides(*part, given, returned));
            }
            _ => {}
        }
    }

    /// The parts among `among` that make another suspend, directly or through others.
    pub(super) fn lower_bounds(&self, ty: Ty, among: &[Ty]) -> Vec<Ty> {
        let (mut seen, mut next) = (vec![ty], 0);
        while next < seen.len() {
            let user = seen[next];
            for bound in self.bounds.iter().filter(|b| self.root(b.user).0 == user) {
                let used = self.root(bound.used).0;
                if self.suspends(used).is_none() && !seen.contains(&used) {
                    seen.push(used);
                }
            }
            next += 1;
        }
        seen.into_iter().skip(1).filter(|ty| among.contains(ty)).collect()
    }
}
