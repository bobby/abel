//! What code uses, and the order in which that lets values be initialized.
//!
//! Names alone don't decide this, because a call of a protocol's method uses whichever
//! implementation the types ask for.

use crate::DefId;
use crate::compiler::Compiler;
use crate::ir::{Callee, Code, Expr, ExprKind, Function};
use crate::op::Op;
use crate::state::{Class, DefKind, State};
use abel_syntax::Diagnostic;
use std::collections::{HashMap, HashSet};

impl Code {
    /// Adds the definitions that the code uses, in order.
    pub(crate) fn uses(&self, all: &mut Vec<DefId>) {
        self.functions.iter().for_each(|function| function.uses(all));
    }
}

impl Function {
    pub(crate) fn uses(&self, all: &mut Vec<DefId>) {
        fn visit(expr: &Expr, all: &mut Vec<DefId>) {
            match expr.kind {
                ExprKind::Value(id, _)
                | ExprKind::Call(Callee::Def(id), _)
                | ExprKind::Closure(Callee::Def(id), _)
                    if !all.contains(&id) =>
                {
                    all.push(id)
                }
                ExprKind::Op(Op::Replace(id), _) if !all.contains(&id) => all.push(id),
                _ => {}
            }
            expr.parts(&mut |part| visit(part, all));
        }
        visit(&self.body, all);
    }
}

impl State {
    /// The definitions that the code of a definition uses itself, in order.
    pub(crate) fn uses(&self, id: DefId) -> Vec<DefId> {
        let mut all = Vec::new();
        if let Some(DefKind::Function { code, .. } | DefKind::Value { code, .. }) =
            &self.def(id).kind
        {
            code.uses(&mut all);
        }
        all.extend(self.item_converters(id));
        all
    }
}

impl Compiler {
    /// Orders a file's values so that each comes after those that its initializer reads.
    pub(crate) fn order_values(&mut self, ids: &[DefId]) -> Vec<Diagnostic> {
        let is_value = |id: &&DefId| self.state.def(**id).class == Class::Value;
        let values: Vec<DefId> = ids.iter().filter(is_value).copied().collect();
        let mut uses = HashMap::new();
        let errors: Vec<_> =
            values.iter().filter_map(|value| self.value_in_cycle(*value, &mut uses)).collect();
        if !errors.is_empty() {
            return errors;
        }
        let (mut seen, mut ordered) = (HashSet::new(), Vec::new());
        for value in &values {
            // Each entry is a definition and how many of its uses have been visited.
            let mut open = vec![(*value, 0)];
            if !seen.insert(*value) {
                continue;
            }
            while let Some((id, next)) = open.last_mut() {
                match uses[id].get(*next).copied() {
                    Some(used) => {
                        *next += 1;
                        if seen.insert(used) {
                            open.push((used, 0));
                        }
                    }
                    None => {
                        ordered.push(*id);
                        open.pop();
                    }
                }
            }
        }
        for id in ordered.into_iter().filter(|id| values.contains(id)) {
            self.order += 1;
            if let Some(DefKind::Value { order, .. }) = &mut self.state.def_mut(id).kind {
                *order = self.order;
            }
        }
        Vec::new()
    }

    /// Reports a value whose initializer would read the value itself.
    fn value_in_cycle(
        &self,
        value: DefId,
        uses: &mut HashMap<DefId, Vec<DefId>>,
    ) -> Option<Diagnostic> {
        // Each definition that was reached, with the position of the one that uses it.
        let mut reached = vec![(value, 0)];
        let mut seen = HashSet::from([value]);
        let mut next = 0;
        while next < reached.len() {
            let id = reached[next].0;
            for used in uses.entry(id).or_insert_with(|| self.state.uses(id)) {
                if *used == value {
                    let def = self.state.def(value);
                    let message = format!("the value of `{}` depends on itself", def.name);
                    let mut diagnostic = Diagnostic::at(def.span, message, "");
                    let mut at = next;
                    while at != 0 {
                        let user = self.state.def(reached[at].0);
                        diagnostic =
                            diagnostic.label(user.span, format!("through `{}`", user.name));
                        at = reached[at].1;
                    }
                    return Some(diagnostic);
                }
                if seen.insert(*used) {
                    reached.push((*used, next));
                }
            }
            next += 1;
        }
        None
    }
}
