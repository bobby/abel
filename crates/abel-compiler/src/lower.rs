//! The stage between typed code and WebAssembly.
//!
//! `infer` produces typed code for one definition at a time, without regard to memory, and
//! that is what a definition keeps. When a module is made, this stage turns the code of
//! everything that the module needs into what `emit` translates:
//!
//! 1. For a component, `known` copies functions for the functions that they are given.
//! 2. `borrow` finds out which values a function or a local only borrows. For a component, it
//!    looks at the whole program.
//! 3. Dynamic values, which are records of functions until then, get their own representation.
//! 4. `own` decides which uses move a value and where values are dropped.
//! 5. `suspend` finds out what functions that wait must save.

mod borrow;
mod known;
mod own;
pub mod suspend;

use self::borrow::{Borrowed, analyze};
use self::own::{Lent, own};
use crate::DefId;
use crate::ir::{Callee, Code, Expr, ExprKind};

use crate::state::{Class, DefKind, State};
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::Arc;

/// A definition, or the expression being evaluated.
type Owner = Option<DefId>;

/// The code of a module's definitions, which is lowered when it is asked for.
pub(crate) struct Lowering<'a> {
    state: &'a State,
    /// The expression being evaluated, if the module is for one.
    pub entry: Option<Arc<Code>>,
    /// Whether to leave out what only saves work, so that tests can compare the results.
    naive: bool,
    /// What the whole program borrows, unless the module is for a session.
    program: Option<Borrowed>,
    /// The code of the program after `known`.
    copies: HashMap<Owner, Arc<Code>>,
    done: RefCell<HashMap<Owner, Lowered>>,
}

#[derive(Clone)]
struct Lowered {
    code: Arc<Code>,
    /// Which parameters each of its functions borrows.
    borrows: Arc<Vec<Vec<bool>>>,
}

impl<'a> Lowering<'a> {
    /// Lowers code for a session, where all definitions can be replaced.
    pub fn session(state: &'a State, naive: bool) -> Self {
        Self {
            state,
            entry: None,
            naive,
            program: None,
            copies: HashMap::new(),
            done: RefCell::default(),
        }
    }

    /// Lowers a program that is called through some of its definitions.
    pub fn program(state: &'a State, exports: &[DefId], naive: bool) -> Self {
        let mut this = Self::session(state, naive);
        // The code that passes streams and futures to other components calls these.
        let reachable: BTreeSet<_> = exports.iter().flat_map(|id| state.reachable(*id)).collect();
        let imports = reachable.into_iter().filter(|id| state.import(*id).is_some());
        let callers = exports.iter().copied().chain(imports);
        let functions = callers.filter(|id| state.def(*id).class == Class::Function);
        let used = functions.flat_map(|id| state.converters_of(state.signature(id)));
        let mut roots = exports.to_vec();
        for id in used {
            if !roots.contains(&id) {
                roots.push(id);
            }
        }
        let mut all = Vec::new();
        if !naive {
            let mut found = HashSet::new();
            let reachable = roots.iter().flat_map(|id| state.reachable(*id));
            let reachable: Vec<_> = reachable
                .filter(|id| found.insert(*id) && state.def(*id).kind.is_some())
                .map(|id| (Some(id), typed(state, None, Some(id))))
                .collect();
            let mut budget = known::budget(reachable.iter().map(|(_, code)| *code));
            let mut once = known::called_once(reachable.iter().copied());
            known::leave_shared(state, reachable.iter().copied(), &mut once);
            // These are also called from outside.
            roots.iter().for_each(|id| _ = once.remove(&(Some(*id), 0)));
            let (mut seen, mut open) =
                (roots.iter().copied().collect::<HashSet<_>>(), roots.clone());
            while let Some(id) = open.pop() {
                if state.def(id).kind.is_none() {
                    continue;
                }
                let code = known::specialize(
                    state,
                    &|owner| typed(state, None, owner),
                    Some(id),
                    &once,
                    &mut budget,
                );
                let mut used = Vec::new();
                code.uses(&mut used);
                open.extend(used.into_iter().filter(|id| seen.insert(*id)));
                this.copies.insert(Some(id), code.clone());
                all.push((Some(id), code));
            }
        }
        let roots = roots.into_iter().map(Some).collect();
        this.program = Some(analyze(state, &all, &roots, false));
        this
    }

    fn typed(&self, owner: Owner) -> &Arc<Code> {
        self.copies.get(&owner).unwrap_or_else(|| typed(self.state, self.entry.as_ref(), owner))
    }

    /// The code of a definition, or of the entry.
    pub fn code(&self, owner: Owner) -> Arc<Code> {
        self.lowered(owner).code
    }

    /// Whether a function only borrows an argument, by the index of its parameters with what
    /// it captures.
    pub fn borrows(&self, owner: Owner, function: usize, param: usize) -> bool {
        self.lowered(owner).borrows[function][param]
    }

    fn lowered(&self, owner: Owner) -> Lowered {
        if let Some(lowered) = self.done.borrow().get(&owner) {
            return lowered.clone();
        }
        let lowered = self.lower(owner);
        self.done.borrow_mut().insert(owner, lowered.clone());
        lowered
    }

    fn lower(&self, owner: Owner) -> Lowered {
        let code = self.typed(owner);
        let own_borrowed;
        let borrowed = match &self.program {
            Some(borrowed) => borrowed,
            None if self.naive => {
                own_borrowed = Borrowed::default();
                &own_borrowed
            }
            None => {
                let all = [(owner, code.clone())];
                own_borrowed = analyze(self.state, &all, &HashSet::from([owner]), true);
                &own_borrowed
            }
        };
        let borrows = (code.functions.iter().enumerate()).map(|(index, function)| {
            let is_borrowed = |param: &_| borrowed.has((owner, index), *param);
            function.params.iter().map(is_borrowed).collect()
        });
        let borrows = Arc::new(borrows.collect());
        if let [function] = &code.functions[..]
            && let ExprKind::Import(..) = function.body.kind
        {
            // It passes its parameters on, whoever owns them.
            return Lowered { code: code.clone(), borrows };
        }
        let by = |callee: Callee, param: usize| {
            let (owner, index) = match callee {
                Callee::Local(index) => (owner, index),
                Callee::Def(id) => (Some(id), 0),
            };
            // A session only knows the functions of this definition.
            let is_known = self.program.is_some() || matches!(callee, Callee::Local(_));
            is_known && {
                let params = &self.typed(owner).functions[index].params;
                borrowed.has((owner, index), params[param])
            }
        };
        let mut code = Code::clone(code);
        for function in &mut code.functions {
            dynamic(self.state, &mut function.body);
        }
        own(&mut code, |index| Lent {
            state: self.state,
            session: self.program.is_none(),
            naive: self.naive,
            locals: borrowed.locals((owner, index)),
            by: &by,
        });
        suspend::plan(&mut code);
        Lowered { code: Arc::new(code), borrows }
    }
}

/// Makes dynamic values from what their methods capture, instead of from a function value for
/// each method.
fn dynamic(state: &State, expr: &mut Expr) {
    if let ExprKind::Make(_, methods) = &mut expr.kind
        && state.dynamic_protocol(&expr.ty).is_some()
    {
        let (mut callees, mut held) = (Vec::new(), Vec::new());
        for method in std::mem::take(methods) {
            let ExprKind::Closure(callee, captures) = method.kind else {
                unreachable!("only `dyn` makes dynamic values")
            };
            callees.push((callee, method.ty.suspends()));
            debug_assert!(matches!(captures[..], [Expr { kind: ExprKind::Local(..), .. }]));
            held = captures;
        }
        expr.kind = ExprKind::Dynamic(callees, held);
    }
    expr.parts_mut(&mut |part| dynamic(state, part));
}

/// The code that `infer` made.
fn typed<'s>(state: &'s State, entry: Option<&'s Arc<Code>>, owner: Owner) -> &'s Arc<Code> {
    match owner {
        None => entry.expect("the module is for an expression"),
        Some(id) => match state.def(id).kind.as_ref() {
            Some(DefKind::Function { code, .. } | DefKind::Value { code, .. }) => code,
            _ => unreachable!("other definitions have no code"),
        },
    }
}
