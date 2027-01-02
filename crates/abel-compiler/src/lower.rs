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
use crate::op::Op;
use crate::types::Type;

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
    /// What the program can bind with `binding`, unless the module is for a session.
    bound: Option<BTreeSet<DefId>>,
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
            bound: None,
            copies: HashMap::new(),
            done: RefCell::default(),
        }
    }

    /// Lowers a program that is called through some of its definitions.
    pub fn program(state: &'a State, exports: &[DefId], naive: bool) -> Self {
        let mut this = Self::session(state, naive);
        // The code that passes streams, futures and maps to other components calls these.
        let reachable: BTreeSet<_> = exports.iter().flat_map(|id| state.reachable(*id)).collect();
        let items = reachable.iter().flat_map(|id| state.item_converters(*id));
        let imports = reachable.iter().copied().filter(|id| state.import(*id).is_some());
        let callers = exports.iter().copied().chain(imports);
        let functions = callers.filter(|id| state.def(*id).class == Class::Function);
        let used = functions.flat_map(|id| state.converters_of(state.signature(id))).chain(items);
        let mut roots = exports.to_vec();
        for id in used {
            if !roots.contains(&id) {
                roots.push(id);
            }
        }
        let mut all = Vec::new();
        let mut found = HashSet::new();
        let reachable = roots.iter().flat_map(|id| state.reachable(*id));
        let reachable: Vec<_> =
            reachable.filter(|id| found.insert(*id) && state.def(*id).kind.is_some()).collect();
        let mut bound = BTreeSet::new();
        for id in &reachable {
            let code = typed(state, None, Some(*id));
            code.functions.iter().for_each(|function| find_bound(&function.body, &mut bound));
        }
        let decided: HashMap<Owner, Arc<Code>> = (reachable.iter())
            .filter_map(|id| Some((Some(*id), decide(typed(state, None, Some(*id)), &bound)?)))
            .collect();
        this.bound = Some(bound);
        let typed = |owner| decided.get(&owner).unwrap_or_else(|| typed(state, None, owner));
        if !naive {
            let reachable: Vec<_> =
                reachable.into_iter().map(|id| (Some(id), typed(Some(id)))).collect();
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
                let code = known::specialize(state, &typed, Some(id), &once, &mut budget);
                let mut used = Vec::new();
                code.uses(&mut used);
                open.extend(used.into_iter().filter(|id| seen.insert(*id)));
                this.copies.insert(Some(id), code.clone());
                all.push((Some(id), code));
            }
        }
        for (owner, code) in &decided {
            this.copies.entry(*owner).or_insert_with(|| code.clone());
        }
        let roots = roots.into_iter().map(Some).collect();
        this.program = Some(analyze(state, &all, &roots, false));
        this
    }

    /// Whether `binding` can bind a definition, or any if there is none.
    pub fn binds(&self, id: Option<DefId>) -> bool {
        self.bound.as_ref().is_none_or(|bound| binds(bound, id))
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

fn binds(bound: &BTreeSet<DefId>, id: Option<DefId>) -> bool {
    id.map_or(!bound.is_empty(), |id| bound.contains(&id))
}

/// Finds the definitions that `binding` binds.
fn find_bound(expr: &Expr, bound: &mut BTreeSet<DefId>) {
    if let ExprKind::Op(Op::BoundKey(id), _) = expr.kind {
        bound.insert(id);
    }
    expr.parts(&mut |part| find_bound(part, bound));
}

/// Chooses between the code for definitions that the program binds and that for others, if
/// some code depends on it. Nothing of this is left where a program doesn't use `binding`.
fn decide(code: &Arc<Code>, bound: &BTreeSet<DefId>) -> Option<Arc<Code>> {
    fn depends(expr: &Expr) -> bool {
        let mut found = matches!(expr.kind, ExprKind::Op(Op::Binds(_), _));
        expr.parts(&mut |part| found = found || depends(part));
        found
    }
    fn choose(expr: &mut Expr, bound: &BTreeSet<DefId>) {
        if let ExprKind::If(test, then, other) = &mut expr.kind
            && let ExprKind::Op(Op::Binds(id), _) = test.kind
        {
            let chosen = if binds(bound, id) { then } else { other };
            let chosen =
                std::mem::replace(&mut **chosen, Expr::new(Type::UNIT, expr.span, ExprKind::Unit));
            *expr = chosen;
            return choose(expr, bound);
        }
        expr.parts_mut(&mut |part| choose(part, bound));
    }
    code.functions.iter().any(|function| depends(&function.body)).then(|| {
        let mut code = Code::clone(code);
        code.functions.iter_mut().for_each(|function| choose(&mut function.body, bound));
        Arc::new(code)
    })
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
