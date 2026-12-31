//! The stage between typed code and WebAssembly.
//!
//! `infer` produces typed code for one definition at a time, without regard to memory, and
//! that is what a definition keeps. When a module is made, this stage turns the code of
//! everything that the module needs into what `emit` translates. Its passes run in this
//! order for each definition, and see the code of all others as `infer` left it:
//!
//! 1. `own` decides which uses move a value and where values are dropped.
//! 2. `suspend` finds out what functions that wait must save.

mod own;
pub mod suspend;

use crate::DefId;
use crate::ir::{Code, ExprKind};
use crate::layout::Layouts;
use crate::state::{DefKind, State};
use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::Arc;

/// The code of a module's definitions, which is lowered when it is asked for.
pub(crate) struct Lowering<'a> {
    state: &'a State,
    /// The expression being evaluated, if the module is for one.
    pub entry: Option<Arc<Code>>,
    done: RefCell<HashMap<Option<DefId>, Arc<Code>>>,
}

impl<'a> Lowering<'a> {
    pub fn new(state: &'a State) -> Self {
        Self { state, entry: None, done: RefCell::default() }
    }

    /// The code of a definition, or of the entry.
    pub fn code(&self, owner: Option<DefId>) -> Arc<Code> {
        if let Some(code) = self.done.borrow().get(&owner) {
            return code.clone();
        }
        let code = self.lower(match owner {
            None => self.entry.as_ref().expect("the module is for an expression"),
            Some(id) => match self.state.def(id).kind.as_ref() {
                Some(DefKind::Function { code, .. } | DefKind::Value { code, .. }) => code,
                _ => unreachable!("other definitions have no code"),
            },
        });
        self.done.borrow_mut().insert(owner, code.clone());
        code
    }

    fn lower(&self, code: &Arc<Code>) -> Arc<Code> {
        if let [function] = &code.functions[..]
            && let ExprKind::Import(..) = function.body.kind
        {
            // It passes its parameters on, whoever owns them.
            return code.clone();
        }
        let mut code = Code::clone(code);
        own::own(Layouts::new(self.state), &mut code);
        suspend::plan(&mut code);
        Arc::new(code)
    }
}
