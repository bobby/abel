use crate::DefId;
use crate::ir::Code;
use crate::types::{Prim, Signature};
use abel_syntax::{Diagnostic, Form, Span, Symbol};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// Every namespace and definition. Cloning is cheap enough to undo a failed change.
#[derive(Clone, Default)]
pub struct State {
    pub(crate) namespaces: BTreeMap<String, Namespace>,
    pub(crate) defs: Vec<Def>,
}

#[derive(Clone, Default)]
pub(crate) struct Namespace {
    pub aliases: BTreeMap<String, String>,
    pub refers: BTreeMap<String, DefId>,
    pub defs: BTreeMap<String, DefId>,
}

/// An `^:export` mark.
#[derive(Clone, Debug)]
pub struct Export {
    /// `interface#function`, if it was given.
    pub path: Option<String>,
    pub span: Span,
}

#[derive(Clone)]
pub struct Def {
    pub namespace: String,
    pub name: String,
    /// Where the name is.
    pub span: Span,
    /// The whole definition, for checking it again.
    pub(crate) form: Arc<Form>,
    pub(crate) param_spans: Vec<Span>,
    pub export: Option<Export>,
    /// The core export name that a WIT world gives it.
    pub export_name: Option<String>,
    pub(crate) deps: BTreeSet<DefId>,
    /// Missing only while the definition is being compiled for the first time.
    pub(crate) kind: Option<DefKind>,
    pub(crate) is_function: bool,
    pub broken: Option<Broken>,
}

impl Def {
    /// The compiled definition.
    pub fn kind(&self) -> &DefKind {
        self.kind.as_ref().expect("not compiled yet")
    }
}

/// A function that no longer type-checks because something it uses changed. It keeps
/// its old signature, and calling it traps.
#[derive(Clone, Debug)]
pub struct Broken {
    pub diagnostics: Arc<Vec<Diagnostic>>,
}

#[derive(Clone)]
pub enum DefKind {
    Function {
        signature: Signature,
        /// The table slot that session code calls it through. A slot's signature never
        /// changes.
        slot: u32,
        code: Arc<Code>,
    },
    Value {
        ty: Prim,
        /// The session global that holds it. A global's type never changes.
        global: u32,
        code: Arc<Code>,
        /// Position in initialization order.
        order: u32,
    },
}

impl State {
    pub fn def(&self, id: DefId) -> &Def {
        &self.defs[id.0 as usize]
    }

    pub fn defs(&self) -> impl Iterator<Item = (DefId, &Def)> {
        self.defs.iter().enumerate().map(|(i, def)| (DefId(i as u32), def))
    }

    pub fn is_function(&self, id: DefId) -> bool {
        self.def(id).is_function
    }

    pub(crate) fn arity(&self, id: DefId) -> usize {
        self.def(id).param_spans.len()
    }

    /// The type of a function that has been compiled.
    pub fn signature(&self, id: DefId) -> &Signature {
        match &self.def(id).kind {
            Some(DefKind::Function { signature, .. }) => signature,
            _ => panic!("`{}` isn't a compiled function", self.def(id).name),
        }
    }

    pub(crate) fn value_type(&self, id: DefId) -> Prim {
        match &self.def(id).kind {
            Some(DefKind::Value { ty, .. }) => *ty,
            _ => panic!("`{}` isn't a compiled value", self.def(id).name),
        }
    }

    pub fn has_namespace(&self, name: &str) -> bool {
        self.namespaces.contains_key(name)
    }

    /// Finds the definition a symbol refers to from `ns`.
    pub(crate) fn lookup(
        &self,
        ns: &str,
        symbol: &Symbol,
        span: Span,
    ) -> Result<Option<DefId>, Diagnostic> {
        let current = &self.namespaces[ns];
        let name = &*symbol.name;
        let Some(prefix) = symbol.namespace.as_deref() else {
            return Ok(current.defs.get(name).or(current.refers.get(name)).copied());
        };
        let full = current.aliases.get(prefix).map_or(prefix, |s| s.as_str());
        let required = full == ns || current.aliases.values().any(|v| v == full);
        match self.namespaces.get(full).filter(|_| required) {
            Some(namespace) => Ok(namespace.defs.get(name).copied()),
            None => {
                let message = format!("unknown namespace `{prefix}`");
                let mut diagnostic = Diagnostic::at(span, message, "");
                if self.namespaces.contains_key(full) {
                    diagnostic = diagnostic.note(format!("add `[{full}]` to `:require` in `{ns}`"));
                }
                Err(diagnostic)
            }
        }
    }

    pub(crate) fn visible_names(&self, ns: &str, prefix: Option<&str>) -> Vec<String> {
        let current = &self.namespaces[ns];
        match prefix {
            None => current.defs.keys().chain(current.refers.keys()).cloned().collect(),
            Some(prefix) => {
                let full = current.aliases.get(prefix).map_or(prefix, |s| s.as_str());
                let names = self.namespaces.get(full).map(|n| n.defs.keys());
                names.into_iter().flatten().map(|n| format!("{prefix}/{n}")).collect()
            }
        }
    }
}
