//! The part of Abel that is written in Abel.
//!
//! A process compiles it once, and every compiler starts with the result. Its namespaces
//! need not be required, and the public names of `abel.core` need no prefix. A namespace
//! that defines such a name itself hides the library's.

use crate::DefId;
use crate::compiler::Compiler;
use crate::state::{Scope, State};
use crate::types::{Collection, Con, Named, Type};
use abel_syntax::{Diagnostic, Sources, Span, Symbol};
use std::sync::LazyLock;

/// The namespace of everything that needs no prefix, including what is built in.
pub const CORE: &str = "abel.core";
/// The namespace of syntax values.
pub const SYNTAX: &str = "abel.syntax";

/// The names of the files and their text, each after those that it requires.
const FILES: &[(&str, &str)] = &[
    ("abel/syntax.abel", include_str!("library/syntax.abel")),
    ("abel/core.abel", include_str!("library/core.abel")),
];

/// The types of `abel.syntax` that need no prefix.
const VISIBLE: &[&str] = &["Syntax", "MacroError"];

/// What every compiler starts with.
#[derive(Clone)]
pub(crate) struct Library {
    pub sources: Sources,
    pub state: State,
    pub slots: u32,
}

static COMPILED: LazyLock<Library> = LazyLock::new(|| {
    let mut compiler = Compiler::empty();
    for (name, text) in FILES {
        if let Err(errors) = compiler.load_file(name, text) {
            let errors = errors.iter().map(|e| e.render(&compiler.sources, false));
            panic!("the library has mistakes:\n{}", errors.collect::<String>());
        }
    }
    let mut state = compiler.state;
    state.library = state.defs.len() as u32;
    state.installed.clear();
    Library { sources: compiler.sources, state, slots: compiler.slots }
});

/// The library's name for a namespace that need not be required.
pub(crate) fn always_visible(namespace: &str) -> Option<&'static str> {
    [CORE, SYNTAX].into_iter().find(|name| *name == namespace)
}

impl Library {
    pub fn compiled() -> Self {
        COMPILED.clone()
    }
}

impl State {
    /// Whether something was defined in Abel's own namespaces.
    pub fn is_library(&self, id: DefId) -> bool {
        id.0 < self.library || self.library == 0
    }

    /// A definition of `abel.core`, public or not.
    pub(crate) fn core_def(&self, name: &str) -> Option<DefId> {
        self.namespaces.get(CORE)?.defs.get(name).copied()
    }

    /// What a name without a prefix means everywhere, unless it is built in or defined.
    pub(crate) fn library_def(&self, name: &str) -> Option<DefId> {
        match VISIBLE.contains(&name) {
            true => self.syntax_def(name),
            false => self.core_def(name).filter(|id| !self.def(*id).is_private),
        }
    }

    /// What kind of collection a type constructor makes.
    pub fn collection(&self, con: &Con) -> Option<Collection> {
        match con {
            Con::Array => Some(Collection::Array),
            Con::Named(named) => {
                let def = self.type_def(named.id).def;
                let is = |kind: &Collection| self.core_def(kind.name()) == Some(def);
                Collection::ALL.into_iter().find(is)
            }
            _ => None,
        }
    }

    /// Whether what a type consists of is hidden outside of the library.
    pub fn is_opaque(&self, named: &Named) -> bool {
        let def = self.type_def(named.id).def;
        let hidden = ["Vec", "Map", "Set", "MapNode", "Keyword"];
        hidden.into_iter().any(|name| self.core_def(name) == Some(def))
    }

    pub(crate) fn collection_con(&self, kind: Collection) -> Con {
        match kind {
            Collection::Array => Con::Array,
            _ => self.core_con(kind.name()),
        }
    }

    /// The functions that operations on collections are replaced by.
    pub(crate) fn implementations_of_collections(&self) -> impl Iterator<Item = DefId> {
        let defs = self.namespaces.get(CORE).into_iter().flat_map(|core| &core.defs);
        let is_one = |name: &str| {
            Collection::ALL.into_iter().any(|kind| {
                name.strip_prefix(&kind.name().to_lowercase())
                    .is_some_and(|rest| rest.starts_with('-'))
            })
        };
        defs.filter(move |(name, id)| is_one(name) && self.is_function(**id)).map(|(_, id)| *id)
    }

    /// A type constructor that `abel.core` defines.
    pub(crate) fn core_con(&self, name: &str) -> Con {
        let id = self.core_def(name).unwrap_or_else(|| panic!("the library defines `{name}`"));
        let Type::Con(con, _) = self.type_of_def(id) else { unreachable!() };
        con
    }

    pub(crate) fn library_names(&self) -> impl Iterator<Item = String> {
        let names = self.namespaces.get(CORE).into_iter().flat_map(|core| core.defs.keys());
        names.filter(|name| self.library_def(name).is_some()).cloned()
    }

    /// Finds the definition that a symbol refers to, which may be the library's.
    pub(crate) fn lookup_visible<'b>(
        &self,
        scope: impl Into<Scope<'b>>,
        symbol: &Symbol,
        span: Span,
    ) -> Result<Option<DefId>, Diagnostic> {
        let scope = scope.into();
        if let Some(id) = self.lookup(scope, symbol, span)? {
            return Ok(Some(id));
        }
        // A case hides it like a definition does.
        match symbol.namespace.is_none() && self.lookup_case(scope, symbol, span)?.is_none() {
            true => Ok(self.library_def(&symbol.name)),
            false => Ok(None),
        }
    }
}
