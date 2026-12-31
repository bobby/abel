//! The part of Abel that is written in Abel.
//!
//! A process compiles it once, and every compiler starts with the result. Its namespaces
//! need not be required, and the public names of `abel.core` need no prefix. A namespace
//! that defines such a name itself hides the library's.

use crate::DefId;
use crate::compiler::Compiler;
use crate::protocol::Part;
use crate::state::{Class, Def, Scope, State};
use crate::types::{Collection, Con, Named, Signature, Type};
use crate::wit::Import;
use abel_syntax::{Diagnostic, Sources, Span, Symbol};
use std::borrow::Cow;
use std::collections::HashSet;
use std::sync::{Arc, LazyLock};

/// The namespace of everything that needs no prefix, including what is built in.
pub const CORE: &str = "abel.core";
/// The namespace of syntax values.
pub const SYNTAX: &str = "abel.syntax";

/// The names of the files and their text, each after those that it requires.
const FILES: &[(&str, &str)] = &[
    ("abel/syntax.abel", include_str!("library/syntax.abel")),
    (
        "abel/core.abel",
        concat!(
            include_str!("library/core.abel"),
            include_str!("library/text.abel"),
            include_str!("library/task.abel"),
            include_str!("library/stream.abel"),
            include_str!("library/buffer.abel"),
            include_str!("library/share.abel"),
            include_str!("library/io.abel")
        ),
    ),
];

/// Namespaces that are compiled only when they are required: their names, files and text.
pub(crate) const BUNDLED: &[(&str, &str, &str)] = &[
    (TEST, "abel/test.abel", include_str!("library/test.abel")),
    (CLI, "abel/cli.abel", include_str!("library/cli.abel")),
    (HTTP, "abel/http.abel", include_str!("library/http.abel")),
    ("abel.fs", "abel/fs.abel", include_str!("library/fs.abel")),
    ("abel.net", "abel/net.abel", include_str!("library/net.abel")),
    ("abel.time", "abel/time.abel", include_str!("library/time.abel")),
    ("abel.random", "abel/random.abel", include_str!("library/random.abel")),
    (
        "abel.string",
        "abel/string.abel",
        concat!(include_str!("library/string.abel"), include_str!("library/case.abel")),
    ),
];

/// Whether a namespace is one of those.
pub(crate) fn is_bundled(namespace: &str) -> bool {
    BUNDLED.iter().any(|(name, ..)| *name == namespace)
}

/// The functions that give the reading end of a stream or future to another component, and
/// that take one over.
pub(crate) fn converters(is_future: bool) -> [&'static str; 2] {
    match is_future {
        true => ["give-future", "take-future"],
        false => ["give-reader", "take-reader"],
    }
}

/// The name of a session's function that makes streams or futures with items of a type.
pub(crate) fn channel_name(is_future: bool, item: &Type) -> String {
    format!("{} {item:?}", if is_future { "future" } else { "stream" })
}

/// The namespace for command-line programs.
pub(crate) const CLI: &str = "abel.cli";

/// The namespace for HTTP.
pub(crate) const HTTP: &str = "abel.http";

/// The namespace for writing tests.
pub const TEST: &str = "abel.test";

/// The name of the last value at a prompt.
pub(crate) const LAST: &str = "*1";

/// The types of `abel.syntax` that need no prefix.
const VISIBLE: &[&str] = &["Syntax", "MacroError"];

/// What every compiler starts with.
#[derive(Clone)]
pub(crate) struct Library {
    pub sources: Sources,
    pub state: State,
    pub slots: u32,
    pub globals: u32,
    pub order: u32,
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
    state.hide_arities(0);
    state.library = state.defs.len() as u32;
    state.installed.clear();
    let (slots, globals, order) = (compiler.slots, compiler.globals, compiler.order);
    Library { sources: compiler.sources, state, slots, globals, order }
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
        id.0 < self.library || self.library == 0 || self.def(id).is_bundled
    }

    /// Makes messages name the functions from some definition on as programs do.
    pub(crate) fn hide_arities(&mut self, start: usize) {
        for def in &mut self.defs[start..] {
            if let Some((name, _)) = def.name.split_once('*').filter(|(name, _)| !name.is_empty()) {
                let name = name.into();
                Arc::make_mut(def).name = name;
            }
        }
    }

    /// The tests, in the order in which they were defined.
    pub fn tests(&self) -> impl Iterator<Item = DefId> {
        self.defs().filter(|(_, def)| def.is_test).map(|(id, _)| id)
    }

    /// A definition of `abel.test`, if that has been required.
    pub fn test_def(&self, name: &str) -> Option<DefId> {
        self.namespaces.get(TEST)?.defs.get(name).copied()
    }

    /// A definition of `abel.core`, public or not.
    pub(crate) fn core_def(&self, name: &str) -> Option<DefId> {
        self.namespaces.get(CORE)?.defs.get(name).copied()
    }

    /// What a name without a prefix means everywhere, unless it is built in or defined.
    pub(crate) fn library_def(&self, name: &str) -> Option<DefId> {
        match VISIBLE.contains(&name) {
            _ if name == LAST => self.last,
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

    /// Whether a type is that of tasks.
    pub fn is_task(&self, ty: &Type) -> bool {
        self.is_library_type(ty, "Task")
    }

    pub fn is_library_type(&self, ty: &Type, name: &str) -> bool {
        let named = |named: &Named| self.core_def(name) == Some(self.type_def(named.id).def);
        ty.named().is_some_and(named)
    }

    /// For the end of a stream or a future that components can give each other: whether it is a
    /// future, and the type of the items.
    pub fn channel<'t>(&self, ty: &'t Type) -> Option<(bool, &'t Type)> {
        let Type::Con(_, parts) = ty else { return None };
        let kinds = [("Reader", false), ("Future", true)];
        let found = kinds.iter().find(|(name, _)| self.is_library_type(ty, name));
        found.map(|(_, is_future)| (*is_future, &parts[0]))
    }

    /// The imports that have streams and futures of each type, by the name that a session's
    /// code asks for these with.
    pub fn channel_sources(&self) -> impl Iterator<Item = (String, &(Import, u32))> {
        let all = self.channels.iter();
        all.filter_map(|((is_future, item), all)| {
            Some((channel_name(*is_future, item), all.first()?))
        })
    }

    /// Whether this is what the end of a stream refers to its other end with, if that is in
    /// another component.
    pub fn is_link(&self, ty: &Type) -> bool {
        self.is_library_type(ty, "Link")
    }

    /// For the type of a resource, the module that has the function to drop it, and its name
    /// there.
    pub fn resource(&self, ty: &Type) -> Option<(&str, &str)> {
        let def = self.type_def(ty.named()?.id);
        Some((def.resource.as_ref()?, &def.name))
    }

    /// Whether a type has something that components give each other as a number, but that is a
    /// block here: a stream, future or resource.
    pub(crate) fn has_handle(&self, ty: &Type) -> bool {
        self.finds_handle(ty, &mut HashSet::new())
    }

    fn finds_handle(&self, ty: &Type, seen: &mut HashSet<Type>) -> bool {
        if self.channel(ty).is_some()
            || self.resource(ty).is_some()
            || self.shared_resource(ty).is_some()
            || self.exported_resource(ty).is_some()
        {
            return true;
        }
        // Items can have the array's own type in them.
        if let Type::Con(Con::Array, parts) = ty {
            return seen.insert(ty.clone()) && self.finds_handle(&parts[0], seen);
        }
        let cases = crate::layout::Layouts::new(self).cases(ty);
        let mut slots = cases.iter().flat_map(|cases| &cases.cases).flatten();
        slots.any(|slot| !slot.boxed && self.finds_handle(&slot.ty, seen))
    }

    /// The resource that a type shares. In lists and streams, components give each other that.
    pub fn shared_resource<'t>(&self, ty: &'t Type) -> Option<&'t Type> {
        let Type::Con(_, parts) = ty else { return None };
        parts.first().filter(|part| self.is_shared(ty) && self.resource(part).is_some())
    }

    /// The interface and name of a resource of the program. Exported functions have it shared.
    pub(crate) fn exported_resource(&self, ty: &Type) -> Option<&(String, String)> {
        let Type::Con(_, parts) = ty else { return None };
        let shared = parts.first().filter(|_| self.is_shared(ty))?;
        self.type_def(shared.named()?.id).exported.as_deref()
    }

    /// The type of an item of a list or stream without what makes resources in it shared.
    pub fn unshared(&self, ty: &Type) -> Type {
        match ty {
            _ if let Some(resource) = self.shared_resource(ty) => resource.clone(),
            Type::Con(con @ (Con::Tuple | Con::Option | Con::Result), parts) => {
                Type::new(con.clone(), parts.iter().map(|part| self.unshared(part)))
            }
            _ => ty.clone(),
        }
    }

    /// The streams and futures in a signature, in the order of their numbers in the names of
    /// the canonical ABI's functions.
    pub(crate) fn channels_of(&self, signature: &Signature) -> Vec<(bool, Type)> {
        let mut all = Vec::new();
        for ty in signature.params.iter().chain([&signature.ret]) {
            self.channels_in(ty, &mut all);
        }
        all
    }

    /// Finds the streams and futures in a type, with whether each is a future and the type of
    /// its items. They can't be in arrays, in each other or, since those from WIT aren't
    /// recursive, in fields that are boxed.
    fn channels_in(&self, ty: &Type, found: &mut Vec<(bool, Type)>) {
        if let Some((is_future, item)) = self.channel(ty) {
            return found.push((is_future, item.clone()));
        }
        let cases = crate::layout::Layouts::new(self).cases(ty);
        for slot in cases.iter().flat_map(|cases| &cases.cases).flatten().filter(|s| !s.boxed) {
            self.channels_in(&slot.ty, found);
        }
    }

    /// How values are written that only their type tells something about.
    pub fn unreadable(&self, ty: &Type) -> Option<Cow<'static, str>> {
        if self.resource(ty).is_some() {
            return Some(format!("#<{ty}>").into());
        }
        if let Some(protocol) = self.dynamic_protocol(ty) {
            return Some(format!("#<dyn {}>", protocol.name).into());
        }
        const ALL: &[(&str, &str)] = &[
            ("Task", "#<task>"),
            ("Reader", "#<reader>"),
            ("Writer", "#<writer>"),
            ("Future", "#<future>"),
            ("Promise", "#<promise>"),
            ("Buffer", "#<buffer>"),
            ("Shared", "#<shared>"),
        ];
        ALL.iter().find(|(name, _)| self.is_library_type(ty, name)).map(|(_, text)| (*text).into())
    }

    /// Whether what a type consists of is hidden outside of the library.
    pub fn is_opaque(&self, named: &Named) -> bool {
        let def = self.type_def(named.id);
        if def.resource.is_some() || self.is_dynamic(named.id) {
            return true;
        }
        let def = def.def;
        let hidden = [
            "Vec", "Map", "Set", "MapNode", "Keyword", "Task", "Reader", "Writer", "Future",
            "Promise", "Buffer", "Shared",
        ];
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
        const NAMES: &[&str] = &[
            "count", "nth", "get", "contains", "conj", "assoc", "concat", "slice", "pop", "empty",
            "chunks", "of",
        ];
        let is_one = |name: &str| {
            Collection::ALL.into_iter().any(|kind| {
                let rest = name.strip_prefix(&kind.name().to_lowercase());
                rest.and_then(|r| r.strip_prefix('-')).is_some_and(|name| NAMES.contains(&name))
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

    /// The version of one of the library's functions that takes another number of arguments.
    /// Its name ends with that, as in `map*1`. It is an ordinary function to anything else.
    pub(crate) fn overload(&self, id: DefId, count: usize) -> Option<DefId> {
        if !self.is_library(id) {
            return None;
        }
        let def = self.def(id);
        self.namespaces.get(&def.namespace)?.defs.get(&format!("{}*{count}", def.name)).copied()
    }

    /// Whether more arguments than two make more calls, as for `+`.
    pub(crate) fn is_folded(&self, id: DefId) -> bool {
        const FOLDED: &[&str] =
            &["comp", "dissoc", "disj", "merge", "union", "intersection", "difference"];
        FOLDED.iter().any(|name| self.core_def(name) == Some(id))
    }

    /// What programs can use of one of Abel's namespaces, apart from what is built in.
    pub fn public_library(&self, namespace: &str) -> impl Iterator<Item = &Def> {
        let all = self.defs().map(|(_, def)| def);
        all.filter(move |def| {
            def.namespace == namespace
                && !def.is_private
                && def.instance.is_none()
                && !matches!(def.part, Some(Part::Implementation(..) | Part::Dynamic(_)))
        })
    }

    /// The record that a constructor such as `->ReadError` makes, if it needs no prefix.
    pub(crate) fn library_record(&self, constructor: &str) -> Option<DefId> {
        let id = self.library_def(constructor.strip_prefix("->")?)?;
        if self.def(id).class != Class::Type {
            return None;
        }
        let ty = self.type_of_def(id);
        let is_hidden = ty.named().is_some_and(|named| self.is_opaque(named));
        (!is_hidden && self.record(&ty).is_some()).then_some(id)
    }

    /// The constructor of a variant that needs no prefix.
    pub(crate) fn library_case(&self, name: &str) -> Option<(DefId, usize)> {
        let found = self.namespaces.get(CORE)?.cases.get(name).copied();
        found.filter(|(id, _)| !self.def(*id).is_private)
    }

    /// Whether something in the library can't be named in a namespace, not even with its
    /// prefix.
    pub(crate) fn is_internal(&self, id: DefId, ns: &str) -> bool {
        if is_bundled(ns) {
            return false;
        }
        self.is_library(id) && self.def(id).is_private && self.def(id).namespace != ns
    }

    /// Whether source is the library's.
    pub fn is_library_file(&self, span: Span) -> bool {
        (span.file.index() as usize) < FILES.len() || self.bundled_files.contains(&span.file)
    }

    /// The generic function that a version for some types was made from, or the same.
    pub(crate) fn origin(&self, id: DefId) -> DefId {
        self.def(id).instance.as_ref().map_or(id, |instance| instance.generic)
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
        let is_seen = |id: &DefId| !self.is_internal(*id, scope.ns);
        if let Some(id) = self.lookup(scope, symbol, span)?.filter(is_seen) {
            return Ok(Some(id));
        }
        // A case hides it like a definition does.
        match symbol.namespace.is_none() && self.lookup_case(scope, symbol, span)?.is_none() {
            true => Ok(self.library_def(&symbol.name)),
            false => Ok(None),
        }
    }
}
