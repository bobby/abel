//! The part of Abel that is written in Abel.
//!
//! A process compiles it once, and every compiler starts with the result. Its namespaces
//! need not be required, and the public names of `abel.core` need no prefix. A namespace
//! that defines such a name itself hides the library's.

use crate::DefId;
use crate::compiler::{Compiler, NoLoader, Unit};
use crate::emit::{self, Output};
use crate::expand::Macros;
use crate::protocol::Part;
use crate::state::{Class, Def, DefKind, Scope, State};
use crate::types::{Collection, Con, Named, Signature, Type};
use crate::wit::{Import, Wit};
use abel_syntax::{Diagnostic, Form, Kind, Sources, Span, Symbol};
use serde::{Deserialize, Serialize};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::{Arc, LazyLock, OnceLock};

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
            include_str!("library/weak.abel"),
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
    ("abel.json", "abel/json.abel", include_str!("library/json.abel")),
    ("abel.net", "abel/net.abel", include_str!("library/net.abel")),
    (SERVE, "abel/serve.abel", include_str!("library/serve.abel")),
    ("abel.time", "abel/time.abel", include_str!("library/time.abel")),
    ("abel.random", "abel/random.abel", include_str!("library/random.abel")),
    (
        "abel.string",
        "abel/string.abel",
        concat!(include_str!("library/string.abel"), include_str!("library/case.abel")),
    ),
];

/// Whether a file with this name is part of Abel's library.
pub fn is_library_file(name: &str) -> bool {
    FILES
        .iter()
        .map(|(file, _)| file)
        .chain(BUNDLED.iter().map(|(_, file, _)| file))
        .any(|f| *f == name)
}

/// Abel's namespaces that programs can require.
pub fn bundled_namespaces() -> impl Iterator<Item = &'static str> {
    BUNDLED.iter().map(|(name, ..)| *name).filter(|name| *name != SERVE)
}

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

/// The functions that turn a map into the list that it is for other components, and back.
pub(crate) const MAP_CONVERTERS: [&str; 2] = ["give-map", "map-of"];

/// The functions whose operations convert the items of a stream or future.
const CHANNEL_USERS: [&str; 2] = ["end-read", "send"];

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

/// What a session answers requests with.
const SERVE: &str = "abel.serve";

/// The name of the last value at a prompt.
pub(crate) const LAST: &str = "*1";

/// The types of `abel.syntax` that need no prefix.
const VISIBLE: &[&str] = &["Syntax", "MacroError"];

/// What every compiler starts with.
#[derive(Clone, Serialize, Deserialize)]
pub(crate) struct Library {
    pub sources: Sources,
    pub state: State,
    pub slots: u32,
    pub globals: u32,
    pub order: u32,
    pub homes: BTreeMap<DefId, u32>,
}

/// The library as `Precompiled::new` wrote it.
static SNAPSHOT: OnceLock<&[u8]> = OnceLock::new();

/// Lets this process read what `Precompiled::new` wrote instead of compiling the library. This must come
/// before the first compiler is made.
pub fn provide(snapshot: &'static [u8]) {
    // A second one says the same.
    let _ = SNAPSHOT.set(snapshot);
}

static COMPILED: LazyLock<Library> = LazyLock::new(|| {
    if let Some(library) = SNAPSHOT.get().and_then(|bytes| crate::snapshot::read(bytes)) {
        return library;
    }
    compile(Compiler::empty())
});

fn compile(mut compiler: Compiler) -> Library {
    for (name, text) in FILES {
        if let Err(errors) = compiler.load_file(name, text) {
            let errors = errors.iter().map(|e| e.render(&compiler.sources, false));
            panic!("the library has mistakes:\n{}", errors.collect::<String>());
        }
    }
    let mut state = compiler.state;
    state.hide_arities(0);
    state.library = state.defs.len() as u32;
    state.compiled = state.library;
    state.installed.clear();
    let (slots, globals, order) = (compiler.slots, compiler.globals, compiler.order);
    let homes = BTreeMap::new();
    Library { sources: compiler.sources, state, slots, globals, order, homes }
}

/// The library's name for a namespace that need not be required.
pub(crate) fn always_visible(namespace: &str) -> Option<&'static str> {
    [CORE, SYNTAX].into_iter().find(|name| *name == namespace)
}

impl Library {
    pub fn compiled() -> Self {
        COMPILED.clone()
    }
}

/// The library in the form in which it is quick to load.
pub struct Precompiled {
    /// For `provide`.
    pub snapshot: Vec<u8>,
    /// Modules for sessions, which `Unit::modules` refers to.
    pub modules: Vec<Output>,
    /// A compiler that starts with all that.
    pub compiler: Compiler,
}

/// What programs often use, for the copies of generic functions that it needs.
const COMMON: &str = include_str!("library/common.abel");

impl Compiler {
    /// Compiles all namespaces that come with Abel again, and notes where names are used.
    pub fn watched_library(
        wit: Box<dyn Wit>,
        macros: Box<dyn Macros>,
    ) -> Result<Self, Vec<Diagnostic>> {
        let mut empty = Compiler::empty();
        empty.watch();
        let mut compiler = Compiler::with_library(compile(empty), Box::new(NoLoader), wit);
        compiler.macros = macros;
        compiler.require_all()?;
        Ok(compiler)
    }

    /// Loads all namespaces that come with Abel.
    pub fn require_all(&mut self) -> Result<(), Vec<Diagnostic>> {
        BUNDLED.iter().try_for_each(|(name, ..)| self.require(name).map(|_| ()))
    }
}

impl Precompiled {
    /// Compiles the library with all namespaces that come with Abel, and copies of generic
    /// functions for common types.
    pub fn new(wit: Box<dyn Wit>, macros: Box<dyn Macros>) -> Result<Self, Vec<Diagnostic>> {
        // This doesn't use the library that other compilers start with, which could come from
        // here.
        let mut compiler =
            Compiler::with_library(compile(Compiler::empty()), Box::new(NoLoader), wit);
        compiler.macros = macros;
        compiler.require_all()?;
        compiler.load_file("abel/common.abel", COMMON)?;
        let Compiler { sources, mut state, mut slots, globals, order, needs, wit, macros, .. } =
            compiler;
        state.namespaces.remove("user");
        state.put_to_sleep(&needs);
        // Nothing can use its definitions, only the copies.
        state.asleep.remove("abel.common");
        state.compiled = state.defs.len() as u32;
        state.installed.clear();
        state.shorten_forms();

        let mut groups: BTreeMap<&str, Vec<DefId>> = BTreeMap::new();
        for id in (0..state.compiled).map(DefId) {
            let def = state.def(id);
            // An import that is replaced is compiled again, and is short.
            let is_ready = matches!(def.kind, Some(DefKind::Function { .. }))
                && def.broken.is_none()
                && state.import(id).is_none();
            let is_known = always_visible(&def.namespace).is_some() || is_bundled(&def.namespace);
            if is_ready && is_known {
                groups.entry(&def.namespace).or_default().push(id);
            }
        }
        let (mut homes, mut modules) = (BTreeMap::new(), Vec::new());
        for (index, functions) in groups.into_values().enumerate() {
            homes.extend(functions.iter().map(|id| (*id, index as u32)));
            let unit = Unit { functions, ..Unit::default() };
            let name = index.to_string();
            let output = emit::session(&state, &unit, &name, slots, emit::Options::default());
            slots += output.slots;
            modules.push(output);
        }
        let library = Library { sources, state, slots, globals, order, homes };
        let snapshot = crate::snapshot::write(&library);
        let mut compiler = Compiler::with_library(library, Box::new(NoLoader), wit);
        compiler.macros = macros;
        Ok(Self { snapshot, modules, compiler })
    }
}

impl State {
    /// Leaves out what only matters when a definition is checked again. What needs no prefix has
    /// no protocols that a program could implement, so its functions and values never are.
    fn shorten_forms(&mut self) {
        // Copies of a generic function share its form.
        let mut known: HashMap<*const Form, Arc<Form>> = HashMap::new();
        for def in &mut self.defs {
            let Kind::List(items) = &def.form.kind else { continue };
            let is_fixed = def.part.is_none()
                && always_visible(&def.namespace).is_some()
                && matches!(def.class, Class::Function | Class::Value);
            if !is_fixed {
                continue;
            }
            let form = known.entry(Arc::as_ptr(&def.form)).or_insert_with(|| {
                let kind = Kind::List(items.iter().take(2).cloned().collect());
                Form { kind, ..Form::clone(&def.form) }.into()
            });
            let form = form.clone();
            Arc::make_mut(def).form = form;
        }
    }

    /// The functions that a call with this signature uses to pass streams, futures and maps on,
    /// with the types that they are for.
    pub(crate) fn conversions(&self, signature: &Signature) -> Vec<(DefId, Arc<[Type]>)> {
        let mut all = Vec::new();
        let core = |name| self.core_def(name).expect("the library has it");
        for (is_future, item) in self.channels_of(signature) {
            let args: Arc<[Type]> = [item].into();
            all.extend(converters(is_future).map(|name| (core(name), args.clone())));
        }
        for ty in signature.params.iter().chain([&signature.ret]) {
            all.extend(self.map_conversions(ty));
        }
        let mut seen = HashSet::new();
        all.retain(|conversion| seen.insert(conversion.clone()));
        all
    }

    /// The same for the maps in a type.
    pub(crate) fn map_conversions(&self, ty: &Type) -> Vec<(DefId, Arc<[Type]>)> {
        let mut maps = Vec::new();
        self.maps_in(ty, &mut HashSet::new(), &mut maps);
        let all = maps.into_iter().flat_map(|args| {
            MAP_CONVERTERS
                .map(|name| (self.core_def(name).expect("the library has it"), args.clone()))
        });
        all.collect()
    }

    /// For an instance that reads or writes what another component has, the conversions of the
    /// maps in the items. Its code calls them, although no expression does.
    pub(crate) fn item_conversions(
        &self,
        generic: DefId,
        args: &[Type],
    ) -> Vec<(DefId, Arc<[Type]>)> {
        match CHANNEL_USERS.iter().any(|name| self.core_def(name) == Some(generic)) {
            true => self.map_conversions(&args[0]),
            false => Vec::new(),
        }
    }

    /// The same that exist.
    pub(crate) fn item_converters(&self, id: DefId) -> Vec<DefId> {
        let Some(instance) = &self.def(id).instance else { return Vec::new() };
        let all = self.item_conversions(instance.generic, &instance.args).into_iter();
        all.filter_map(|key| self.instances.get(&key).copied()).collect()
    }

    /// The functions that exist of those that a call with this signature uses.
    pub(crate) fn converters_of(&self, signature: &Signature) -> Vec<DefId> {
        let all = self.conversions(signature).into_iter();
        all.filter_map(|key| self.instances.get(&key).copied()).collect()
    }

    pub fn macros(&self) -> impl Iterator<Item = DefId> {
        self.defs().filter(|(_, def)| def.macro_params.is_some()).map(|(id, _)| id)
    }

    /// The imports that Abel's namespaces use.
    pub fn library_imports(&self) -> BTreeSet<Import> {
        let own = self.defs().filter(|(_, def)| is_bundled(&def.namespace));
        let used = own.flat_map(|(id, _)| self.uses(id));
        used.filter_map(|id| self.import(id).cloned()).collect()
    }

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

    /// Whether a type is that of maps.
    pub(crate) fn is_map(&self, ty: &Type) -> bool {
        // Most other types are told apart by the name alone.
        ty.named().is_some_and(|named| &*self.type_def(named.id).name == "Map")
            && self.is_library_type(ty, "Map")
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
            // Those outside of interfaces belong to the program.
            let is_known = |(import, _): &&(Import, u32)| !self.asleep.contains_key(&import.module);
            let first = all.iter().find(is_known)?;
            Some((channel_name(*is_future, item), first))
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

    /// Whether a type has something that components give each other in another form: a stream,
    /// future or resource, which is a number for them and a block here, or a map, which is a
    /// list for them.
    pub(crate) fn has_handle(&self, ty: &Type) -> bool {
        self.finds_handle(ty, &mut HashSet::new())
    }

    fn finds_handle(&self, ty: &Type, seen: &mut HashSet<Type>) -> bool {
        if self.channel(ty).is_some()
            || self.resource(ty).is_some()
            || self.shared_resource(ty).is_some()
            || self.exported_resource(ty).is_some()
            || self.is_map(ty)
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

    /// Finds the types of the keys and values of the maps in a type, where `has_handle` finds
    /// them too, and in streams, futures and other maps.
    fn maps_in(&self, ty: &Type, seen: &mut HashSet<Type>, found: &mut Vec<Arc<[Type]>>) {
        let Type::Con(con, parts) = ty else { return };
        if !seen.insert(ty.clone()) {
            return;
        }
        if self.is_map(ty) {
            found.push(parts.to_vec().into());
        }
        if self.is_map(ty) || self.channel(ty).is_some() || *con == Con::Array {
            return parts.iter().for_each(|part| self.maps_in(part, seen, found));
        }
        let cases = crate::layout::Layouts::new(self).cases(ty);
        for slot in cases.iter().flat_map(|cases| &cases.cases).flatten().filter(|s| !s.boxed) {
            self.maps_in(&slot.ty, seen, found);
        }
    }

    /// Whether a type has a map that is a list for other components.
    pub(crate) fn has_map(&self, ty: &Type) -> bool {
        let mut found = Vec::new();
        self.maps_in(ty, &mut HashSet::new(), &mut found);
        !found.is_empty()
    }

    /// How values are written that only their type tells something about.
    pub fn unreadable(&self, ty: &Type) -> Option<Cow<'static, str>> {
        if self.resource(ty).is_some() {
            return Some(format!("#<{ty}>").into());
        }
        if let Type::Con(Con::Weak, _) = ty {
            return Some("#<weak>".into());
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
                && !matches!(
                    def.part,
                    Some(Part::Implementation(..) | Part::Dynamic(_) | Part::Maker(_))
                )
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

    /// The text of one of the library's files.
    pub fn library_source(&self, sources: &Sources, name: &str) -> Option<Arc<str>> {
        let own = (0..FILES.len() as u32).filter_map(|file| Some(sources.span(file, 0, 0)?.file));
        let mut all = own.chain(self.bundled_files.iter().copied());
        all.find(|file| sources.name(*file) == name).map(|file| sources.text(file))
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
            true => {
                let found = self.library_def(&symbol.name);
                Ok(found.inspect(|id| self.note_def(span, &symbol.name, *id)))
            }
            false => Ok(None),
        }
    }
}
