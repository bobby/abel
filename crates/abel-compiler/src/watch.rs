//! Where names are used, for tools that show and change code.
//!
//! What compiles the code notes this, so a tool knows exactly what the compiler knows, also about
//! code that macros make. It is noted for code with errors too.

use crate::{Compiler, DefId, DefKind, State, TypeKind};
use abel_syntax::{Sources, Span, Symbol};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex};

/// What a name stands for. Definitions are named, since a failed change undoes their numbers.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Target {
    Def {
        namespace: String,
        name: String,
    },
    /// A case of a variant.
    Case {
        namespace: String,
        variant: String,
        name: String,
    },
    /// A parameter or another local name, by where it is bound.
    Local(Span),
    /// What is in front of the slash, which can be an alias.
    Namespace(String),
}

/// A local name, where it is bound.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binding {
    pub name: String,
    /// As much as is known. `_` stands for the rest.
    pub ty: Option<String>,
}

#[derive(Clone, Debug, Default)]
pub struct Uses {
    /// What names in the source stand for. One can stand for several things, such as a record and
    /// its constructor, or a name in code that a macro repeats.
    pub names: BTreeMap<Span, BTreeSet<Target>>,
    /// What code that macros make uses, by the span of the macro's use.
    pub hidden: BTreeMap<Span, BTreeSet<Target>>,
    pub locals: BTreeMap<Span, Binding>,
    /// Where macros are used.
    pub expansions: BTreeSet<Span>,
}

impl Uses {
    fn note(&mut self, sources: &Sources, span: Span, written: &str, target: Target) {
        let text = sources.snippet(span);
        let text =
            text.rsplit_once('/').filter(|(before, _)| !before.is_empty()).map_or(text, |t| t.1);
        let plain = text.strip_prefix("->").or(text.strip_prefix("map->"));
        let is_written = text == written || plain == Some(written);
        let all = if is_written { &mut self.names } else { &mut self.hidden };
        all.entry(span).or_default().insert(target);
    }
}

#[derive(Default)]
pub(crate) struct Log {
    names: BTreeSet<(Span, Box<str>, Target)>,
    locals: BTreeMap<Span, Binding>,
    expansions: BTreeSet<Span>,
    /// Whether nothing is noted for now.
    is_quiet: bool,
}

/// Where the compiler notes what it finds, if anybody wants to know.
#[derive(Clone, Default)]
pub(crate) struct Watch(Option<Arc<Mutex<Log>>>);

impl Watch {
    pub fn is_on(&self) -> bool {
        self.0.is_some()
    }

    fn with(&self, change: impl FnOnce(&mut Log)) {
        if let Some(log) = &self.0 {
            let mut log = log.lock().unwrap();
            if !log.is_quiet {
                change(&mut log);
            }
        }
    }

    /// Looks something up that the code doesn't use by that.
    pub fn quietly<T>(&self, look: impl FnOnce() -> T) -> T {
        let set = |is_quiet| {
            if let Some(log) = &self.0 {
                log.lock().unwrap().is_quiet = is_quiet;
            }
        };
        set(true);
        let found = look();
        set(false);
        found
    }

    pub fn local(&self, span: Span, binding: Span, name: &str) {
        self.with(|log| {
            log.names.insert((span, name.into(), Target::Local(binding)));
        });
    }

    /// Notes where a local name is bound. Those that the compiler makes up can't be written.
    pub fn binding(&self, span: Span, name: &str) {
        if !name.is_empty() && !name.starts_with(['(', '{']) {
            self.with(|log| {
                let binding = Binding { name: name.to_owned(), ty: None };
                log.locals.entry(span).or_insert(binding);
            });
        }
    }

    pub fn local_type(&self, span: Span, ty: impl FnOnce() -> String) {
        self.with(|log| {
            if let Some(local) = log.locals.get_mut(&span) {
                local.ty = Some(ty());
            }
        });
    }

    pub fn expansion(&self, span: Span) {
        self.with(|log| {
            log.expansions.insert(span);
        });
    }

    pub fn namespace(&self, span: Span, symbol: &Symbol, full: &str) {
        self.with(|log| {
            log.names.insert((span, symbol.name.clone(), Target::Namespace(full.to_owned())));
        });
    }
}

impl State {
    /// The cases of a variant, with where each is.
    pub fn cases(&self, id: DefId) -> Vec<(String, Span)> {
        let Some(DefKind::Type(ty)) = &self.def(id).kind else { return Vec::new() };
        match &self.type_def(*ty).kind {
            TypeKind::Variant(cases) => {
                cases.iter().map(|case| (case.name.clone(), case.span)).collect()
            }
            TypeKind::Record(_) => Vec::new(),
        }
    }

    /// The fields of all records that programs see.
    pub fn field_names(&self) -> impl Iterator<Item = &str> {
        let written = self.defs().filter(|(_, def)| def.is_written() && !def.is_private());
        let fields = written.filter_map(|(_, def)| match &def.kind {
            Some(DefKind::Type(ty)) => match &self.type_def(*ty).kind {
                TypeKind::Record(fields) => Some(fields),
                TypeKind::Variant(_) => None,
            },
            _ => None,
        });
        fields.flatten().map(|field| &*field.name)
    }

    pub(crate) fn note_def(&self, span: Span, name: &str, id: DefId) {
        self.watch.with(|log| {
            let def = self.def(id);
            let (namespace, full) = (def.namespace.clone(), def.name.clone());
            log.names.insert((span, name.into(), Target::Def { namespace, name: full }));
        });
    }

    pub(crate) fn note_case(&self, span: Span, name: &str, id: DefId) {
        // What makes a record has no name of its own.
        if let Some(record) = name.strip_prefix("->").filter(|record| *record == self.def(id).name)
        {
            return self.note_def(span, record, id);
        }
        self.watch.with(|log| {
            let def = self.def(id);
            let (namespace, variant) = (def.namespace.clone(), def.name.clone());
            let case = Target::Case { namespace, variant, name: name.to_owned() };
            log.names.insert((span, name.into(), case));
        });
    }
}

impl Compiler {
    /// Notes from now on where names are used.
    pub fn watch(&mut self) {
        self.state.watch = Watch(Some(Arc::default()));
    }

    /// What was noted since `watch`, which ends with this.
    pub fn take_uses(&mut self) -> Uses {
        let Some(log) = std::mem::take(&mut self.state.watch).0 else { return Uses::default() };
        let log = std::mem::take(&mut *log.lock().unwrap());
        // A file that has errors is loaded again for each that needs it. The last time counts.
        let mut last = BTreeMap::new();
        for file in self.sources.files() {
            last.insert(self.sources.name(file), file);
        }
        let same = |span: Span| Span { file: last[self.sources.name(span.file)], ..span };
        let expansions = log.expansions.into_iter().map(same).collect();
        let mut uses = Uses { expansions, ..Uses::default() };
        for (span, name, target) in log.names {
            let target = match target {
                Target::Local(span) => Target::Local(same(span)),
                target => target,
            };
            uses.note(&self.sources, same(span), &name, target);
        }
        let is_written =
            |(span, binding): &(Span, Binding)| self.sources.snippet(*span) == binding.name;
        let locals = log.locals.into_iter().map(|(span, binding)| (same(span), binding));
        uses.locals = locals.filter(is_written).collect();
        uses
    }
}
