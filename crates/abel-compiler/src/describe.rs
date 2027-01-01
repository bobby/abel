//! What tools for people show about definitions.

use crate::op::BUILTINS;
use crate::resolve::{SPECIAL, UNIT};
use crate::state::{DefKind, State, TypeKind};
use crate::{Compiler, DefId, Type};
use abel_syntax::{Span, Symbol};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::sync::Arc;

/// Whether calling a function can wait.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Suspends {
    Never,
    May,
    /// It depends on the functions that it is given.
    Depends,
}

/// A name that code can use.
#[derive(Clone, Debug, PartialEq)]
pub struct Description {
    /// The namespace that defines it.
    pub namespace: String,
    pub name: String,
    /// What kind of thing it is, in a word or two.
    pub kind: &'static str,
    /// The type of a value or function.
    pub ty: Option<String>,
    /// Set for functions.
    pub suspends: Option<Suspends>,
    pub docs: Option<Arc<str>>,
    /// Where it is defined, unless it is part of the language.
    pub span: Option<Span>,
    /// Whether it no longer type-checks because something that it uses changed.
    pub is_broken: bool,
}

impl Description {
    /// That of something about which no more is known.
    fn named(namespace: String, name: String, kind: &'static str) -> Self {
        let (ty, suspends, docs, span) = (None, None, None, None);
        Self { namespace, name, kind, ty, suspends, docs, span, is_broken: false }
    }
}

impl State {
    /// The kind of a definition, or its type if it is a function or value.
    pub fn show_definition(&self, id: DefId) -> String {
        let def = self.def(id);
        match def.kind() {
            _ if def.is_macro() => "macro".to_owned(),
            DefKind::Function { .. } | DefKind::Generic { .. } | DefKind::Method { .. } => {
                self.show_function(id)
            }
            DefKind::Value { .. } => self.show_value(id),
            DefKind::Type(_) => "type".to_owned(),
            DefKind::Protocol { .. } => "protocol".to_owned(),
        }
    }

    fn describe_def(&self, id: DefId) -> Description {
        let def = self.def(id);
        let signature = match &def.kind {
            _ if def.is_macro() => None,
            Some(DefKind::Function { signature, .. }) => Some(signature),
            Some(DefKind::Generic { generic, .. } | DefKind::Method { generic, .. }) => {
                Some(&generic.signature)
            }
            _ => None,
        };
        let kind = match &def.kind {
            _ if def.is_macro() => "macro",
            Some(DefKind::Function { .. } | DefKind::Generic { .. }) => "function",
            Some(DefKind::Method { .. }) => "method",
            Some(DefKind::Value { .. }) => "value",
            Some(DefKind::Protocol { .. }) => "protocol",
            Some(DefKind::Type(_)) | None => "type",
        };
        let has_type = signature.is_some() || kind == "value";
        Description {
            namespace: def.namespace.clone(),
            name: def.name.clone(),
            kind,
            ty: has_type.then(|| self.show_definition(id)),
            suspends: signature.map(|signature| match &signature.suspension {
                Type::Var(_) => Suspends::Depends,
                _ if signature.suspends() => Suspends::May,
                _ => Suspends::Never,
            }),
            docs: def.docs.clone(),
            span: Some(def.span),
            is_broken: def.broken.is_some(),
        }
    }

    /// What a name stands for in a namespace, if that is known.
    pub fn describe(&self, namespace: &str, symbol: &Symbol) -> Option<Description> {
        if !self.has_namespace(namespace) {
            return None;
        }
        // Problems have a place, but nobody sees these.
        let nowhere = self.defs().next()?.1.span;
        let is_seen =
            |id: &DefId| !self.is_internal(*id, namespace) && self.def(*id).kind.is_some();
        if let Some(id) = self.lookup(namespace, symbol, nowhere).ok().flatten().filter(is_seen) {
            return Some(self.describe_def(id));
        }
        let case = self.lookup_case(namespace, symbol, nowhere).ok().flatten();
        if let Some((id, case)) = case.filter(|(id, _)| is_seen(id)) {
            return self.describe_case(id, case);
        }
        let name = &*symbol.name;
        // The constructor of a record.
        if let Some(record) = name.strip_prefix("->").filter(|name| !name.is_empty()) {
            let record = Symbol { namespace: symbol.namespace.clone(), name: record.into() };
            // `->>` is no constructor.
            if let Some(found) = self.describe(namespace, &record).filter(|it| it.kind == "type") {
                return Some(Description { kind: "constructor", ..found });
            }
        }
        if symbol.namespace.is_some() {
            return None;
        }
        let kind = match name {
            UNIT => "value",
            _ if SPECIAL.contains(&name) => "special form",
            _ if BUILTINS.iter().any(|(known, _)| *known == name) => "built in",
            _ => {
                return match self.library_def(name) {
                    Some(id) => Some(self.describe_def(id)),
                    None => {
                        let (id, case) = self.library_case(name)?;
                        self.describe_case(id, case)
                    }
                };
            }
        };
        let namespace = crate::library::CORE.to_owned();
        Some(Description::named(namespace, name.to_owned(), kind))
    }

    fn describe_case(&self, id: DefId, case: usize) -> Option<Description> {
        let Some(DefKind::Type(ty)) = &self.def(id).kind else { return None };
        let TypeKind::Variant(cases) = &self.type_def(*ty).kind else { return None };
        let case = cases.get(case)?;
        Some(Description {
            kind: "case",
            name: case.name.clone(),
            ty: Some(self.show_type(&self.type_of_def(id))),
            span: Some(case.span),
            ..self.describe_def(id)
        })
    }

    /// The names that start with `prefix` in a namespace, as they are written there.
    pub fn complete(&self, namespace: &str, prefix: &str) -> Vec<(String, Description)> {
        let Some(current) = self.namespaces.get(namespace) else { return Vec::new() };
        let mut found = BTreeMap::new();
        if let Some((alias, start)) = prefix.split_once('/') {
            let Some(home) = current.aliases.get(alias).and_then(|name| self.namespaces.get(name))
            else {
                return Vec::new();
            };
            let constructors: Vec<_> = self.constructors(home, start).collect();
            let names = home.defs.keys().chain(home.cases.keys()).chain(&constructors);
            for name in names.filter(|name| name.starts_with(start)) {
                let symbol = Symbol { namespace: Some(alias.into()), name: name.as_str().into() };
                let plain = name.strip_prefix("->").unwrap_or(name);
                let is_hidden = home.defs.get(plain).is_some_and(|id| self.def(*id).is_private);
                if !is_hidden && let Some(description) = self.describe(namespace, &symbol) {
                    found.insert(format!("{alias}/{name}"), description);
                }
            }
            return found.into_iter().collect();
        }
        let own = current.defs.keys().chain(current.cases.keys()).chain(current.refers.keys());
        let language = SPECIAL.iter().chain(BUILTINS.iter().map(|(name, _)| name));
        let library: Vec<_> = self.library_names().collect();
        let constructors: Vec<_> = self.constructors(current, prefix).collect();
        let own = own.chain(&constructors);
        let names = own.chain(&library).map(String::as_str).chain(language.copied());
        for name in names {
            if name.starts_with(prefix)
                && let Some(description) = self.describe(namespace, &Symbol::plain(name))
            {
                found.insert(name.to_owned(), description);
            }
        }
        let aliases = current.aliases.iter().filter(|(alias, _)| alias.starts_with(prefix));
        for (alias, name) in aliases {
            let description = Description::named(name.clone(), name.clone(), "namespace");
            found.entry(format!("{alias}/")).or_insert(description);
        }
        found.into_iter().collect()
    }

    /// What makes the records of a namespace. They are offered once their name begins, or with
    /// those of another namespace.
    fn constructors(
        &self,
        home: &crate::state::Namespace,
        prefix: &str,
    ) -> impl Iterator<Item = String> {
        let is_record = |id: &DefId| match &self.def(*id).kind {
            Some(DefKind::Type(ty)) => matches!(self.type_def(*ty).kind, TypeKind::Record(_)),
            _ => false,
        };
        let records = home.defs.iter().filter(move |(_, id)| is_record(id));
        records.map(|(name, _)| format!("->{name}")).filter(move |name| name.starts_with(prefix))
    }
}

impl State {
    /// The namespace and name of the function that answers HTTP requests. Of several, the last one
    /// that was defined.
    pub fn http_handler(&self) -> Option<(&str, &str)> {
        let marked = self.defs().filter(|(id, def)| {
            let namespace = self.namespaces.get(&def.namespace);
            namespace.is_some_and(|namespace| namespace.defs.get(&def.name) == Some(id))
                && crate::owned::has_mark(&def.form, "http-handler")
        });
        marked.last().map(|(_, def)| (&*def.namespace, &*def.name))
    }
}

impl Compiler {
    /// Makes a namespace the current one, if there is such a namespace.
    pub fn enter(&mut self, namespace: &str) -> bool {
        let is_known = self.state.has_namespace(namespace);
        if is_known {
            self.namespace = namespace.to_owned();
        }
        is_known
    }

    /// The type of a form's value, without evaluating it.
    pub fn type_of(&mut self, form: &abel_syntax::Form) -> crate::compiler::Result<Option<String>> {
        let saved = self.save();
        let unit = self.eval(form)?;
        // The value may be kept as that of a definition.
        let ty = match (&unit.entry, unit.last.or(unit.defined)) {
            (Some((ty, _)), _) => Some(self.state.show_modes(ty, &unit.entry_modes)),
            (None, Some(id)) => Some(self.state.show_definition(id)),
            (None, None) => None,
        };
        self.restore(saved);
        Ok(ty)
    }
}
