//! What names refer to, and what to say if that is nothing.

use super::*;
use crate::clojure::{Advice, advice};

pub(super) enum Found {
    Local(LocalId),
    Lambda(usize),
    Def(DefId),
    Builtin(Builtin),
    Make(Maker),
}

/// Explains a name that syntax quote qualified where a new name is needed.
pub(crate) fn qualified_name(form: &Form, diagnostic: Diagnostic) -> Diagnostic {
    let Some(Symbol { namespace: Some(_), name }) = form.symbol() else { return diagnostic };
    diagnostic.note(format!(
        "`{form}` can't be a new name; in a syntax quote, write `{name}#` or `~'{name}`"
    ))
}

/// How messages name what a symbol stands for.
pub(super) fn shown(form: &Form) -> String {
    form.symbol().and_then(core_name).map_or_else(|| form.to_string(), str::to_owned)
}

pub fn unknown_field(ty: &str, fields: &[Field], name: &str, span: Span) -> Diagnostic {
    let similar = fields.iter().map(|f| (distance(name, &f.name), &f.name)).min();
    let diagnostic = Diagnostic::at(span, format!("`{ty}` has no field `:{name}`"), "");
    match similar {
        Some((distance, similar)) if distance <= name.len().div_ceil(3) => {
            diagnostic.note(format!("did you mean `:{similar}`?"))
        }
        _ => {
            let names: Vec<_> = fields.iter().map(|f| format!("`:{}`", f.name)).collect();
            diagnostic.note(format!("its fields are {}", names.join(", ")))
        }
    }
}

pub fn count(n: usize, what: &str) -> String {
    format!("{n} {what}{}", if n == 1 { "" } else { "s" })
}

pub fn arity_error(span: Span, name: &str, expected: usize, found: usize) -> Diagnostic {
    let expected = count(expected, "argument");
    Diagnostic::at(span, format!("`{name}` needs {expected}, found {found}"), "")
}

/// Levenshtein distance.
pub(super) fn distance(a: &str, b: &str) -> usize {
    let b: Vec<char> = b.chars().collect();
    let mut row: Vec<usize> = (0..=b.len()).collect();
    for (i, ca) in a.chars().enumerate() {
        let mut diagonal = row[0];
        row[0] = i + 1;
        for (j, cb) in b.iter().enumerate() {
            let substitute = diagonal + (ca != *cb) as usize;
            diagonal = row[j + 1];
            row[j + 1] = substitute.min(row[j] + 1).min(diagonal + 1);
        }
    }
    row[b.len()]
}

impl<'a> Resolver<'a> {
    pub(super) fn lookup(&self, form: &Form) -> Result<Found, Diagnostic> {
        let symbol = form.symbol().unwrap();
        if let Some(name) = form.name() {
            if let Some((_, binding)) = self.scope.iter().rev().find(|(n, _)| n == name) {
                let bound = match binding {
                    Binding::Local(local) => Some(&self.locals[local.0 as usize].span),
                    Binding::Lambda(index) => self.named.get(&(*index, name.to_owned())),
                };
                if let Some(bound) = bound {
                    self.state.watch.local(form.span, *bound, name);
                }
                return Ok(match binding {
                    Binding::Local(local) => Found::Local(*local),
                    Binding::Lambda(index) => Found::Lambda(*index),
                });
            }
            if SPECIAL.contains(&name) {
                return Err(Diagnostic::at(
                    form.span,
                    format!("`{name}` must come first in a list"),
                    "",
                ));
            }
        }
        let own = |name: &str| internal(name).filter(|_| self.ns == CORE || is_bundled(self.ns));
        let built_in = |name: &str| {
            builtin(name).or_else(|| own(name)).map(|builtin| match builtin {
                Builtin::Make(maker) => Found::Make(maker),
                builtin => Found::Builtin(builtin),
            })
        };
        if symbol.namespace.as_deref() == Some(CORE)
            && let Some(found) = built_in(&symbol.name)
        {
            return Ok(found);
        }
        let is_seen = |id: &DefId| !self.state.is_internal(*id, self.ns);
        if let Some(id) = self.state.lookup(self.names(), symbol, form.span)?.filter(is_seen) {
            return Ok(Found::Def(id));
        }
        if let Some((id, case)) = self.state.lookup_case(self.names(), symbol, form.span)?
            && is_seen(&id)
        {
            return Ok(Found::Make(Maker::Case(id, case)));
        }
        let name = &*symbol.name;
        if let Some(record) = name.strip_prefix("->").filter(|n| !n.is_empty()) {
            let symbol = Symbol { namespace: symbol.namespace.clone(), name: record.into() };
            if let Some(id) = self.state.lookup(self.names(), &symbol, form.span)?
                && self.is_record(id)
            {
                return Ok(Found::Make(Maker::Case(id, 0)));
            }
        }
        if symbol.namespace.is_none() {
            if let Some(found) = built_in(name) {
                return Ok(found);
            }
            if let Some(id) = self.state.library_def(name) {
                self.state.note_def(form.span, name, id);
                return Ok(Found::Def(id));
            }
            if let Some((id, case)) = self.state.library_case(name) {
                self.state.note_case(form.span, name, id);
                return Ok(Found::Make(Maker::Case(id, case)));
            }
            if let Some(id) = self.state.library_record(name) {
                self.state.note_def(form.span, name.trim_start_matches("->"), id);
                return Ok(Found::Make(Maker::Case(id, 0)));
            }
        }
        if let Some(reason) = self.state.lookup_unsupported(self.names(), symbol, form.span) {
            let message = format!("`{symbol}` can't be used: {reason}");
            return Err(Diagnostic::at(form.span, message, ""));
        }
        let mut diagnostic = Diagnostic::at(form.span, format!("unknown name `{symbol}`"), "");
        if name == "nil" {
            diagnostic = Diagnostic::at(form.span, "Abel has no `nil`", "")
                .note("a function with nothing to return ends with `unit`");
        } else if name == "type" {
            diagnostic = diagnostic.note("`(type form)` shows a type, but only at the prompt");
        } else if self.together.iter().any(|other| other == name) {
            diagnostic = diagnostic
                .note("`par` evaluates its values at the same time, so they can't use each other")
                .note("use `let` for what one needs from another");
        } else if let Some(advice) = self.advice(form) {
            return Err(advice.diagnostic(name, form.span));
        } else if let Some(similar) = self.similar(symbol.namespace.as_deref(), name) {
            diagnostic = diagnostic.note(format!("did you mean `{similar}`?"));
        }
        Err(diagnostic)
    }

    /// What to say about a name that Clojure has.
    pub(super) fn advice(&self, form: &Form) -> Option<Advice> {
        let symbol = form.symbol()?;
        let is_clojure = symbol.namespace.as_deref().is_none_or(|n| n == "clojure.core");
        // In a syntax quote, the name got the namespace of the macro.
        let is_own = symbol.namespace.as_deref() == Some(self.ns);
        advice(&symbol.name).filter(|_| is_clojure || is_own)
    }

    /// The closest known name, if one is close.
    pub(super) fn similar(&self, namespace: Option<&str>, name: &str) -> Option<String> {
        let mut names = self.state.visible_names(self.ns, namespace);
        if namespace.is_none() {
            names.extend(self.scope.iter().map(|(n, _)| n.clone()));
            names.extend(SPECIAL.iter().map(|n| n.to_string()));
            names.extend(crate::op::BUILTINS.iter().map(|(n, _)| n.to_string()));
        }
        // A short name is close to many others, which mislead.
        let limit = match name.chars().count() {
            0..3 => 0,
            3..6 => 1,
            6..9 => 2,
            _ => 3,
        };
        names.into_iter().map(|n| (distance(name, &n), n)).filter(|(d, _)| *d <= limit).min().map(
            |(_, n)| match namespace {
                Some(alias) => format!("{alias}/{n}"),
                None => n,
            },
        )
    }

    pub(super) fn lookup_name(&self, name: &str, form: &Form) -> Result<Found, Diagnostic> {
        let symbol = Symbol { namespace: None, name: name.into() };
        self.lookup(&Form::new(Kind::Symbol(symbol), form.span))
    }
}
