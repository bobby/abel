//! What is written before a form with `^`.
//!
//! `^type` stands for `^{:tag type}` and `^:mark` for `^{:mark true}`, as in Clojure. A form keeps
//! what was written, because macros and quoted source see that. Everything else reads it here.

use abel_syntax::{Diagnostic, Form, Kind, Span};

/// The key that a type has in a map.
const TAG: &str = "tag";
/// The key for what a definition is exported as, which can be a name too.
pub(crate) const EXPORT: &str = "export";

/// The marks that mean something in some place.
const MARKS: &[&str] = &[
    EXPORT,
    "borrow",
    "cyclic",
    "dynamic",
    "http-handler",
    "main",
    "owned",
    "private",
    "take",
    "take-owned",
    "test",
    "trusted",
];
/// Those that only the library can use.
const INTERNAL: &[&str] = &["take-owned", "trusted"];

/// A key with its value, or none if only the key was written.
#[derive(Clone, Copy)]
pub(crate) struct Property<'f> {
    pub(crate) key: &'f Form,
    pub(crate) value: Option<&'f Form>,
}

impl Property<'_> {
    pub(crate) fn is(&self, name: &str) -> bool {
        matches!(&self.key.kind, Kind::Keyword(k) if k.namespace.is_none() && *k.name == *name)
    }

    /// Whether it is a mark that is there: `false` in a map says that it isn't.
    pub(crate) fn is_set(&self) -> bool {
        !matches!(self.value, Some(Form { kind: Kind::Bool(false), .. }))
    }
}

/// All that isn't a type written by itself, in order.
pub(crate) fn properties(form: &Form) -> impl Iterator<Item = Property<'_>> {
    form.meta.iter().flat_map(|meta| {
        let (single, entries) = match &meta.kind {
            Kind::Keyword(_) => (Some(Property { key: meta, value: None }), &[][..]),
            Kind::Map(entries) => (None, &entries[..]),
            _ => (None, &[][..]),
        };
        let entries = entries.chunks(2).map(|e| Property { key: &e[0], value: Some(&e[1]) });
        single.into_iter().chain(entries)
    })
}

/// Where a mark is, if a form has it.
pub(crate) fn find_mark(form: &Form, name: &str) -> Option<Span> {
    properties(form).find(|p| p.is(name) && p.is_set()).map(|p| p.key.span)
}

/// The types that are written before a form. There should be at most one.
pub(crate) fn types(form: &Form) -> impl Iterator<Item = &Form> {
    let own = form.meta.iter().flat_map(|meta| {
        let (single, entries) = match &meta.kind {
            Kind::Map(entries) => (None, &entries[..]),
            _ => (Some(meta), &[][..]),
        };
        let entries = entries.chunks(2).map(|e| Property { key: &e[0], value: Some(&e[1]) });
        single.into_iter().chain(entries.filter(|p| p.is(TAG)).filter_map(|p| p.value))
    });
    own.filter(|form| matches!(form.kind, Kind::Symbol(_) | Kind::List(_)))
}

/// Checks that everything before a form means something.
pub(crate) fn check(form: &Form) -> Result<(), Diagnostic> {
    for property in properties(form) {
        let Property { key, value } = property;
        if property.is(TAG) {
            match value {
                Some(Form { kind: Kind::Symbol(_) | Kind::List(_), .. }) => continue,
                Some(value) => {
                    let label = format!("this is {}", value.describe());
                    return Err(Diagnostic::at(value.span, "`:tag` needs a type", label)
                        .note("such as `^{:tag string}` or `^{:tag (Vec s64)}`"));
                }
                None => {
                    return Err(Diagnostic::at(key.span, "`:tag` needs a type", "")
                        .note("write the type itself, such as `^string`"));
                }
            }
        }
        let Some(mark) = MARKS.iter().find(|mark| property.is(mark)) else {
            let mut diagnostic =
                Diagnostic::at(key.span, format!("`{key}` means nothing before a form"), "");
            if property.is("type") {
                diagnostic = diagnostic.note("did you mean `:tag`?");
            } else {
                let known = MARKS.iter().filter(|mark| !INTERNAL.contains(mark));
                let known: Vec<_> = known.map(|mark| format!("`:{mark}`")).collect();
                diagnostic = diagnostic.note(format!("there are `:tag`, {}", known.join(", ")));
            }
            return Err(diagnostic);
        };
        match value {
            None | Some(Form { kind: Kind::Bool(_), .. }) => {}
            // `export_mark` checks it.
            Some(_) if *mark == EXPORT => {}
            Some(value) => {
                let label = format!("this is {}", value.describe());
                return Err(Diagnostic::at(
                    value.span,
                    format!("`:{mark}` is `true` or `false`"),
                    label,
                ));
            }
        }
    }
    Ok(())
}
