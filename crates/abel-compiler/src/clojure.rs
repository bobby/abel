//! Help for people who write what they know from Clojure.

use abel_syntax::{Diagnostic, Form, Kind, Span};

const NAMES: &str = include_str!("clojure.txt");

/// What to say about a name of Clojure that Abel doesn't have.
pub(crate) struct Advice {
    text: &'static str,
    /// Whether it is a macro or a special form, whose arguments mean nothing without it.
    pub is_form: bool,
}

pub(crate) fn advice(name: &str) -> Option<Advice> {
    if name.len() > 1 && (name.starts_with('.') && name != ".." || name.ends_with('.')) {
        // `(.method x)` and `(Class. x)`
        return advice("new");
    }
    let lines = NAMES.lines().filter(|line| !line.is_empty() && !line.starts_with(';'));
    lines.filter_map(|line| line.split_once(": ")).find_map(|(names, text)| {
        let is_form = names.starts_with("! ");
        let mut names = names.trim_start_matches("! ").split(' ');
        names.any(|known| known == name).then_some(Advice { text, is_form })
    })
}

impl Advice {
    pub fn diagnostic(&self, name: &str, span: Span) -> Diagnostic {
        Diagnostic::at(span, format!("Abel has no `{name}`"), "").note(self.text)
    }
}

/// What to say about a form at the top of a file that isn't a definition.
pub(crate) fn top_level(form: &Form) -> Option<Diagnostic> {
    let head = form.list()?.first()?;
    let advice = advice(head.name()?).filter(|advice| advice.is_form)?;
    Some(advice.diagnostic(head.name()?, head.span))
}

/// What to say about a clause of `ns` other than `:require`.
pub(crate) fn clause(form: &Form) -> Diagnostic {
    let diagnostic = Diagnostic::at(form.span, "expected `(:require ...)`", "");
    let name = match form.list().and_then(|items| items.first()).map(|first| &first.kind) {
        Some(Kind::Keyword(name)) => &*name.name,
        _ => return diagnostic,
    };
    match name {
        "use" => {
            diagnostic.note("write `(:require [name :refer [a b]])`, with each name that is used")
        }
        "import" => diagnostic.note(
            "write `(:require [\"package:name/interface\" :as name])` for an interface in WIT",
        ),
        "refer-clojure" => diagnostic.note("a definition can have the name of one in the library"),
        "gen-class" => diagnostic.note("`^:export` marks what other components can use"),
        _ => diagnostic,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Compiler, NoLoader, NoWit};
    use abel_syntax::Symbol;
    use std::collections::HashSet;

    /// The file has the public names of `clojure.core` in Clojure 1.12, and the special forms.
    #[test]
    fn each_name_of_clojure_is_there_or_has_advice() {
        let compiler = Compiler::new(Box::new(NoLoader), Box::new(NoWit));
        for name in include_str!("../../../tests/clojure-core.txt").split_whitespace() {
            // These aren't used by themselves.
            let is_known = ["&", "clojure.core/import*", "unquote", "unquote-splicing"]
                .contains(&name)
                || compiler.state().describe("user", &Symbol::plain(name)).is_some();
            assert_ne!(is_known, advice(name).is_some(), "{name}");
        }
    }

    #[test]
    fn each_name_has_one_line() {
        let mut seen = HashSet::new();
        for line in NAMES.lines().filter(|line| !line.is_empty() && !line.starts_with(';')) {
            let (names, text) = line.split_once(": ").expect("a line has names and advice");
            assert!(!text.ends_with('.'), "{line}");
            for name in names.trim_start_matches("! ").split(' ') {
                assert!(!name.is_empty() && seen.insert(name), "{name}: {line}");
            }
        }
    }
}
