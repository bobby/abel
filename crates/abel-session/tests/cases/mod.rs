//! The forms of `tests/corpus` with their results.

#![allow(dead_code, reason = "not every test uses everything")]

use abel_session::Error;
use abel_syntax::{Form, read_one};

pub struct Case {
    pub source: String,
    pub line: usize,
    pub expected: Option<String>,
}

pub fn parse(text: &str) -> Vec<Case> {
    let mut cases: Vec<Case> = Vec::new();
    let mut offset = 0;
    let file = abel_syntax::Sources::default().add("corpus", text);
    while let Some((form, end)) = read_one(file, text, offset).expect("the corpus can be read") {
        // A form's span leaves out its metadata.
        let start = form.meta.first().map_or(form.span.start, |m| m.span.start - 1) as usize;
        let after = &text[end..];
        let after = after.split_once('\n').map_or("", |(_, rest)| rest);
        let expected = after.lines().next().and_then(|l| l.trim().strip_prefix(";=>"));
        cases.push(Case {
            source: text[start..end].to_owned(),
            line: text[..start].lines().count() + 1,
            expected: expected.map(|e| e.trim().to_owned()),
        });
        offset = end;
    }
    cases
}

pub fn is_definition(case: &Case) -> bool {
    let head = case.source.trim_start_matches('(').split_whitespace().next();
    matches!(
        head,
        Some(
            "ns" | "def"
                | "deflazy"
                | "defn"
                | "defrecord"
                | "defvariant"
                | "defprotocol"
                | "extend"
        )
    )
}

pub fn describe(error: &Error) -> String {
    match error {
        Error::Compile(all) => format!("error: {}", all[0].message),
        Error::Trap(diagnostic) => format!("trap: {}", diagnostic.message),
        Error::Exit(status) => format!("exit: {status}"),
    }
}

pub fn read(sources: &mut abel_syntax::Sources, text: &str) -> Form {
    let file = sources.add("case", text);
    read_one(file, text, 0).unwrap().unwrap().0
}
