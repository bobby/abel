//! Checks that the patterns of a `match` cover every value and are all reachable.

use crate::ir::Pattern;
use crate::layout::Layouts;
use crate::types::{Con, Prim, Type};
use abel_syntax::{Diagnostic, Span};

struct Check<'a> {
    layouts: Layouts<'a>,
}

pub fn check(
    layouts: Layouts,
    ty: &Type,
    patterns: &[(Pattern, Span)],
    is_let: bool,
    span: Span,
) -> Vec<Diagnostic> {
    let check = Check { layouts };
    let mut rows: Vec<Vec<Pattern>> = Vec::new();
    let mut diagnostics = Vec::new();
    let types = [ty.clone()];
    for (pattern, pattern_span) in patterns {
        let row = vec![pattern.clone()];
        if !check.is_useful(&rows, &row, &types) {
            let diagnostic = Diagnostic::at(*pattern_span, "this case can't be reached", "")
                .note("the cases before it cover every value it matches");
            diagnostics.push(diagnostic);
        }
        rows.push(row);
    }
    let missing = check.missing(&rows, &types);
    if let Some(missing) = missing.as_ref().filter(|_| is_let) {
        let message = format!("this pattern doesn't match `{}`", missing[0]);
        let note = "use `match` or `if-let`, which can say what happens then";
        diagnostics.push(Diagnostic::at(patterns[0].1, message, "").note(note));
    } else if let Some(missing) = missing {
        let message = format!("this `match` doesn't cover `{}`", missing[0]);
        let note = "add a case for it, or `_` for everything else";
        diagnostics.push(Diagnostic::at(span, message, "").note(note));
    }
    diagnostics
}

/// The fields' patterns if a value of the given case can match the first pattern.
fn specialize(row: &[Pattern], case: usize, fields: usize) -> Option<Vec<Pattern>> {
    let mut result = vec![Pattern::Any; fields];
    match &row[0] {
        Pattern::Any => {}
        Pattern::Bool(value) if *value as usize == case => {}
        Pattern::Case(own, tests) if *own == case => {
            for (index, pattern) in tests {
                result[*index] = pattern.clone();
            }
        }
        _ => return None,
    }
    result.extend_from_slice(&row[1..]);
    Some(result)
}

/// The rows that match a value none of the first patterns name.
fn default(rows: &[Vec<Pattern>]) -> Vec<Vec<Pattern>> {
    let any = |row: &&Vec<Pattern>| matches!(row[0], Pattern::Any);
    rows.iter().filter(any).map(|row| row[1..].to_vec()).collect()
}

fn is_same_literal(a: &Pattern, b: &Pattern) -> bool {
    match (a, b) {
        (Pattern::Int(a), Pattern::Int(b)) => a == b,
        (Pattern::Char(a), Pattern::Char(b)) => a == b,
        (Pattern::String(a), Pattern::String(b)) => a == b,
        _ => false,
    }
}

impl Check<'_> {
    /// The field types of each case, or `None` if the type has too many values to list.
    fn cases(&self, ty: &Type) -> Option<Vec<Vec<Type>>> {
        if *ty == Type::Prim(Prim::Bool) {
            return Some(vec![vec![], vec![]]);
        }
        let cases = self.layouts.cases(ty)?.cases;
        Some(cases.into_iter().map(|case| case.into_iter().map(|slot| slot.ty).collect()).collect())
    }

    /// Whether every case appears among the first patterns.
    fn is_complete(&self, rows: &[Vec<Pattern>], count: usize) -> bool {
        (0..count).all(|case| {
            rows.iter().any(|row| match &row[0] {
                Pattern::Case(own, _) => *own == case,
                Pattern::Bool(value) => *value as usize == case,
                _ => false,
            })
        })
    }

    /// Values that no row matches, written as patterns.
    fn missing(&self, rows: &[Vec<Pattern>], types: &[Type]) -> Option<Vec<String>> {
        let Some((first, rest)) = types.split_first() else {
            return rows.is_empty().then(Vec::new);
        };
        let cases = self.cases(first);
        let named = rows.iter().any(|row| !matches!(row[0], Pattern::Any));
        let Some(cases) = cases.filter(|_| named) else {
            let mut missing = self.missing(&default(rows), rest)?;
            missing.insert(0, "_".into());
            return Some(missing);
        };
        for (case, fields) in cases.iter().enumerate() {
            let rows: Vec<_> =
                rows.iter().filter_map(|row| specialize(row, case, fields.len())).collect();
            let types: Vec<_> = fields.iter().chain(rest).cloned().collect();
            if let Some(mut missing) = self.missing(&rows, &types) {
                let rest = missing.split_off(fields.len());
                let value = match first {
                    Type::Con(con, _) => {
                        let name = self.layouts.state.case_name(con, case);
                        match con {
                            _ if self.layouts.state.is_library_type(first, "Keyword") => "_".into(),
                            // Named fields are clearer, and only some matter.
                            Con::Named(_) if name.starts_with("->") => {
                                let fields = self.layouts.state.record(first).unwrap();
                                let shown: Vec<_> = (fields.iter().zip(&missing))
                                    .filter(|(_, value)| *value != "_")
                                    .map(|(field, value)| format!(":{} {value}", field.name))
                                    .collect();
                                format!("{{{}}}", shown.join(" "))
                            }
                            _ => {
                                missing.insert(0, name);
                                format!("({})", missing.join(" "))
                            }
                        }
                    }
                    _ => (case == 1).to_string(),
                };
                return Some([value].into_iter().chain(rest).collect());
            }
        }
        None
    }

    /// Whether `new` matches a value that no row does.
    fn is_useful(&self, rows: &[Vec<Pattern>], new: &[Pattern], types: &[Type]) -> bool {
        let Some((first, rest)) = types.split_first() else { return rows.is_empty() };
        let special = |case: usize, fields: &[Type]| {
            let rows: Vec<_> =
                rows.iter().filter_map(|row| specialize(row, case, fields.len())).collect();
            let types: Vec<_> = fields.iter().chain(rest).cloned().collect();
            let new = specialize(new, case, fields.len()).unwrap();
            self.is_useful(&rows, &new, &types)
        };
        let cases = self.cases(first);
        match (&new[0], cases) {
            (Pattern::Any, Some(cases)) if self.is_complete(rows, cases.len()) => {
                cases.iter().enumerate().any(|(case, fields)| special(case, fields))
            }
            (Pattern::Any, _) => self.is_useful(&default(rows), &new[1..], rest),
            (Pattern::Case(case, _), Some(cases)) => special(*case, &cases[*case]),
            (Pattern::Bool(value), Some(_)) => special(*value as usize, &[]),
            (literal, _) => {
                let matching: Vec<_> = (rows.iter())
                    .filter(|r| matches!(r[0], Pattern::Any) || is_same_literal(&r[0], literal))
                    .map(|row| row[1..].to_vec())
                    .collect();
                self.is_useful(&matching, &new[1..], rest)
            }
        }
    }
}
