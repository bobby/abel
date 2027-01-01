//! Finds code that compiles but is likely a mistake, or that has a simpler form.

use crate::Analysis;
use abel_compiler::Target;
use abel_syntax::{Diagnostic, FileId, Form, Kind, Span, Token, read_all, tokens};
use std::collections::{BTreeMap, BTreeSet, HashSet};

/// The names of all rules, with what each finds.
pub const RULES: &[(&str, &str)] = &[
    ("unused-local", "a local name that nothing uses"),
    ("unused-private", "a private definition that nothing uses"),
    ("unused-require", "a required namespace that nothing uses"),
    ("unused-refer", "a name in `:refer` that nothing uses"),
    ("unused-value", "an expression that does nothing and whose value is lost"),
    ("constant-condition", "a condition that is written as `true` or `false`"),
    ("same-branches", "an `if` that does the same in both cases"),
    ("repeated-condition", "a condition that `cond` has tested before"),
    ("simpler-if", "an `if` that has a simpler form"),
    ("simpler-comparison", "a comparison that has a simpler form"),
    ("needless-do", "a `do` that changes nothing"),
    ("needless-let", "a `let` without names"),
    ("needless-allow", "a `lint: allow` comment that turns nothing off"),
];

/// A change of the source.
#[derive(Clone, Debug, PartialEq)]
pub struct Fix {
    pub title: String,
    /// The text that replaces each span. They don't overlap.
    pub edits: Vec<(Span, String)>,
    /// Whether nobody needs to look at it: what the code does stays the same, and it was no sign
    /// of another mistake.
    pub is_automatic: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Finding {
    pub rule: &'static str,
    pub span: Span,
    pub message: String,
    pub fix: Option<Fix>,
}

impl Finding {
    pub fn diagnostic(&self) -> Diagnostic {
        let help = self.fix.as_ref().filter(|fix| fix.is_automatic);
        let diagnostic = Diagnostic::at(self.span, &*self.message, "").warning();
        let diagnostic = match help {
            Some(_) => diagnostic.note("`abel lint --fix` can change this"),
            None => diagnostic,
        };
        diagnostic.note(format!("the rule is `{}`", self.rule))
    }
}

/// Checks the own files of a project that has no errors.
pub fn lint(analysis: &Analysis) -> Vec<Finding> {
    let own = analysis.own.iter().filter_map(|path| analysis.files.get(path));
    let used = Used::new(analysis);
    own.flat_map(|file| lint_file(analysis, &used, *file)).collect()
}

/// Checks one file. What it has depends on how the others use it.
pub fn lint_file(analysis: &Analysis, used: &Used, file: FileId) -> Vec<Finding> {
    let text = analysis.sources.text(file);
    let Ok(forms) = read_all(file, &text) else { return Vec::new() };
    let mut linter = Linter {
        analysis,
        text: &text,
        file,
        findings: Vec::new(),
        dropped: Vec::new(),
        fixed: HashSet::new(),
    };
    for form in &forms {
        linter.definition(form);
    }
    linter.unused(used, &forms);
    let mut findings = linter.findings;
    findings.sort_by_key(|finding| (finding.span, finding.rule));
    findings.dedup();
    allow(findings, &text, file, &forms)
}

/// What a project uses somewhere.
pub struct Used {
    targets: HashSet<Target>,
    /// Definitions, with where each is used.
    places: BTreeMap<(String, String), Vec<Span>>,
}

impl Used {
    pub fn new(analysis: &Analysis) -> Self {
        let uses = &analysis.uses;
        let (mut targets, mut places) = (HashSet::new(), BTreeMap::<_, Vec<_>>::new());
        for (span, all) in uses.names.iter().chain(&uses.hidden) {
            for target in all {
                match target {
                    Target::Def { namespace, name }
                    | Target::Case { namespace, variant: name, .. } => {
                        places.entry((namespace.clone(), name.clone())).or_default().push(*span);
                    }
                    _ => {}
                }
                targets.insert(target.clone());
            }
        }
        Self { targets, places }
    }
}

struct Linter<'a> {
    analysis: &'a Analysis,
    text: &'a str,
    file: FileId,
    findings: Vec<Finding>,
    /// The names in code that a macro may have dropped, with the definition around each.
    dropped: Vec<(Span, String)>,
    /// Names that a function must have because something else decides its parameters.
    fixed: HashSet<Span>,
}

/// Forms with a body, and where that starts.
fn body_start(head: &str, items: &[Form]) -> Option<usize> {
    let after_params = |from: usize| {
        let is_vector = |form: &Form| matches!(form.kind, Kind::Vector(_));
        items.iter().skip(from).position(is_vector).map(|at| from + at + 1)
    };
    match head {
        "do" => Some(1),
        "let" | "loop" | "when" | "when-not" | "when-let" | "doseq" | "dotimes" | "while"
        | "binding" | "par" | "with-redefs" | "testing" | "deftest" => Some(2),
        "fn" => after_params(1).filter(|at| *at <= 3),
        "defn" => after_params(2),
        _ => None,
    }
}

/// Macros that put each form into the next one, so that what is written isn't complete.
const THREADS: &[&str] = &["->", "->>", "some->", "some->>", "cond->", "cond->>", "doto"];

const COMPARISONS: &[&str] = &["=", "not=", "<", ">", "<=", ">=", "not"];

impl<'a> Linter<'a> {
    fn report(
        &mut self,
        rule: &'static str,
        span: Span,
        message: impl Into<String>,
        fix: Option<Fix>,
    ) {
        self.findings.push(Finding { rule, span, message: message.into(), fix });
    }

    fn snippet(&self, span: Span) -> &'a str {
        &self.text[span.start as usize..span.end as usize]
    }

    fn span(&self, start: u32, end: u32) -> Span {
        Span { file: self.file, start, end }
    }

    /// An automatic fix, unless it would remove a comment.
    fn fix(&self, title: impl Into<String>, edits: Vec<(Span, String)>) -> Option<Fix> {
        let has_comment = |(span, _): &(Span, String)| {
            tokens(self.snippet(*span)).any(|token| matches!(token, Token::Comment(_)))
        };
        let is_lossy = edits.iter().any(has_comment);
        (!is_lossy).then(|| Fix { title: title.into(), edits, is_automatic: true })
    }

    /// What the name that a form starts with stands for, if that is part of Abel.
    fn head<'f>(&self, form: &'f Form) -> Option<&'f str> {
        let symbol = form.list()?.first()?;
        let is_other = |target: &Target| match target {
            Target::Def { namespace, .. } | Target::Case { namespace, .. } => {
                !namespace.starts_with("abel.")
            }
            Target::Local(_) => true,
            Target::Namespace(_) => false,
        };
        let targets = self.analysis.uses.names.get(&symbol.span);
        match targets.is_some_and(|targets| targets.iter().any(is_other)) {
            true => None,
            // `test/is` is `is`.
            false => symbol.symbol().map(|symbol| &*symbol.name),
        }
    }

    /// Whether a form uses a macro that isn't Abel's. What it contains may not be code.
    fn is_foreign(&self, form: &Form) -> bool {
        let Some(head) = form.list().and_then(|items| items.first()) else { return false };
        let is_macro = |target: &Target| match target {
            Target::Def { namespace, name } if !namespace.starts_with("abel.") => {
                let state = &self.analysis.state;
                state.find(namespace, name).is_some_and(|id| state.def(id).is_macro())
            }
            _ => false,
        };
        self.analysis.uses.names.get(&head.span).is_some_and(|all| all.iter().any(is_macro))
    }

    fn definition(&mut self, form: &Form) {
        let Some(items) = form.list() else { return };
        if self.is_foreign(form) {
            return self.note_dropped(form);
        }
        // What is in front of the methods.
        let methods = match self.head(form) {
            Some("extend") => 3,
            Some("defrecord") => 3,
            Some("defvariant") => 2,
            Some("ns" | "defprotocol") => return,
            _ => {
                let is_fixed = items.get(1).is_some_and(|name| {
                    let marks = name.meta.iter().map(Form::to_string);
                    let marks = marks.collect::<Vec<_>>().join(" ");
                    [":export", ":main", ":http-handler"].iter().any(|mark| marks.contains(mark))
                });
                if is_fixed {
                    self.fix_params(items);
                }
                return self.expression(form);
            }
        };
        for method in items.iter().skip(methods) {
            let Some(parts) = method.list() else { continue };
            if let [_, Form { kind: Kind::Vector(_), .. }, body @ ..] = parts
                && !body.is_empty()
            {
                self.fix_params(parts);
                self.body(body);
                body.iter().for_each(|form| self.expression(form));
            }
        }
    }

    /// Notes that the parameters of a function can't be chosen.
    fn fix_params(&mut self, items: &[Form]) {
        let params = items.iter().find_map(|form| match &form.kind {
            Kind::Vector(params) => Some(params),
            _ => None,
        });
        self.fixed.extend(params.into_iter().flatten().map(|param| param.span));
    }

    /// Notes the names in the arguments of a macro that don't stand for anything.
    fn note_dropped(&mut self, form: &Form) {
        if let Some(symbol) = form.symbol()
            && !self.analysis.uses.names.contains_key(&form.span)
        {
            self.dropped.push((form.span, symbol.to_string()));
        }
        let (Kind::List(items) | Kind::Vector(items) | Kind::Map(items) | Kind::Set(items)) =
            &form.kind
        else {
            return;
        };
        items.iter().for_each(|item| self.note_dropped(item));
    }

    fn expression(&mut self, form: &Form) {
        let items = match &form.kind {
            Kind::List(items) => items,
            Kind::Vector(items) | Kind::Map(items) | Kind::Set(items) => {
                return items.iter().for_each(|item| self.expression(item));
            }
            _ => return,
        };
        if self.is_foreign(form)
            || matches!(self.head(form), Some("quote" | "syntax-quote" | "comment"))
        {
            return self.note_dropped(form);
        }
        let head = self.head(form).unwrap_or("");
        self.simplify(form, head, items);
        if let Some(start) = body_start(head, items)
            && let Some(body) = items.get(start..)
        {
            self.body(body);
        }
        for (i, item) in items.iter().enumerate() {
            let is_data = match head {
                "match" | "case" => i >= 2 && i % 2 == 0 && i + 1 < items.len(),
                "defmacro" | "defn" | "fn" => matches!(item.kind, Kind::Vector(_)) && i <= 3,
                _ => false,
            };
            if is_data {
                continue;
            }
            match THREADS.contains(&head) && i >= 2 && item.list().is_some() {
                true => item.list().unwrap().iter().for_each(|part| self.expression(part)),
                false => self.expression(item),
            }
        }
    }

    /// Checks forms of which the last one is the result.
    fn body(&mut self, body: &[Form]) {
        let Some((_, before)) = body.split_last() else { return };
        for form in before {
            let head = self.head(form).unwrap_or("");
            let is_idle = match &form.kind {
                Kind::List(_) => head == "fn" || COMPARISONS.contains(&head),
                Kind::Vector(_) | Kind::Map(_) | Kind::Set(_) => false,
                _ => true,
            };
            if is_idle {
                self.report(
                    "unused-value",
                    form.span,
                    "this does nothing, and its value is lost",
                    None,
                );
            }
        }
        let is_defer =
            |form: &Form| form.list().and_then(|items| items.first()?.name()) == Some("defer");
        for form in body {
            let Some([first, parts @ ..]) = form.list() else { continue };
            // What `defer` runs at the end of the `do` would run later without that. One with a
            // single form is reported anyway.
            if self.head(form) != Some("do") || parts.len() < 2 || parts.iter().any(is_defer) {
                continue;
            }
            self.needless_do(form, first, parts);
        }
    }

    fn needless_do(&mut self, form: &Form, first: &Form, parts: &[Form]) {
        if !form.meta.is_empty() {
            return;
        }
        let fix = self.fix(
            "Remove the `do`",
            vec![
                (self.span(form.span.start, self.after_space(first.span.end)), String::new()),
                (self.span(parts[parts.len() - 1].span.end, form.span.end), String::new()),
            ],
        );
        self.report("needless-do", first.span, "this `do` changes nothing", fix);
    }

    /// Skips space, but no comments.
    fn after_space(&self, at: u32) -> u32 {
        let rest = &self.text[at as usize..];
        at + (rest.len() - rest.trim_start().len()) as u32
    }

    /// Finds forms that can be written in a simpler way.
    fn simplify(&mut self, form: &Form, head: &str, items: &[Form]) {
        let is = |form: &Form, name: &str| form.name() == Some(name) && form.meta.is_empty();
        let bool_of = |form: &Form| match form.kind {
            Kind::Bool(value) if form.meta.is_empty() => Some(value),
            _ => None,
        };
        let whole = form.span;
        let start = items[0].span;
        match (head, &items[1..]) {
            ("do", [only]) if form.meta.is_empty() => {
                let is_defer = only.list().and_then(|items| items.first()?.name()) == Some("defer");
                if !is_defer {
                    self.needless_do(form, &items[0], std::slice::from_ref(only));
                }
            }
            ("let", [Form { kind: Kind::Vector(names), .. }, rest @ ..]) if names.is_empty() => {
                let fix = match rest {
                    [] => None,
                    // `do` keeps several forms together.
                    _ => self.fix(
                        "Replace it with `do`",
                        vec![(self.span(start.start, items[1].span.end), "do".into())],
                    ),
                };
                self.report("needless-let", start, "this `let` has no names", fix);
            }
            ("if", [condition, then, other]) => {
                if bool_of(condition).is_some() {
                    self.constant(condition);
                }
                let keep = |this: &Self, span: Span, before: &str, after: &str, title: &str| {
                    let edits = vec![
                        (this.span(whole.start, span.start), before.to_owned()),
                        (this.span(span.end, whole.end), after.to_owned()),
                    ];
                    this.fix(title, edits)
                };
                if then == other {
                    return self.report(
                        "same-branches",
                        start,
                        "both branches of this `if` are the same",
                        None,
                    );
                }
                let text = "this `if` has a simpler form";
                match (bool_of(then), bool_of(other)) {
                    (Some(true), Some(false)) => {
                        let fix = keep(self, full(condition), "", "", "Use the condition itself");
                        return self.report("simpler-if", start, text, fix);
                    }
                    (Some(false), Some(true)) => {
                        let fix = keep(self, full(condition), "(not ", ")", "Use `not`");
                        return self.report("simpler-if", start, text, fix);
                    }
                    _ => {}
                }
                if is(other, "unit") {
                    let end = self.span(then.span.end, other.span.end);
                    let edits = vec![(start, "when".into()), (end, String::new())];
                    let fix = self.fix("Use `when`", edits);
                    self.report("simpler-if", start, "`when` says this without `unit`", fix);
                } else if is(then, "unit") {
                    let end = self.span(then.span.start, full(other).start);
                    let edits = vec![(start, "when-not".into()), (end, String::new())];
                    let fix = self.fix("Use `when-not`", edits);
                    self.report("simpler-if", start, "`when-not` says this without `unit`", fix);
                }
            }
            ("when" | "when-not" | "if-not", [condition, ..]) if bool_of(condition).is_some() => {
                self.constant(condition);
            }
            ("cond", clauses) => {
                let mut seen: Vec<&Form> = Vec::new();
                for condition in clauses.iter().step_by(2) {
                    if bool_of(condition).is_some() {
                        self.constant(condition);
                    } else if seen.contains(&condition) {
                        let text = "an earlier condition is the same, so this is never reached";
                        self.report("repeated-condition", condition.span, text, None);
                    } else if self.is_pure(condition) {
                        seen.push(condition);
                    }
                }
            }
            ("not", [inner]) if inner.meta.is_empty() => {
                let Some([operator, args @ ..]) = inner.list() else { return };
                let opposite = match self.head(inner) {
                    Some("=") => "not=",
                    Some("not=") => "=",
                    Some("not") if args.len() == 1 => {
                        let edits = vec![
                            (self.span(whole.start, full(&args[0]).start), String::new()),
                            (self.span(args[0].span.end, whole.end), String::new()),
                        ];
                        let fix = self.fix("Remove both", edits);
                        let text = "two `not` change nothing";
                        return self.report("simpler-comparison", start, text, fix);
                    }
                    _ => return,
                };
                let edits = vec![
                    (self.span(whole.start, operator.span.end), format!("({opposite}")),
                    (self.span(inner.span.end, whole.end), String::new()),
                ];
                let fix = self.fix(format!("Use `{opposite}`"), edits);
                let text = format!("`{opposite}` says this in one step");
                self.report("simpler-comparison", start, text, fix);
            }
            _ => {}
        }
    }

    fn constant(&mut self, condition: &Form) {
        let text = format!("this condition is always {condition}");
        self.report("constant-condition", condition.span, text, None);
    }

    /// Whether a condition gives the same again. Calls of functions may not.
    fn is_pure(&self, form: &Form) -> bool {
        match &form.kind {
            Kind::List(items) => {
                let is_known = match &items[..] {
                    [Form { kind: Kind::Keyword(_), .. }, ..] => true,
                    _ => self.head(form).is_some_and(|head| {
                        COMPARISONS.contains(&head) || matches!(head, "and" | "or")
                    }),
                };
                is_known && items[1..].iter().all(|item| self.is_pure(item))
            }
            Kind::Vector(items) | Kind::Map(items) | Kind::Set(items) => {
                items.iter().all(|item| self.is_pure(item))
            }
            _ => true,
        }
    }

    /// Finds what nothing uses.
    fn unused(&mut self, used: &Used, forms: &[Form]) {
        let uses = &self.analysis.uses;
        let is_here = |span: &Span| span.file == self.file;
        let around = |span: Span| forms.iter().find(|form| contains(form.span, span));
        let foreign: Vec<_> = (uses.expansions.iter().filter(|span| is_here(span)))
            .filter(|span| forms.iter().any(|form| self.is_foreign_at(form, **span)))
            .collect();
        let mut found = Vec::new();
        for (span, local) in uses.locals.iter().filter(|(span, _)| is_here(span)) {
            let name = &local.name;
            let is_dropped = || {
                let form = around(*span);
                self.dropped.iter().any(|(place, text)| {
                    text == name && form.is_some_and(|form| contains(form.span, *place))
                })
            };
            if name.starts_with('_')
                || self.fixed.contains(span)
                || used.targets.contains(&Target::Local(*span))
                || foreign.iter().any(|all| contains(**all, *span))
                || is_dropped()
            {
                continue;
            }
            let edits = vec![(self.span(span.start, span.start), "_".into())];
            let title = format!("Rename it to `_{name}`");
            // That nothing uses it is often the sign of a mistake, so somebody should look.
            let fix = Some(Fix { title, edits, is_automatic: false });
            found.push(("unused-local", *span, format!("nothing uses `{name}`"), fix));
        }
        let state = &self.analysis.state;
        let needed: HashSet<_> = (state.defs())
            .flat_map(|(id, _)| state.dependencies(id).filter(move |other| *other != id))
            .collect();
        for (id, def) in state.defs() {
            let (name, whole) = (&def.name, def.whole());
            if !is_here(&def.span) || !def.is_private() || !def.is_written() || def.is_test {
                continue;
            }
            let places = used.places.get(&(def.namespace.clone(), name.clone()));
            let is_used = def.export.is_some()
                || needed.contains(&id)
                || places.into_iter().flatten().any(|place| !contains(whole, *place))
                || self
                    .dropped
                    .iter()
                    .any(|(place, text)| text == name && !contains(whole, *place));
            if !is_used {
                found.push(("unused-private", def.span, format!("nothing uses `{name}`"), None));
            }
        }
        for (rule, span, message, fix) in found {
            self.report(rule, span, message, fix);
        }
        if let Some(form) = forms.first().filter(|form| self.head(form) == Some("ns")) {
            self.requires(form);
        }
    }

    /// Whether a form with this span uses a macro that isn't Abel's.
    fn is_foreign_at(&self, form: &Form, span: Span) -> bool {
        if form.span == span {
            return self.is_foreign(form);
        }
        let items = match &form.kind {
            Kind::List(items) | Kind::Vector(items) | Kind::Map(items) | Kind::Set(items) => items,
            _ => return false,
        };
        contains(form.span, span) && items.iter().any(|item| self.is_foreign_at(item, span))
    }

    fn requires(&mut self, form: &Form) {
        let items = form.list().unwrap();
        let Some(namespace) = items.get(1).and_then(Form::name) else { return };
        let state = &self.analysis.state;
        // What the rest of the file uses.
        let mut used = HashSet::new();
        for (_, all) in self
            .analysis
            .uses
            .names
            .iter()
            .filter(|(s, _)| s.file == self.file && s.start >= form.span.end)
        {
            used.extend(all);
        }
        for clause in &items[2..] {
            let Some([_, specs @ ..]) = clause.list() else { continue };
            let mut unused = Vec::new();
            for spec in specs {
                let (target, options) = match &spec.kind {
                    Kind::Vector(items) if !items.is_empty() => (&items[0], &items[1..]),
                    _ => (spec, &[][..]),
                };
                let option = |name: &str| {
                    let mut pairs = options.as_chunks::<2>().0.iter();
                    pairs.find(|pair| pair[0].to_string() == name).map(|pair| &pair[1])
                };
                // An interface can only be found by the alias or what it refers to.
                let alias = option(":as").map(Form::to_string);
                let known = alias.as_deref().or(target.name());
                let full = known.and_then(|alias| state.alias(namespace, alias)).map(str::to_owned);
                let names = match option(":refer") {
                    Some(Form { kind: Kind::Vector(names), .. }) => &names[..],
                    _ => &[],
                };
                let is_dropped = |text: &str| self.dropped.iter().any(|(_, other)| other == text);
                let has_prefix = |text: &str| {
                    let prefix = format!("{text}/");
                    self.dropped.iter().any(|(_, other)| other.starts_with(&prefix))
                };
                let is_named = match &full {
                    Some(full) => {
                        used.contains(&Target::Namespace(full.clone()))
                            || known.is_some_and(has_prefix)
                    }
                    None => names.is_empty(),
                };
                let is_used = |name: &&Form| {
                    let targets = self.analysis.uses.names.get(&name.span);
                    let is_same = |target: &Target| match target {
                        Target::Def { namespace, name } => used.iter().any(|other| match other {
                            Target::Def { namespace: n, name: m }
                            | Target::Case { namespace: n, variant: m, .. } => {
                                n == namespace && m == name
                            }
                            _ => false,
                        }),
                        _ => false,
                    };
                    targets.is_none_or(|all| all.iter().any(is_same))
                        || is_dropped(&name.to_string())
                };
                let (used_names, unused_names): (Vec<_>, Vec<_>) = names.iter().partition(is_used);
                if !is_named && used_names.is_empty() {
                    unused.push(spec);
                    continue;
                }
                for name in unused_names {
                    let text = format!("nothing uses `{name}`");
                    let fix = match used_names.is_empty() {
                        // Only the alias is left.
                        true => {
                            let all = option(":refer").unwrap();
                            let at = options.iter().position(|o| std::ptr::eq(o, all)).unwrap();
                            let before =
                                if at == 1 { target.span.end } else { options[at - 2].span.end };
                            let edits = vec![(self.span(before, all.span.end), String::new())];
                            self.fix("Remove the names", edits)
                        }
                        false => self
                            .fix(format!("Remove `{name}`"), vec![self.removed(name.span, names)]),
                    };
                    self.findings.push(Finding {
                        rule: "unused-refer",
                        span: name.span,
                        message: text,
                        fix,
                    });
                }
            }
            for spec in &unused {
                let target = match &spec.kind {
                    Kind::Vector(items) => &items[0],
                    _ => spec,
                };
                let text = format!("nothing uses `{target}`");
                let (span, all) = match unused.len() == specs.len() {
                    true => (clause.span, items),
                    false => (spec.span, specs),
                };
                let fix = self.fix(format!("Remove `{target}`"), vec![self.removed(span, all)]);
                self.findings.push(Finding {
                    rule: "unused-require",
                    span: target.span,
                    message: text,
                    fix,
                });
            }
        }
    }

    /// The edit that removes one of several forms with the space after it, or before the last one.
    fn removed(&self, span: Span, all: &[Form]) -> (Span, String) {
        let next = all.iter().map(|form| form.span.start).find(|start| *start > span.start);
        let span = match next {
            Some(next) => self.span(span.start, next),
            None => {
                let before = self.text[..span.start as usize].trim_end().len();
                self.span(before as u32, span.end)
            }
        };
        (span, String::new())
    }
}

/// A form with what is in front of it.
fn full(form: &Form) -> Span {
    let start = form.meta.first().map_or(form.span.start, |meta| meta.span.start - 1);
    Span { start, ..form.span }
}

fn contains(outer: Span, inner: Span) -> bool {
    outer.file == inner.file && outer.start <= inner.start && inner.end <= outer.end
}

/// Leaves out what `; lint: allow rule` comments turn off, and reports those that do nothing.
fn allow(findings: Vec<Finding>, text: &str, file: FileId, forms: &[Form]) -> Vec<Finding> {
    /// The largest form that starts at a place.
    fn starting(forms: &[Form], at: u32) -> Option<Span> {
        forms.iter().find_map(|form| {
            let all = full(form);
            if all.start == at {
                return Some(all);
            }
            let inner = match &form.kind {
                Kind::List(items) | Kind::Vector(items) | Kind::Map(items) | Kind::Set(items) => {
                    items
                }
                _ => return None,
            };
            (all.start < at && at < all.end).then(|| starting(inner, at))?
        })
    }
    // The places where each comment counts.
    let mut allowed: Vec<(Span, Span, String)> = Vec::new();
    let (mut at, mut waiting) = (0, Vec::new());
    for token in tokens(text) {
        let start = at as u32;
        at += token.text().len();
        match token {
            Token::Space(_) => {}
            Token::Comment(comment) => {
                let Some(rest) =
                    comment.trim_start_matches(';').trim_start().strip_prefix("lint: allow ")
                else {
                    continue;
                };
                let line = text[..start as usize].rfind('\n').map_or(0, |at| at + 1);
                let before = &text[line..start as usize];
                let mut from = start as usize + comment.len() - rest.len();
                for name in rest.split([' ', ',']) {
                    let span = Span { file, start: from as u32, end: (from + name.len()) as u32 };
                    from += name.len() + 1;
                    match name {
                        "" => {}
                        _ if before.trim().is_empty() => waiting.push((span, name.to_owned())),
                        _ => {
                            let line = Span { file, start: line as u32, end: start };
                            allowed.push((span, line, name.to_owned()));
                        }
                    }
                }
            }
            _ => {
                if !waiting.is_empty() {
                    let place = starting(forms, start);
                    let place = place.unwrap_or(Span { file, start, end: start });
                    allowed.extend(waiting.drain(..).map(|(span, name)| (span, place, name)));
                }
            }
        }
    }
    allowed.extend(
        waiting.into_iter().map(|(span, name)| (span, Span { end: span.start, ..span }, name)),
    );
    let mut useful = BTreeSet::new();
    let mut kept = Vec::new();
    for finding in findings {
        let mut is_allowed = false;
        for (span, place, name) in &allowed {
            if name == finding.rule
                && place.start <= finding.span.start
                && finding.span.start < place.end
            {
                is_allowed = true;
                useful.insert(*span);
            }
        }
        if !is_allowed {
            kept.push(finding);
        }
    }
    for (span, _, name) in allowed {
        let message = match RULES.iter().any(|(rule, _)| *rule == name) {
            _ if useful.contains(&span) => continue,
            true => format!("`{name}` finds nothing here"),
            false => format!("there is no rule `{name}`"),
        };
        kept.push(Finding { rule: "needless-allow", span, message, fix: None });
    }
    kept.sort_by_key(|finding| finding.span);
    kept
}

/// Applies the automatic fixes to a file, without those that overlap an earlier one.
pub fn fixed(text: &str, findings: &[Finding]) -> Option<String> {
    let fixes = findings.iter().filter_map(|finding| finding.fix.as_ref());
    let (mut edits, mut is_changed) = (BTreeMap::<u32, (u32, &str)>::new(), false);
    for fix in fixes.filter(|fix| fix.is_automatic) {
        let overlaps = |span: &Span| {
            edits.iter().any(|(start, (end, _))| {
                *start < span.end && span.start < *end || *start == span.start
            })
        };
        if !fix.edits.iter().any(|(span, _)| overlaps(span)) {
            edits.extend(fix.edits.iter().map(|(span, new)| (span.start, (span.end, &**new))));
            is_changed = true;
        }
    }
    let mut new = text.to_owned();
    for (start, (end, replacement)) in edits.into_iter().rev() {
        new.replace_range(start as usize..end as usize, replacement);
    }
    // Lines that moved are indented again, if the file was formatted before.
    let is_formatted =
        abel_syntax::format(text).is_ok_and(|formatted| formatted.trim_end() == text.trim_end());
    is_changed.then(|| match is_formatted {
        true => abel_syntax::format(&new).unwrap_or(new),
        false => new,
    })
}
