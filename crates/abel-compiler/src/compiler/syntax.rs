//! The parts of definitions as they are written.

use super::*;
use crate::meta::{EXPORT, Property};

/// A parsed `def` or `defn`.
pub(super) struct DefSyntax<'f> {
    pub(super) name: &'f str,
    pub(super) span: Span,
    /// The type parameters of a record or variant: the variables in its types.
    pub(super) params: Vars,
    pub(super) export: Option<Export>,
    pub(super) content: Content<'f>,
}

pub(super) enum Content<'f> {
    Function(FnSyntax<'f>),
    Value(Option<&'f Form>, &'f Form),
    /// A value that is computed when it is first needed.
    Lazy(Option<&'f Form>, &'f Form),
    Type(TypeSyntax<'f>),
    /// The methods.
    Protocol(&'f [Form]),
}

pub(super) enum TypeSyntax<'f> {
    /// The names of the fields, with their types as metadata.
    Record(&'f [Form]),
    /// Lists of a name and, unless there are none, a vector of fields.
    Variant(&'f [Form]),
}

/// The fields of a variant's case.
pub(super) fn case_fields(case: &Form) -> &[Form] {
    match case.list() {
        Some([_, Form { kind: Kind::Vector(fields), .. }]) => fields,
        _ => &[],
    }
}

/// Checks that a variant's case is `(name)` or `(name [^type field ...])`.
pub(super) fn check_case(case: &Form) -> std::result::Result<(), Diagnostic> {
    let example = "such as `(none)` or `(some [^s64 value])`";
    let error = |span, message: String| Err(Diagnostic::at(span, message, example));
    let Some(name) = head(case) else {
        return error(case.span, "expected a case".into());
    };
    no_mark(&case.list().unwrap()[0])?;
    match &case.list().unwrap()[1..] {
        [] => Ok(()),
        [Form { kind: Kind::Vector(fields), .. }] if !fields.is_empty() => Ok(()),
        [Form { kind: Kind::Vector(_), span, .. }] => Err(Diagnostic::at(
            *span,
            format!("`{name}` has no fields"),
            format!("write `({name})`"),
        )),
        [first, ..] => error(first.span, format!("the fields of `{name}` go in one vector")),
    }
}

impl TypeSyntax<'_> {
    fn variables(&self) -> Vars {
        let mut vars = Vec::new();
        let fields: Vec<_> = match self {
            TypeSyntax::Record(fields) => fields.iter().collect(),
            TypeSyntax::Variant(cases) => cases.iter().flat_map(case_fields).collect(),
        };
        for field in fields {
            // Any mistake in it is reported when the type is read.
            if let Ok(Some(ty)) = annotation_form(field) {
                type_variables(ty, &mut vars);
            }
        }
        vars
    }
}

/// The forms that define something.
pub(super) const DEFINING: &[&str] =
    &["def", "deflazy", "defn", "defrecord", "defvariant", "defprotocol", "defmacro"];

pub(crate) fn is_definition(form: &Form) -> bool {
    head(form).is_some_and(|name| DEFINING.contains(&name))
}

pub(crate) fn head(form: &Form) -> Option<&str> {
    form.list()?.first()?.name()
}

pub(crate) fn export_mark(name: &Form) -> std::result::Result<Option<Export>, Diagnostic> {
    let mut all = crate::meta::properties(name).filter(|p| p.is(EXPORT) && p.is_set());
    let Some(Property { key, value }) = all.next() else { return Ok(None) };
    match value {
        None | Some(Form { kind: Kind::Bool(_), .. }) => {
            Ok(Some(Export { path: None, span: key.span }))
        }
        Some(Form { kind: Kind::String(path), span, .. }) => {
            Ok(Some(Export { path: Some(path.to_string()), span: *span }))
        }
        Some(value) => Err(Diagnostic::at(
            value.span,
            "`:export` needs a string",
            "such as \"wasi:http/handler#handle\"",
        )),
    }
}

/// Makes an exported definition an ordinary one.
pub(super) fn remove_exports(form: &mut Form) {
    if !is_definition(form) {
        return;
    }
    let Kind::List(items) = &mut form.kind else { return };
    let Some(name) = items.get_mut(1) else { return };
    let is_export = |key: &Form| {
        let marks = ENTRIES.iter().map(|entry| entry.mark).chain([EXPORT]);
        matches!(&key.kind, Kind::Keyword(k) if k.namespace.is_none()
            && marks.into_iter().any(|mark| *k.name == *mark))
    };
    name.meta.retain(|meta| !is_export(meta));
    for meta in &mut name.meta {
        if let Kind::Map(entries) = &mut meta.kind {
            let kept = entries.chunks(2).filter(|entry| !is_export(&entry[0]));
            *entries = kept.flatten().cloned().collect();
        }
    }
}

/// The string after the name of a definition.
pub(super) fn documentation(form: &Form) -> Option<Arc<str>> {
    let items = form.list()?;
    match &items.get(2)?.kind {
        // Alone, it is the value of a `def`.
        Kind::String(text) if items.len() > 3 => Some((&**text).into()),
        _ => None,
    }
}

/// The mark that makes a definition a test.
pub(super) fn test_mark(form: &Form) -> Option<Span> {
    crate::meta::find_mark(form.list()?.get(1)?, "test")
}

/// The mark of a definition that `binding` can give another value.
pub(super) fn dynamic_mark(form: &Form) -> Option<Span> {
    crate::meta::find_mark(form.list()?.get(1)?, "dynamic")
}

/// A mark that exports a definition through one of Abel's libraries.
pub(super) struct Entry {
    pub(super) mark: &'static str,
    /// The library that is needed for it.
    pub(super) library: &'static str,
    /// What the definition is exported as.
    pub(super) export: &'static str,
    pub(super) wrong: &'static str,
    pub(super) example: &'static str,
}

pub(super) const ENTRIES: [Entry; 2] = [
    Entry {
        mark: "main",
        library: CLI,
        export: "wasi:cli/run@0.3.0#run",
        wrong: "`^:main` marks a function with at most one parameter",
        example: "such as `(defn ^:main greet [args] ...)`",
    },
    Entry {
        mark: "http-handler",
        library: HTTP,
        export: "wasi:http/handler@0.3.0#handle",
        wrong: "`^:http-handler` marks a function with one parameter",
        example: "such as `(defn ^:http-handler app [request] ...)`",
    },
];

impl Entry {
    /// The mark in a definition.
    pub(super) fn find(&self, form: &Form) -> Option<Span> {
        is_definition(form).then_some(())?;
        crate::meta::find_mark(form.list()?.get(1)?, self.mark)
    }

    /// The definition that exports what is marked.
    pub(super) fn definition(&self, form: &Form, mark: Span) -> Option<Form> {
        let syntax = def_syntax(form).ok()?;
        let params = match &syntax.content {
            Content::Function(function) => match &function.params.kind {
                Kind::Vector(params) => Some(params.len()),
                _ => return None,
            },
            // Middleware returns handlers as values.
            Content::Value(..) if self.library == HTTP => None,
            _ => return None,
        };
        let make = |kind| Form::new(kind, mark);
        let symbol = |name: &str| {
            let (namespace, name) = match name.split_once('/') {
                Some((namespace, name)) => (Some(namespace.into()), name),
                None => (None, name),
            };
            make(Kind::Symbol(Symbol { namespace, name: name.into() }))
        };
        let list = |items: Vec<Form>| make(Kind::List(items));
        // Names with parentheses can't be written in source, so they hide nothing.
        let mut name = symbol(&format!("({})", self.mark));
        let key = make(Kind::Keyword(Symbol::plain(EXPORT)));
        name.meta.push(make(Kind::Map(vec![key, make(Kind::String(self.export.into()))])));
        let marked = symbol(syntax.name);
        let (own, body) = match (self.library, params) {
            (HTTP, None | Some(1)) => {
                let request = symbol("(request)");
                let params = || make(Kind::Vector(vec![request.clone()]));
                // A value may be a function that never waits.
                let call = list(vec![marked, request.clone()]);
                let handler = list(vec![symbol("fn"), params(), call]);
                (params(), vec![symbol("abel.http/serve"), handler, request.clone()])
            }
            (CLI, Some(count @ (0 | 1))) => {
                let mut call = vec![marked];
                if count == 1 {
                    call.push(list(vec![symbol("abel.cli/arguments")]));
                }
                let result = list(vec![symbol("Result"), symbol("unit"), symbol("unit")]);
                let mut own = make(Kind::Vector(Vec::new()));
                own.meta.push(list(vec![symbol("~>"), result]));
                (own, vec![symbol("abel.cli/finish"), list(call)])
            }
            _ => return None,
        };
        Some(list(vec![symbol("defn"), name, own, list(body)]))
    }
}

/// Where the protocols start that a type implements in its own definition, in what follows
/// its name.
fn implementations_start(keyword: &str, rest: &[Form]) -> usize {
    if keyword == "defrecord" {
        return rest.len().min(1);
    }
    // A case is a list. A name alone is a case without its parentheses, unless methods follow.
    let is_protocol = |pair: &[Form]| {
        let method = pair[1].list().and_then(|items| items.get(1));
        pair[0].symbol().is_some() && method.is_some_and(|f| matches!(f.kind, Kind::Vector(_)))
    };
    let first = rest.windows(2).position(is_protocol);
    first.filter(|first| *first > 0).unwrap_or(rest.len())
}

/// Checks that methods in the definition of a type follow protocols, each of them once.
fn check_implementations(
    keyword: &str,
    name: &str,
    forms: &[Form],
) -> std::result::Result<(), Diagnostic> {
    if let Some(first) = forms.first().filter(|first| first.list().is_some()) {
        let message = "expected a protocol before its methods";
        return Err(Diagnostic::at(first.span, message, "this is a list")
            .note(format!("such as `({keyword} {name} [...] Show (show [self] ...))`")));
    }
    let mut seen: Vec<(&Symbol, Span)> = Vec::new();
    for form in forms {
        let Some(protocol) = form.symbol() else { continue };
        if let Some((_, first)) = seen.iter().find(|(other, _)| *other == protocol) {
            let message = format!("`{name}` implements `{protocol}` twice");
            return Err(Diagnostic::at(form.span, message, "").label(*first, "first here"));
        }
        seen.push((protocol, form.span));
    }
    Ok(())
}

/// Splits what a type implements in its own definition into a protocol and its methods.
pub(crate) fn implementations(form: &Form) -> impl Iterator<Item = &[Form]> {
    let is_type = matches!(head(form), Some("defrecord" | "defvariant"));
    let mut rest = form.list().filter(|_| is_type).and_then(|items| items.get(2..)).unwrap_or(&[]);
    if rest.len() > 1 && matches!(rest[0].kind, Kind::String(_)) {
        rest = &rest[1..];
    }
    let mut rest = &rest[implementations_start(head(form).unwrap_or(""), rest)..];
    std::iter::from_fn(move || {
        let is_next = |form: &Form| form.symbol().is_some();
        let methods = rest.get(1..)?.iter().position(is_next);
        let (first, others) = rest.split_at(methods.map_or(rest.len(), |count| count + 1));
        rest = others;
        Some(first)
    })
}

/// The `extend` forms that the definition of a type stands for. Any mistake in the type itself
/// is reported when that is defined.
pub(super) fn extensions(form: &Form) -> Vec<Form> {
    if implementations(form).next().is_none() {
        return Vec::new();
    }
    let Ok(DefSyntax { name, params, .. }) = def_syntax(form) else { return Vec::new() };
    let extension = |parts: &[Form]| {
        let protocol = &parts[0];
        // What is wrong with the type is wrong with the protocol here.
        let symbol = |name: &str| Form::new(Kind::Symbol(Symbol::plain(name)), protocol.span);
        let ty = match params.is_empty() {
            true => symbol(name),
            false => {
                let params = params.iter().map(|(param, _)| symbol(param));
                Form::new(
                    Kind::List([symbol(name)].into_iter().chain(params).collect()),
                    protocol.span,
                )
            }
        };
        let mut items = vec![symbol("extend"), protocol.clone(), ty];
        items.extend_from_slice(&parts[1..]);
        let end = parts.last().map_or(protocol.span.end, |last| last.span.end);
        Form::new(Kind::List(items), Span { end, ..protocol.span })
    };
    implementations(form).map(extension).collect()
}

/// Checks a form that names a new definition.
pub(crate) fn def_name(form: &Form) -> std::result::Result<&str, Diagnostic> {
    let Some(name) = form.name() else {
        let label = match form.symbol() {
            Some(_) => "a definition belongs to the current namespace".to_owned(),
            None => format!("this is {}", form.describe()),
        };
        let diagnostic = Diagnostic::at(form.span, "expected a plain name", label);
        return Err(qualified_name(form, diagnostic));
    };
    if SPECIAL.contains(&name) {
        return Err(reserved(name, form.span));
    }
    Ok(name)
}

pub(super) fn def_syntax(form: &Form) -> std::result::Result<DefSyntax<'_>, Diagnostic> {
    let items = form.list().unwrap();
    let keyword = items[0].name().unwrap();
    let Some(name_form) = items.get(1) else {
        return Err(Diagnostic::at(form.span, format!("`{keyword}` needs a name"), ""));
    };
    let is_type = matches!(keyword, "defrecord" | "defvariant");
    if is_type && let Some([name, ..]) = name_form.list() {
        let message = "expected a plain name";
        return Err(Diagnostic::at(name_form.span, message, "this is a list")
            .note(format!("write `{name}`; its type variables are those that its parts use")));
    }
    let name = def_name(name_form)?;
    no_mark(name_form)?;
    if is_type && is_type_variable(name) {
        let message = format!("`{name}` can't name a type");
        return Err(Diagnostic::at(name_form.span, message, "")
            .note("a single lowercase letter in a type is a variable"));
    }
    let mut rest = &items[2..];
    if rest.len() > 1 && matches!(rest[0].kind, Kind::String(_)) {
        // A documentation string.
        rest = &rest[1..];
    }
    let export = export_mark(name_form)?;
    if let Some(mark) = dynamic_mark(form)
        && keyword != "def"
    {
        let diagnostic = Diagnostic::at(mark, "only `def` can make a dynamic definition", "");
        return Err(match keyword {
            "defn" => diagnostic.note(format!("write `(def ^:dynamic {name} (fn [...] ...))`")),
            _ => diagnostic,
        });
    }
    let ty = annotation_form(name_form)?;
    let (parts, implementations) = match is_type {
        true => rest.split_at(implementations_start(keyword, rest)),
        false => (rest, &[][..]),
    };
    let parts = match implementations {
        // Fields again, which is wrong too.
        [Form { kind: Kind::Vector(_), .. }, ..] => rest,
        _ => parts,
    };
    check_implementations(keyword, name, implementations)?;
    let content = if keyword == "defrecord" {
        let [Form { kind: Kind::Vector(fields), .. }] = parts else {
            let message = format!("`{name}` needs one vector of fields");
            let example = "such as `[^string name ^s64 cents]`";
            return Err(Diagnostic::at(form.span, message, example));
        };
        Content::Type(TypeSyntax::Record(fields))
    } else if keyword == "defvariant" {
        for case in parts {
            check_case(case)?;
        }
        if parts.is_empty() {
            return Err(Diagnostic::at(form.span, format!("`{name}` has no cases"), ""));
        }
        Content::Type(TypeSyntax::Variant(parts))
    } else if keyword == "defprotocol" {
        check_methods(name_form, rest)?;
        Content::Protocol(rest)
    } else if matches!(keyword, "defn" | "defmacro") {
        Content::Function(fn_syntax(form.span, rest)?)
    } else {
        match rest {
            [init] if keyword == "deflazy" => Content::Lazy(ty, init),
            // As a function it would have no value that something else can take the place of.
            [init] if head(init) == Some("fn") && dynamic_mark(form).is_none() => {
                let mut rest = &init.list().unwrap()[1..];
                // `(fn name [..] ..)` may call itself by either name.
                if rest.first().and_then(Form::name) == Some(name) {
                    rest = &rest[1..];
                }
                Content::Function(fn_syntax(init.span, rest)?)
            }
            [init] => Content::Value(ty, init),
            [] => return Err(Diagnostic::at(form.span, format!("`{name}` has no value"), "")),
            [_, extra, ..] => {
                return Err(Diagnostic::at(
                    extra.span,
                    format!("`{keyword}` takes one value"),
                    "unexpected",
                ));
            }
        }
    };
    match (&content, &export, ty) {
        (Content::Function(_), _, Some(ty)) => Err(Diagnostic::at(
            ty.span,
            "the result type goes on the parameter vector",
            "move this",
        )
        .note(format!("write `(defn {name} ^{ty} [...] ...)`"))),
        (Content::Type(_), _, Some(ty)) => {
            Err(Diagnostic::at(ty.span, "a type definition has no type itself", ""))
        }
        (Content::Protocol(_), _, Some(ty)) => {
            Err(Diagnostic::at(ty.span, "a protocol has no type", ""))
        }
        (Content::Value(..) | Content::Lazy(..) | Content::Protocol(_), Some(export), _) => {
            let message = "only functions and types can be exported";
            Err(Diagnostic::at(export.span, message, ""))
        }
        (Content::Type(syntax), Some(export), _) if !syntax.variables().is_empty() => {
            Err(Diagnostic::at(export.span, "a type with variables can't be exported", ""))
        }
        _ => {
            let params = match &content {
                Content::Type(syntax) => syntax.variables(),
                _ => Vec::new(),
            };
            Ok(DefSyntax { name, span: name_form.span, params, export, content })
        }
    }
}
