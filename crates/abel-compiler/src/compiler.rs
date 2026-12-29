use crate::DefId;
use crate::infer::{Input, Output, infer};
use crate::ir::Code;
use crate::layout::Layouts;
use crate::resolve::{FnSyntax, Resolver, SPECIAL, annotation_form, fn_syntax, parse_type};
use crate::state::{
    Broken, Case, Class, Def, DefKind, Export, Field, Namespace, State, TypeDef, TypeKind,
};
use crate::types::{Con, Type, TypeId};
use crate::wit::Wit;
use abel_syntax::{Diagnostic, Form, Kind, Sources, Span, read_all};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

type Result<T> = std::result::Result<T, Vec<Diagnostic>>;

/// Finds the source of required namespaces.
pub trait Loader {
    /// The name and text of the file that defines a namespace, if there is one.
    fn load(&self, namespace: &str) -> std::result::Result<Option<(String, String)>, String>;
}

pub struct NoLoader;

impl Loader for NoLoader {
    fn load(&self, _: &str) -> std::result::Result<Option<(String, String)>, String> {
        Ok(None)
    }
}

/// What one evaluation changed, in the order it must take effect.
#[derive(Default)]
pub struct Unit {
    /// Functions with new code.
    pub functions: Vec<DefId>,
    /// Values to initialize.
    pub values: Vec<DefId>,
    /// An expression to evaluate, as a function with no parameters.
    pub entry: Option<(Type, Arc<Code>)>,
    /// Functions that no longer type-check.
    pub broken: Vec<DefId>,
    /// Types that were defined.
    pub types: Vec<DefId>,
    /// Globals whose values were replaced, with the types of those values.
    pub replaced: Vec<(u32, Type)>,
}

/// The definitions and current namespace at some time.
pub struct Saved {
    state: State,
    namespace: String,
}

pub struct Compiler {
    pub sources: Sources,
    pub(crate) state: State,
    /// The namespace that evaluated forms belong to.
    namespace: String,
    loader: Box<dyn Loader>,
    pub(crate) wit: Box<dyn Wit>,
    pub(crate) unit: Unit,
    /// Namespaces being loaded, with where each was required.
    loading: Vec<(String, Option<Span>)>,
    slots: u32,
    globals: u32,
    order: u32,
    /// What the expression being evaluated uses.
    entry_deps: BTreeSet<DefId>,
    /// The types that names stood for before the current change.
    previous: HashMap<DefId, TypeId>,
}

/// More values than this can't be passed between functions efficiently. Wasm allows
/// a thousand.
const MAX_FLAT: usize = 200;

/// A parsed `def` or `defn`.
struct DefSyntax<'f> {
    name: &'f str,
    span: Span,
    export: Option<Export>,
    content: Content<'f>,
}

enum Content<'f> {
    Function(FnSyntax<'f>),
    Value(Option<&'f Form>, &'f Form),
    Type(TypeSyntax<'f>),
}

enum TypeSyntax<'f> {
    /// The names of the fields, with their types as metadata.
    Record(&'f [Form]),
    /// Lists that start with a name.
    Variant(&'f [Form]),
}

/// The forms that define something.
const DEFINING: &[&str] = &["def", "defn", "defrecord", "defvariant"];

fn is_definition(form: &Form) -> bool {
    head(form).is_some_and(|name| DEFINING.contains(&name))
}

pub(crate) fn one(diagnostic: Diagnostic) -> Vec<Diagnostic> {
    vec![diagnostic]
}

fn sort(diagnostics: &mut [Diagnostic]) {
    diagnostics.sort_by_key(|d| d.labels.first().map(|l| l.span));
}

fn head(form: &Form) -> Option<&str> {
    form.list()?.first()?.name()
}

fn export_mark(name: &Form) -> std::result::Result<Option<Export>, Diagnostic> {
    for meta in &name.meta {
        match &meta.kind {
            Kind::Keyword(k) if k.namespace.is_none() && *k.name == *"export" => {
                return Ok(Some(Export { path: None, span: meta.span }));
            }
            Kind::Map(items) => {
                let entry = items
                    .chunks(2)
                    .find(|e| matches!(&e[0].kind, Kind::Keyword(k) if *k.name == *"export"));
                match entry.map(|e| (&e[1], &e[1].kind)) {
                    None | Some((_, Kind::Bool(false))) => {}
                    Some((_, Kind::Bool(true))) => {
                        return Ok(Some(Export { path: None, span: meta.span }));
                    }
                    Some((value, Kind::String(path))) => {
                        return Ok(Some(Export { path: Some(path.to_string()), span: value.span }));
                    }
                    Some((value, _)) => {
                        return Err(Diagnostic::at(
                            value.span,
                            "`:export` needs a string",
                            "such as \"wasi:http/handler#handle\"",
                        ));
                    }
                }
            }
            _ => {}
        }
    }
    Ok(None)
}

fn def_syntax(form: &Form) -> std::result::Result<DefSyntax<'_>, Diagnostic> {
    let items = form.list().unwrap();
    let keyword = items[0].name().unwrap();
    let Some(name_form) = items.get(1) else {
        return Err(Diagnostic::at(form.span, format!("`{keyword}` needs a name"), ""));
    };
    let Some(name) = name_form.name() else {
        let label = match name_form.symbol() {
            Some(_) => "a definition belongs to the current namespace".to_owned(),
            None => format!("this is {}", name_form.describe()),
        };
        return Err(Diagnostic::at(name_form.span, "expected a plain name", label));
    };
    if SPECIAL.contains(&name) {
        let message = format!("`{name}` is reserved");
        return Err(Diagnostic::at(name_form.span, message, "choose another name"));
    }
    let mut rest = &items[2..];
    if rest.len() > 1 && matches!(rest[0].kind, Kind::String(_)) {
        // A documentation string.
        rest = &rest[1..];
    }
    let export = export_mark(name_form)?;
    let ty = annotation_form(name_form)?;
    let content = if keyword == "defrecord" {
        let [Form { kind: Kind::Vector(fields), .. }] = rest else {
            let message = format!("`{name}` needs one vector of fields");
            let example = "such as `[^string name ^s64 cents]`";
            return Err(Diagnostic::at(form.span, message, example));
        };
        Content::Type(TypeSyntax::Record(fields))
    } else if keyword == "defvariant" {
        for case in rest {
            if head(case).is_none() {
                let example = "such as `(none)` or `(some s64)`";
                return Err(Diagnostic::at(case.span, "expected a case", example));
            }
        }
        if rest.is_empty() {
            return Err(Diagnostic::at(form.span, format!("`{name}` has no cases"), ""));
        }
        Content::Type(TypeSyntax::Variant(rest))
    } else if keyword == "defn" {
        Content::Function(fn_syntax(form.span, rest)?)
    } else {
        match rest {
            [init] if head(init) == Some("fn") => {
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
                return Err(Diagnostic::at(extra.span, "`def` takes one value", "unexpected"));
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
        (Content::Value(..) | Content::Type(_), Some(export), _) => {
            Err(Diagnostic::at(export.span, "only functions can be exported", ""))
        }
        _ => Ok(DefSyntax { name, span: name_form.span, export, content }),
    }
}

impl Compiler {
    pub fn new(loader: Box<dyn Loader>, wit: Box<dyn Wit>) -> Self {
        let mut state = State::default();
        state.namespaces.insert("user".into(), Namespace::default());
        Self {
            sources: Sources::default(),
            state,
            namespace: "user".into(),
            loader,
            wit,
            unit: Unit::default(),
            loading: Vec::new(),
            slots: 0,
            globals: 0,
            order: 0,
            entry_deps: BTreeSet::new(),
            previous: HashMap::new(),
        }
    }

    pub fn state(&self) -> &State {
        &self.state
    }

    /// What `restore` needs to undo later changes.
    pub fn save(&self) -> Saved {
        Saved { state: self.state.clone(), namespace: self.namespace.clone() }
    }

    /// Undoes the change that made `unit`, for when running it failed. Returns the
    /// functions whose old code must be put back.
    pub fn restore(&mut self, saved: Saved, unit: &Unit) -> Unit {
        (self.state, self.namespace) = (saved.state, saved.namespace);
        let existed = |id: &DefId| {
            self.state.defs.get(id.0 as usize).is_some_and(|d| d.class == Class::Function)
        };
        let functions = unit.functions.iter().copied().filter(existed).collect();
        Unit { functions, ..Unit::default() }
    }

    pub fn namespace(&self) -> &str {
        &self.namespace
    }

    /// Table slots allocated so far.
    pub fn slots(&self) -> u32 {
        self.slots
    }

    /// Allocates slots for a module's own functions.
    pub fn reserve_slots(&mut self, count: u32) {
        self.slots += count;
    }

    /// Runs a change, undoing it if it fails.
    fn change(&mut self, change: impl FnOnce(&mut Self) -> Result<()>) -> Result<Unit> {
        let saved = self.save();
        self.unit = Unit::default();
        self.loading.clear();
        let current = |(id, def): (DefId, &Def)| match def.kind {
            Some(DefKind::Type(ty)) => Some((id, ty)),
            _ => None,
        };
        self.previous = self.state.defs().filter_map(current).collect();
        self.entry_deps.clear();
        match change(self) {
            Ok(()) => {
                let deps = std::mem::take(&mut self.entry_deps);
                self.install_imports(&deps);
                Ok(std::mem::take(&mut self.unit))
            }
            Err(diagnostics) => {
                self.restore(saved, &Unit::default());
                Err(diagnostics)
            }
        }
    }

    /// Loads a file and what it requires. Its namespace becomes the current one.
    pub fn load_file(&mut self, name: &str, text: &str) -> Result<Unit> {
        self.change(|c| {
            c.namespace = c.load(name, text, None)?;
            Ok(())
        })
    }

    /// Loads a namespace, unless it is loaded already.
    pub fn require(&mut self, namespace: &str) -> Result<Unit> {
        self.change(|c| c.require_from(namespace, None))
    }

    /// Evaluates one form in the current namespace.
    pub fn eval(&mut self, form: &Form) -> Result<Unit> {
        self.change(|c| {
            let ns = c.namespace.clone();
            match head(form) {
                Some("ns") => c.namespace = c.ns_form(form, None)?,
                _ if is_definition(form) => {
                    let id = c.declare(&ns, form, true)?;
                    let changed = match c.state.def(id).class {
                        Class::Type => match c.define_types(&[id])?[..] {
                            [] => Vec::new(),
                            _ => vec![id],
                        },
                        _ => c.compile(&[id], false)?,
                    };
                    c.recheck_dependents(&changed)?;
                }
                _ => {
                    let resolver = Resolver::new(&c.state, &ns);
                    let body = resolver.value("result", None, form)?;
                    c.entry_deps = body.deps.clone();
                    let input = Input { id: None, name: "result".into(), body, expected: None };
                    let output = infer(&c.state, &[input])?.pop().unwrap();
                    c.unit.entry = Some((output.signature.ret, Arc::new(output.code)));
                }
            }
            Ok(())
        })
    }

    fn require_from(&mut self, namespace: &str, span: Option<Span>) -> Result<()> {
        if let Some(start) = self.loading.iter().position(|(n, _)| n == namespace) {
            let mut diagnostic = Diagnostic::new("namespaces require each other in a cycle");
            for (_, span) in self.loading[start + 1..].iter().chain([&(String::new(), span)]) {
                if let Some(span) = span {
                    diagnostic = diagnostic.label(*span, "required here");
                }
            }
            return Err(one(diagnostic));
        }
        if self.state.has_namespace(namespace) {
            return Ok(());
        }
        let message = |text: String| {
            let diagnostic = Diagnostic::new(text);
            one(match span {
                Some(span) => diagnostic.label(span, ""),
                None => diagnostic,
            })
        };
        let (name, text) = match self.loader.load(namespace) {
            Ok(Some(found)) => found,
            Ok(None) => return Err(message(format!("can't find the namespace `{namespace}`"))),
            Err(error) => return Err(message(error)),
        };
        self.loading.push((namespace.to_owned(), span));
        self.load(&name, &text, Some(namespace))?;
        self.loading.pop();
        Ok(())
    }

    /// Loads a file's definitions, returning its namespace.
    fn load(&mut self, name: &str, text: &str, expected: Option<&str>) -> Result<String> {
        let file = self.sources.add(name, text);
        let forms = read_all(file, text).map_err(|e| one(e.diagnostic))?;
        let (ns, forms) = match forms.first() {
            Some(first) if head(first) == Some("ns") => {
                (self.ns_form(first, expected)?, &forms[1..])
            }
            _ => match expected {
                Some(expected) => {
                    let start = Span { file, start: 0, end: 0 };
                    let message = format!("this file must start with `(ns {expected})`");
                    return Err(one(Diagnostic::at(start, message, "")));
                }
                None => ("user".to_owned(), &forms[..]),
            },
        };
        let mut diagnostics = Vec::new();
        let mut ids = Vec::new();
        let mut undeclared = Vec::new();
        for form in forms {
            match head(form) {
                _ if is_definition(form) => match self.declare(&ns, form, false) {
                    Ok(id) => ids.push(id),
                    Err(errors) => {
                        diagnostics.extend(errors);
                        undeclared.extend(form.list().unwrap().get(1).and_then(Form::name));
                    }
                },
                Some("ns") => diagnostics.push(Diagnostic::at(
                    form.span,
                    "`ns` must be the first form in a file",
                    "",
                )),
                _ => diagnostics.push(Diagnostic::at(
                    form.span,
                    "a file can only contain definitions",
                    "this would be evaluated and discarded",
                )),
            }
        }
        // Check the other definitions too, but don't report uses of a name whose
        // definition has an error already.
        let (types, others): (Vec<_>, Vec<_>) =
            ids.iter().partition(|id| self.state.def(**id).class == Class::Type);
        let result = match self.define_types(&types) {
            // Nothing that uses a broken type can be checked.
            Err(errors) => Err(errors),
            Ok(_) => self.compile(&others, false).and_then(|_| {
                let values = others.iter().filter(|id| !self.state.is_function(**id));
                let errors: Vec<_> = values.filter_map(|id| self.check_initializer(*id)).collect();
                if errors.is_empty() { Ok(()) } else { Err(errors) }
            }),
        };
        if let Err(errors) = result {
            let unknown: Vec<_> = (undeclared.iter())
                .flat_map(|n| [format!("unknown name `{n}`"), format!("unknown type `{n}`")])
                .collect();
            diagnostics.extend(errors.into_iter().filter(|e| !unknown.contains(&e.message)));
        }
        if diagnostics.is_empty() {
            return Ok(ns);
        }
        sort(&mut diagnostics);
        Err(diagnostics)
    }

    /// Applies an `ns` form, returning the namespace's name.
    fn ns_form(&mut self, form: &Form, expected: Option<&str>) -> Result<String> {
        let items = form.list().unwrap();
        let Some(name) = items.get(1).and_then(Form::name) else {
            return Err(one(Diagnostic::at(form.span, "`ns` needs a name", "")));
        };
        if let Some(expected) = expected.filter(|e| *e != name) {
            let message = format!("expected the namespace `{expected}`");
            return Err(one(Diagnostic::at(
                items[1].span,
                message,
                "the file's path decides its name",
            )));
        }
        if self.loading.is_empty() {
            self.loading.push((name.to_owned(), None));
        }
        let mut aliases = BTreeMap::new();
        let mut refers = BTreeMap::new();
        let mut diagnostics = Vec::new();
        for clause in &items[2..] {
            if matches!(clause.kind, Kind::String(_)) {
                continue;
            }
            let specs = match clause.list() {
                Some([first, specs @ ..]) if matches!(&first.kind, Kind::Keyword(k) if *k.name == *"require") => {
                    specs
                }
                _ => {
                    diagnostics.push(Diagnostic::at(clause.span, "expected `(:require ...)`", ""));
                    continue;
                }
            };
            for spec in specs {
                if let Err(errors) = self.require_spec(spec, &mut aliases, &mut refers) {
                    diagnostics.extend(errors);
                }
            }
        }
        if !diagnostics.is_empty() {
            return Err(diagnostics);
        }
        let namespace = self.state.namespaces.entry(name.to_owned()).or_default();
        (namespace.aliases, namespace.refers) = (aliases, refers);
        Ok(name.to_owned())
    }

    fn require_spec(
        &mut self,
        spec: &Form,
        aliases: &mut BTreeMap<String, String>,
        refers: &mut BTreeMap<String, DefId>,
    ) -> Result<()> {
        let (target, options) = match &spec.kind {
            Kind::Symbol(_) => (spec, &[][..]),
            Kind::Vector(items) if !items.is_empty() => (&items[0], &items[1..]),
            _ => {
                return Err(one(Diagnostic::at(spec.span, "expected `[namespace :as alias]`", "")));
            }
        };
        let interface;
        let namespace = if let Kind::String(name) = &target.kind {
            interface = self.require_interface(name, target.span)?;
            &interface
        } else {
            let Some(namespace) = target.name() else {
                return Err(one(Diagnostic::at(target.span, "expected a namespace", "")));
            };
            self.require_from(namespace, Some(target.span))?;
            namespace
        };
        aliases.insert(namespace.to_owned(), namespace.to_owned());
        if options.len() % 2 == 1 {
            let span = options.last().unwrap().span;
            return Err(one(Diagnostic::at(span, "this option has no value", "")));
        }
        for option in options.chunks(2) {
            let (key, value) = (&option[0], &option[1]);
            match (&key.kind, &value.kind) {
                (Kind::Keyword(k), Kind::Symbol(alias)) if *k.name == *"as" => {
                    let old = aliases.insert(alias.to_string(), namespace.to_owned());
                    if old.is_some_and(|old| old != namespace) {
                        let message = format!("the alias `{alias}` is already used");
                        return Err(one(Diagnostic::at(value.span, message, "")));
                    }
                }
                (Kind::Keyword(k), Kind::Vector(names)) if *k.name == *"refer" => {
                    for name in names {
                        let text = name.to_string();
                        let Some(id) = self.state.namespaces[namespace].defs.get(&text) else {
                            let message = format!("`{namespace}` has no `{text}`");
                            let diagnostic = Diagnostic::at(name.span, message, "");
                            let namespace = &self.state.namespaces[namespace];
                            return Err(one(match namespace.unsupported.get(&text) {
                                Some(reason) => diagnostic.note(reason),
                                None => diagnostic,
                            }));
                        };
                        if refers.insert(text.clone(), *id).is_some_and(|old| old != *id) {
                            let message = format!("`{text}` is already referred");
                            return Err(one(Diagnostic::at(name.span, message, "")));
                        }
                    }
                }
                _ => {
                    let message = "expected `:as alias` or `:refer [names]`";
                    return Err(one(Diagnostic::at(key.span, message, "")));
                }
            }
        }
        Ok(())
    }

    /// Records a definition so that others can refer to it before it is compiled.
    fn declare(&mut self, ns: &str, form: &Form, redefine: bool) -> Result<DefId> {
        let syntax = def_syntax(form).map_err(one)?;
        let namespace = self.state.namespaces.get_mut(ns).unwrap();
        if namespace.refers.contains_key(syntax.name) {
            let message = format!("`{}` is already referred from another namespace", syntax.name);
            return Err(one(Diagnostic::at(syntax.span, message, "")));
        }
        let old = namespace.defs.get(syntax.name).copied();
        if let Some(old) = old.filter(|_| !redefine) {
            let message = format!("`{}` is already defined", syntax.name);
            let first = self.state.def(old).span;
            return Err(one(Diagnostic::at(syntax.span, message, "").label(first, "defined here")));
        }
        if let Some((owner, case)) = namespace.cases.get(syntax.name).copied()
            && Some(owner) != old
        {
            return Err(one(self.case_conflict(syntax.name, syntax.span, owner, case)));
        }
        let id = old.unwrap_or(DefId(self.state.defs.len() as u32));
        namespace.defs.insert(syntax.name.to_owned(), id);
        namespace.cases.retain(|_, (owner, _)| *owner != id);
        let param_spans = match &syntax.content {
            Content::Function(f) => match &f.params.kind {
                Kind::Vector(params) => params.iter().map(|p| p.span).collect(),
                _ => unreachable!(),
            },
            Content::Value(..) | Content::Type(_) => Vec::new(),
        };
        let def = Def {
            namespace: ns.to_owned(),
            name: syntax.name.to_owned(),
            span: syntax.span,
            form: Arc::new(form.clone()),
            param_spans,
            docs: None,
            export: syntax.export,
            export_name: None,
            deps: BTreeSet::new(),
            kind: old.and_then(|old| self.state.def(old).kind.clone()),
            class: match &syntax.content {
                Content::Function(_) => Class::Function,
                Content::Value(..) => Class::Value,
                Content::Type(_) => Class::Type,
            },
            broken: None,
        };
        match old {
            Some(old) => self.state.defs[old.0 as usize] = def,
            None => self.state.defs.push(def),
        }
        if let Content::Type(content) = &syntax.content {
            self.declare_type(id, content).map_err(one)?;
        }
        Ok(id)
    }

    fn case_conflict(&self, name: &str, span: Span, owner: DefId, case: usize) -> Diagnostic {
        let owner = self.state.def(owner);
        let message = format!("`{name}` is already a case of `{}`", owner.name);
        let diagnostic = Diagnostic::at(span, message, "");
        match &owner.kind {
            Some(DefKind::Type(id)) => match &self.state.type_def(*id).kind {
                TypeKind::Variant(cases) => diagnostic.label(cases[case].span, "defined here"),
                TypeKind::Record(_) => diagnostic,
            },
            _ => diagnostic,
        }
    }

    /// Gives a type definition a new identity, so that other types can refer to it before
    /// its fields are known.
    fn declare_type(
        &mut self,
        id: DefId,
        syntax: &TypeSyntax,
    ) -> std::result::Result<(), Diagnostic> {
        let def = self.state.def(id);
        let (name, ns) = (def.name.clone(), def.namespace.clone());
        let kind = match syntax {
            TypeSyntax::Record(_) => TypeKind::Record(Vec::new()),
            TypeSyntax::Variant(forms) => {
                let mut cases: Vec<Case> = Vec::new();
                for form in *forms {
                    let (name, span) = (head(form).unwrap(), form.list().unwrap()[0].span);
                    if SPECIAL.contains(&name) {
                        return Err(Diagnostic::at(span, format!("`{name}` is reserved"), ""));
                    }
                    if let Some(first) = cases.iter().find(|c| c.name == name) {
                        let message = format!("duplicate case `{name}`");
                        return Err(Diagnostic::at(span, message, "")
                            .label(first.span, "first defined here"));
                    }
                    let namespace = &self.state.namespaces[&ns];
                    if let Some((owner, case)) = namespace.cases.get(name) {
                        return Err(self.case_conflict(name, span, *owner, *case));
                    }
                    if let Some(other) = namespace.defs.get(name) {
                        let message = format!("`{name}` is already defined");
                        return Err(Diagnostic::at(span, message, "")
                            .label(self.state.def(*other).span, "defined here"));
                    }
                    cases.push(Case { name: name.to_owned(), fields: Vec::new(), span });
                }
                let namespace = self.state.namespaces.get_mut(&ns).unwrap();
                for (index, case) in cases.iter().enumerate() {
                    namespace.cases.insert(case.name.clone(), (id, index));
                }
                TypeKind::Variant(cases)
            }
        };
        if let Some(DefKind::Value { ty, global, .. }) = &self.state.def(id).kind {
            self.unit.replaced.push((*global, ty.clone()));
        }
        let type_id = TypeId(self.state.types.len() as u32);
        self.state.types.push(Arc::new(TypeDef { name, def: id, kind }));
        self.state.defs[id.0 as usize].kind = Some(DefKind::Type(type_id));
        Ok(())
    }

    /// Resolves the fields of declared types, returning the types that are new. One that
    /// was defined the same way before keeps its old identity.
    fn define_types(&mut self, ids: &[DefId]) -> Result<Vec<DefId>> {
        let mut diagnostics = Vec::new();
        for id in ids {
            if let Err(errors) = self.define_type(*id) {
                diagnostics.extend(errors);
            }
        }
        for id in ids {
            let ty = self.state.type_of_def(*id);
            if diagnostics.is_empty() && Layouts::new(&self.state).flat(&ty).len() > MAX_FLAT {
                let span = self.state.def(*id).span;
                let message = format!("`{ty}` holds too many values");
                diagnostics
                    .push(Diagnostic::at(span, message, "").note("put some of them in an `Array`"));
            }
        }
        if !diagnostics.is_empty() {
            sort(&mut diagnostics);
            return Err(diagnostics);
        }
        self.unit.types.extend(ids);
        let mut changed = ids.to_vec();
        if let [id] = ids
            && self.keep_same_type(*id)
        {
            changed.clear();
        }
        Ok(changed)
    }

    fn define_type(&mut self, id: DefId) -> Result<()> {
        let def = self.state.def(id);
        let (ns, form) = (def.namespace.clone(), def.form.clone());
        let Content::Type(syntax) = def_syntax(&form).map_err(one)?.content else { unreachable!() };
        let (mut deps, mut diagnostics) = (BTreeSet::new(), Vec::new());
        let mut parse = |form: &Form| match parse_type(&self.state, &ns, form, &mut deps) {
            Ok(ty) => ty,
            Err(diagnostic) => {
                diagnostics.push(diagnostic);
                Type::UNIT
            }
        };
        let kind = match syntax {
            TypeSyntax::Record(forms) => {
                let mut fields: Vec<Field> = Vec::new();
                let mut errors = Vec::new();
                for form in forms {
                    let Some(name) = form.name() else {
                        let label = format!("this is {}", form.describe());
                        errors.push(Diagnostic::at(form.span, "expected a field's name", label));
                        continue;
                    };
                    if let Some(first) = fields.iter().find(|f| f.name == name) {
                        let message = format!("duplicate field `{name}`");
                        errors.push(
                            Diagnostic::at(form.span, message, "")
                                .label(first.span, "first defined here"),
                        );
                    }
                    let ty = match annotation_form(form) {
                        Ok(Some(ty)) => parse(ty),
                        Ok(None) => {
                            let message = format!("the field `{name}` needs a type");
                            errors.push(
                                Diagnostic::at(form.span, message, "")
                                    .note(format!("such as `^s64 {name}`")),
                            );
                            Type::UNIT
                        }
                        Err(diagnostic) => {
                            errors.push(diagnostic);
                            Type::UNIT
                        }
                    };
                    fields.push(Field { name: name.to_owned(), ty, span: form.span });
                }
                diagnostics.extend(errors);
                TypeKind::Record(fields)
            }
            TypeSyntax::Variant(forms) => {
                let case = |form: &Form| {
                    let items = form.list().unwrap();
                    let fields = items[1..].iter().map(&mut parse).collect();
                    let name = items[0].name().unwrap().to_owned();
                    Case { name, fields, span: items[0].span }
                };
                TypeKind::Variant(forms.iter().map(case).collect())
            }
        };
        if !diagnostics.is_empty() {
            return Err(diagnostics);
        }
        let def = &mut self.state.defs[id.0 as usize];
        def.deps = deps;
        let Some(DefKind::Type(type_id)) = def.kind else { unreachable!() };
        let name = def.name.clone();
        self.state.types[type_id.0 as usize] = Arc::new(TypeDef { name, def: id, kind });
        Ok(())
    }

    /// If the newest type repeats the previous definition of its name, goes back to that.
    fn keep_same_type(&mut self, id: DefId) -> bool {
        let Some(DefKind::Type(new_id)) = self.state.def(id).kind else { unreachable!() };
        let is_older = |ty: &&TypeId| self.state.type_def(**ty).def == id;
        let ids: Vec<_> = (0..new_id.0).map(TypeId).collect();
        let Some(old_id) = ids.iter().rev().find(is_older).copied() else { return false };
        if !self.was_current(id, old_id) {
            return false;
        }
        // The type may refer to itself.
        fn rename(ty: &Type, from: TypeId, to: TypeId) -> Type {
            let Type::Con(con, parts) = ty else { return ty.clone() };
            let con = match con {
                Con::Named(named) if named.id == from => {
                    let mut named = (**named).clone();
                    named.id = to;
                    Con::Named(Arc::new(named))
                }
                con => con.clone(),
            };
            Type::new(con, parts.iter().map(|part| rename(part, from, to)))
        }
        let same = match (&self.state.type_def(old_id).kind, &self.state.type_def(new_id).kind) {
            (TypeKind::Record(old), TypeKind::Record(new)) => {
                old.len() == new.len()
                    && (old.iter().zip(new))
                        .all(|(o, n)| o.name == n.name && o.ty == rename(&n.ty, new_id, old_id))
            }
            (TypeKind::Variant(old), TypeKind::Variant(new)) => {
                old.len() == new.len()
                    && old.iter().zip(new).all(|(o, n)| {
                        let fields = n.fields.iter().map(|ty| rename(ty, new_id, old_id));
                        o.name == n.name && o.fields.iter().cloned().eq(fields)
                    })
            }
            _ => false,
        };
        if same {
            // Keep the new source positions.
            let mut kind = self.state.type_def(new_id).kind.clone();
            match &mut kind {
                TypeKind::Record(fields) => {
                    fields.iter_mut().for_each(|f| f.ty = rename(&f.ty, new_id, old_id));
                }
                TypeKind::Variant(cases) => {
                    for ty in cases.iter_mut().flat_map(|c| &mut c.fields) {
                        *ty = rename(ty, new_id, old_id);
                    }
                }
            }
            let name = self.state.def(id).name.clone();
            self.state.types[old_id.0 as usize] = Arc::new(TypeDef { name, def: id, kind });
            self.state.types.pop();
            self.state.defs[id.0 as usize].kind = Some(DefKind::Type(old_id));
        }
        same
    }

    /// Whether a name stood for a type until the current change.
    fn was_current(&self, id: DefId, ty: TypeId) -> bool {
        self.previous.get(&id) == Some(&ty)
    }

    /// Resolves a definition's names, returning what `infer` needs.
    fn resolve(&mut self, id: DefId) -> Result<(Input, Option<String>)> {
        let def = self.state.def(id);
        let form = def.form.clone();
        let syntax = def_syntax(&form).map_err(one)?;
        let resolver = Resolver::new(&self.state, &def.namespace);
        let name = def.name.clone();
        let body = match &syntax.content {
            Content::Function(function) => resolver.function(&name, function)?,
            Content::Value(ty, init) => resolver.value(&name, *ty, init)?,
            Content::Type(_) => unreachable!("types are defined before functions"),
        };
        let (mut expected, mut core_name) = (None, None);
        if let Some(export) = def.export.clone()
            && let Some(found) =
                self.wit.export(&name, &export, def.param_spans.len()).map_err(one)?
        {
            let signature = self.wit_signature(&found.signature, export.span)?;
            expected = Some((signature, found.description));
            core_name = Some(found.core_name);
        }
        Ok((Input { id: Some(id), name, body, expected }, core_name))
    }

    /// Compiles definitions in dependency order, returning those whose type changed.
    ///
    /// When rechecking, a function that fails is marked as broken and keeps its old
    /// type. Otherwise any failure is an error.
    fn compile(&mut self, ids: &[DefId], recheck: bool) -> Result<Vec<DefId>> {
        let mut diagnostics = Vec::new();
        let mut inputs = HashMap::new();
        let mut failed: BTreeSet<DefId> = BTreeSet::new();
        for id in ids {
            match self.resolve(*id) {
                Ok((input, core_name)) => {
                    let def = &mut self.state.defs[id.0 as usize];
                    def.deps = input.body.deps.clone();
                    def.export_name = core_name;
                    inputs.insert(*id, input);
                }
                Err(errors) => {
                    failed.insert(*id);
                    match recheck {
                        true => self.mark_broken(&[*id], errors),
                        false => diagnostics.extend(errors),
                    }
                }
            }
        }
        let mut changed = Vec::new();
        for group in groups(&self.state, ids) {
            let members: Vec<_> = group.iter().filter_map(|id| inputs.remove(id)).collect();
            // Errors in what a definition uses would only be repeated here.
            let blocked = |id: &DefId| self.state.def(*id).deps.iter().any(|d| failed.contains(d));
            if members.len() < group.len() || (!recheck && group.iter().any(blocked)) {
                failed.extend(&group);
                continue;
            }
            let result = match self.value_cycle(&group) {
                Some(diagnostic) => Err(one(diagnostic)),
                None => infer(&self.state, &members),
            };
            match result {
                Ok(outputs) => {
                    for (id, output) in group.iter().zip(outputs) {
                        if self.install(*id, output) {
                            changed.push(*id);
                        }
                    }
                }
                Err(errors) => {
                    failed.extend(&group);
                    match recheck {
                        true => self.mark_broken(&group, errors),
                        false => diagnostics.extend(errors),
                    }
                }
            }
        }
        if diagnostics.is_empty() {
            return Ok(changed);
        }
        sort(&mut diagnostics);
        Err(diagnostics)
    }

    /// A value can't take part in a cycle, because it must exist before it is used.
    fn value_cycle(&self, group: &[DefId]) -> Option<Diagnostic> {
        let value = group.iter().find(|id| self.state.def(**id).class == Class::Value)?;
        let def = self.state.def(*value);
        if group.len() == 1 && !def.deps.contains(value) {
            return None;
        }
        let message = format!("the value of `{}` depends on itself", def.name);
        let mut diagnostic = Diagnostic::at(def.span, message, "");
        for id in group.iter().filter(|id| *id != value) {
            let other = self.state.def(*id);
            diagnostic = diagnostic.label(other.span, format!("through `{}`", other.name));
        }
        Some(diagnostic)
    }

    fn mark_broken(&mut self, ids: &[DefId], diagnostics: Vec<Diagnostic>) {
        let diagnostics = Arc::new(diagnostics);
        for id in ids {
            let diagnostics = diagnostics.clone();
            self.state.defs[id.0 as usize].broken = Some(Broken { diagnostics });
            self.unit.broken.push(*id);
            self.unit.functions.push(*id);
        }
    }

    /// Stores compiled code. Returns whether the definition's type changed.
    fn install(&mut self, id: DefId, output: Output) -> bool {
        let code = Arc::new(output.code);
        self.unit.broken.retain(|broken| *broken != id);
        let def = &mut self.state.defs[id.0 as usize];
        let old = def.kind.take();
        let existed = old.is_some();
        if let Some(DefKind::Value { ty, global, .. }) = &old {
            self.unit.replaced.push((*global, ty.clone()));
        }
        def.broken = None;
        let same;
        def.kind = Some(if def.class == Class::Function {
            let slot = match old {
                Some(DefKind::Function { signature, slot, .. })
                    if signature == output.signature =>
                {
                    Some(slot)
                }
                _ => None,
            };
            same = slot.is_some();
            let slot = slot.unwrap_or_else(|| {
                self.slots += 1;
                self.slots - 1
            });
            self.unit.functions.push(id);
            DefKind::Function { signature: output.signature, slot, code }
        } else {
            let ty = output.signature.ret;
            let global = match old {
                Some(DefKind::Value { ty: old, global, .. }) if old == ty => Some(global),
                _ => None,
            };
            same = global.is_some();
            let global = global.unwrap_or_else(|| {
                self.globals += 1;
                self.globals - 1
            });
            self.unit.values.push(id);
            self.order += 1;
            DefKind::Value { ty, global, code, order: self.order }
        });
        existed && !same
    }

    /// Checks every function that uses `changed`, directly or not.
    fn recheck_dependents(&mut self, changed: &[DefId]) -> Result<()> {
        let mut affected: BTreeSet<DefId> = changed.iter().copied().collect();
        loop {
            let more: Vec<_> = self
                .state
                .defs()
                .filter(|(id, def)| {
                    def.class != Class::Value
                        && !affected.contains(id)
                        && def.deps.iter().any(|d| affected.contains(d))
                })
                .map(|(id, _)| id)
                .collect();
            if more.is_empty() {
                break;
            }
            affected.extend(more);
        }
        // Values keep what they were initialized with, since effects happen once.
        let dependents = affected.into_iter().filter(|id| !changed.contains(id));
        let (types, dependents): (Vec<_>, Vec<_>) =
            dependents.partition(|id| self.state.def(*id).class == Class::Type);
        for id in &types {
            let def = self.state.def(*id);
            let (form, ns) = (def.form.clone(), def.namespace.clone());
            self.state.namespaces.get_mut(&ns).unwrap().cases.retain(|_, (owner, _)| owner != id);
            let Content::Type(syntax) = def_syntax(&form).map_err(one)?.content else {
                unreachable!()
            };
            self.declare_type(*id, &syntax).map_err(one)?;
        }
        if !types.is_empty() {
            let defined = self.unit.types.len();
            self.define_types(&types)?;
            self.unit.types.truncate(defined);
        }
        self.compile(&dependents, true)?;
        Ok(())
    }
}

/// Splits definitions into groups that refer to each other, ordered so that each group
/// uses only earlier ones (Tarjan's algorithm).
fn groups(state: &State, ids: &[DefId]) -> Vec<Vec<DefId>> {
    struct Search<'a> {
        state: &'a State,
        members: BTreeSet<DefId>,
        index: HashMap<DefId, usize>,
        low: HashMap<DefId, usize>,
        stack: Vec<DefId>,
        groups: Vec<Vec<DefId>>,
    }
    impl Search<'_> {
        fn visit(&mut self, id: DefId) {
            let index = self.index.len();
            self.index.insert(id, index);
            self.low.insert(id, index);
            self.stack.push(id);
            for dep in &self.state.def(id).deps {
                if !self.members.contains(dep) {
                    continue;
                }
                if !self.index.contains_key(dep) {
                    self.visit(*dep);
                    self.low.insert(id, self.low[&id].min(self.low[dep]));
                } else if self.stack.contains(dep) {
                    self.low.insert(id, self.low[&id].min(self.index[dep]));
                }
            }
            if self.low[&id] == index {
                let start = self.stack.iter().position(|s| *s == id).unwrap();
                let mut group = self.stack.split_off(start);
                group.sort();
                self.groups.push(group);
            }
        }
    }
    let mut search = Search {
        state,
        members: ids.iter().copied().collect(),
        index: HashMap::new(),
        low: HashMap::new(),
        stack: Vec::new(),
        groups: Vec::new(),
    };
    for id in ids {
        if !search.index.contains_key(id) {
            search.visit(*id);
        }
    }
    search.groups
}
