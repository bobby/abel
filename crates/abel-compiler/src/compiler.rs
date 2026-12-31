use crate::DefId;
use crate::derive::READ;
use crate::expand::{
    Expansion, Macros, NoMacros, explain_expansion, explain_result, macro_function,
};
use crate::infer::{Inferred, Input, Output, Request, Solved, infer, specialize};
use crate::ir::{self, Code};
use crate::layout::Layouts;
use crate::library::{BUNDLED, CLI, HTTP, LAST, Library, always_visible};
use crate::modes::{Modes, no_mark};
use crate::owned::{Checker, OWNED, has_mark};
use crate::protocol::{Extended, Part, check_methods, method_names};
use crate::resolve::{
    FnSyntax, Resolver, SPECIAL, Vars, annotation_form, fn_syntax, is_type_variable, parse_part,
    qualified_name, type_variables,
};
use crate::state::{
    Broken, Case, Class, Def, DefKind, Export, Field, Instance, Namespace, Scope, State, TypeDef,
    TypeKind,
};
use crate::types::{Con, Generic, Limits, Prim, Type, TypeId};
use crate::wit::{NoWit, UNIMPLEMENTED, Wit};
use abel_syntax::{Diagnostic, Form, Kind, Sources, Span, Symbol, read_all};
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::Arc;

pub(crate) type Result<T> = std::result::Result<T, Vec<Diagnostic>>;

/// Finds the source of required namespaces.
pub trait Loader {
    /// The name and text of the file that defines a namespace, if there is one.
    fn load(&self, namespace: &str) -> std::result::Result<Option<(String, String)>, String>;

    /// Whether a namespace belongs to another project, whose exports aren't those of this one.
    fn is_dependency(&self, _: &str) -> bool {
        false
    }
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
    /// What a definition that was evaluated defines.
    pub defined: Option<DefId>,
    /// The protocol and the type of an implementation that was evaluated.
    pub extended: Option<String>,
    /// Functions with new code.
    pub functions: Vec<DefId>,
    /// Values to initialize.
    pub values: Vec<DefId>,
    /// An expression to evaluate, as a function with no parameters.
    pub entry: Option<(Type, Arc<Code>)>,
    /// What is known about functions in its value.
    pub entry_modes: Modes,
    /// The definition that holds the value of such an expression instead, if it is kept.
    pub last: Option<DefId>,
    /// Functions that no longer type-check.
    pub broken: Vec<DefId>,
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
    /// Whether `*1` names the value of the last expression.
    pub keep_last: bool,
    loader: Box<dyn Loader>,
    pub(crate) wit: Box<dyn Wit>,
    pub(crate) unit: Unit,
    /// Namespaces being loaded, with where each was required.
    loading: Vec<(String, Option<Span>)>,
    pub(crate) slots: u32,
    pub(crate) globals: u32,
    pub(crate) order: u32,
    /// Specialized functions that must be compiled.
    unfinished: Vec<DefId>,
    /// Code whose owned values haven't been checked.
    unchecked: BTreeSet<DefId>,
    /// Whether everything that uses what changed is being compiled again.
    rechecking: bool,
    /// The types that names stood for before the current change.
    previous: HashMap<DefId, TypeId>,
    /// Runs macros.
    pub macros: Box<dyn Macros>,
    /// Where the current change uses macros.
    pub(crate) expansions: Vec<Expansion>,
    pub(crate) expansion_count: Cell<u32>,
    /// Definitions that use something that changed, until they are compiled again.
    pub(crate) stale: BTreeSet<DefId>,
}

/// More values than this can't be passed between functions efficiently. Wasm allows
/// a thousand.
const MAX_FLAT: usize = 200;

/// How often a specialized function may need another version of itself.
const MAX_NESTED: usize = 50;
/// How many parts the types may have that a function is specialized for.
const MAX_TYPE: usize = 10_000;

/// A parsed `def` or `defn`.
struct DefSyntax<'f> {
    name: &'f str,
    span: Span,
    /// The type parameters of a record or variant: the variables in its types.
    params: Vars,
    export: Option<Export>,
    content: Content<'f>,
}

enum Content<'f> {
    Function(FnSyntax<'f>),
    Value(Option<&'f Form>, &'f Form),
    /// A value that is computed when it is first needed.
    Lazy(Option<&'f Form>, &'f Form),
    Type(TypeSyntax<'f>),
    /// The methods.
    Protocol(&'f [Form]),
}

enum TypeSyntax<'f> {
    /// The names of the fields, with their types as metadata.
    Record(&'f [Form]),
    /// Lists of a name and, unless there are none, a vector of fields.
    Variant(&'f [Form]),
}

/// The fields of a variant's case.
fn case_fields(case: &Form) -> &[Form] {
    match case.list() {
        Some([_, Form { kind: Kind::Vector(fields), .. }]) => fields,
        _ => &[],
    }
}

/// Checks that a variant's case is `(name)` or `(name [^type field ...])`.
fn check_case(case: &Form) -> std::result::Result<(), Diagnostic> {
    let example = "such as `(none)` or `(some [^s64 value])`";
    let error = |span, message: String| Err(Diagnostic::at(span, message, example));
    let Some(name) = head(case) else {
        return error(case.span, "expected a case".into());
    };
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
const DEFINING: &[&str] =
    &["def", "deflazy", "defn", "defrecord", "defvariant", "defprotocol", "defmacro"];

pub(crate) fn is_definition(form: &Form) -> bool {
    head(form).is_some_and(|name| DEFINING.contains(&name))
}

pub(crate) fn one(diagnostic: Diagnostic) -> Vec<Diagnostic> {
    vec![diagnostic]
}

fn sort(diagnostics: &mut [Diagnostic]) {
    diagnostics.sort_by_key(|d| d.labels.first().map(|l| l.span));
}

pub(crate) fn head(form: &Form) -> Option<&str> {
    form.list()?.first()?.name()
}

/// The core name of an export, and which parameters the world lends it.
type Exported = (Option<String>, Vec<bool>);

pub(crate) fn export_mark(name: &Form) -> std::result::Result<Option<Export>, Diagnostic> {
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

/// Makes an exported definition an ordinary one.
fn remove_exports(form: &mut Form) {
    if !is_definition(form) {
        return;
    }
    let Kind::List(items) = &mut form.kind else { return };
    let Some(name) = items.get_mut(1) else { return };
    let is_export = |key: &Form| {
        let marks = ENTRIES.iter().map(|entry| entry.mark).chain(["export"]);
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
fn documentation(form: &Form) -> Option<Arc<str>> {
    let items = form.list()?;
    match &items.get(2)?.kind {
        // Alone, it is the value of a `def`.
        Kind::String(text) if items.len() > 3 => Some((&**text).into()),
        _ => None,
    }
}

/// The mark that makes a definition a test.
fn test_mark(form: &Form) -> Option<Span> {
    let is_mark = |meta: &&Form| matches!(&meta.kind, Kind::Keyword(k) if *k.name == *"test");
    form.list()?.get(1)?.meta.iter().find(is_mark).map(|meta| meta.span)
}

/// A mark that exports a definition through one of Abel's libraries.
struct Entry {
    mark: &'static str,
    /// The library that is needed for it.
    library: &'static str,
    /// What the definition is exported as.
    export: &'static str,
    wrong: &'static str,
    example: &'static str,
}

const ENTRIES: [Entry; 2] = [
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
    fn find(&self, form: &Form) -> Option<Span> {
        let is_mark =
            |meta: &&Form| matches!(&meta.kind, Kind::Keyword(k) if *k.name == *self.mark);
        is_definition(form).then_some(())?;
        form.list()?.get(1)?.meta.iter().find(is_mark).map(|meta| meta.span)
    }

    /// The definition that exports what is marked.
    fn definition(&self, form: &Form, mark: Span) -> Option<Form> {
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
        let key = make(Kind::Keyword(Symbol::plain("export")));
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
        let message = format!("`{name}` is reserved");
        return Err(Diagnostic::at(form.span, message, "choose another name"));
    }
    Ok(name)
}

fn def_syntax(form: &Form) -> std::result::Result<DefSyntax<'_>, Diagnostic> {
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
            check_case(case)?;
        }
        if rest.is_empty() {
            return Err(Diagnostic::at(form.span, format!("`{name}` has no cases"), ""));
        }
        Content::Type(TypeSyntax::Variant(rest))
    } else if keyword == "defprotocol" {
        check_methods(name_form, rest)?;
        Content::Protocol(rest)
    } else if matches!(keyword, "defn" | "defmacro") {
        Content::Function(fn_syntax(form.span, rest)?)
    } else {
        match rest {
            [init] if keyword == "deflazy" => Content::Lazy(ty, init),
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

impl Compiler {
    pub fn new(loader: Box<dyn Loader>, wit: Box<dyn Wit>) -> Self {
        let Library { sources, mut state, slots, globals, order } = Library::compiled();
        state.namespaces.insert("user".into(), Namespace::default());
        Self {
            sources,
            state,
            slots,
            globals,
            order,
            namespace: "user".into(),
            loader,
            wit,
            ..Self::empty()
        }
    }

    /// A compiler without the library, for compiling that.
    pub(crate) fn empty() -> Self {
        let mut state = State::default();
        state.namespaces.insert("user".into(), Namespace::default());
        Self {
            sources: Sources::default(),
            state,
            namespace: "user".into(),
            loader: Box::new(NoLoader),
            wit: Box::new(NoWit),
            keep_last: false,
            unit: Unit::default(),
            loading: Vec::new(),
            // An index of zero means that a function has nothing to drop.
            slots: 1,
            globals: 0,
            order: 0,
            unfinished: Vec::new(),
            unchecked: BTreeSet::new(),
            rechecking: false,
            previous: HashMap::new(),
            macros: Box::new(NoMacros),
            expansions: Vec::new(),
            expansion_count: Cell::new(0),
            stale: BTreeSet::new(),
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

    /// Allocates a session's global for a value.
    pub(crate) fn new_global(&mut self) -> u32 {
        self.globals += 1;
        self.globals - 1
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
        self.unfinished.clear();
        self.unchecked.clear();
        self.expansions.clear();
        self.stale.clear();
        match change(self) {
            Ok(()) => {
                self.install_used();
                Ok(std::mem::take(&mut self.unit))
            }
            Err(mut diagnostics) => {
                self.restore(saved, &Unit::default());
                for diagnostic in &mut diagnostics {
                    explain_expansion(diagnostic, &self.expansions);
                }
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

    /// Calls a function that has no parameters.
    pub fn call(&mut self, id: DefId) -> Unit {
        let def = self.state.def(id);
        let ret = self.state.signature(id).ret.clone();
        let mut call = ir::ExprKind::Call(ir::Callee::Def(id), Vec::new());
        let suspends = self.state.signature(id).suspends();
        if suspends {
            let call_expr = ir::Expr::new(ret.clone(), def.span, call);
            // Nothing comes after it, so nothing has to be kept.
            let wait = ir::Await { call: call_expr, point: None, kept: Vec::new() };
            call = ir::ExprKind::Await(Box::new(wait));
        }
        let function = ir::Function {
            suspends,
            name: def.name.clone(),
            captures: 0,
            params: Vec::new(),
            ret: ret.clone(),
            ret_modes: None,
            body: ir::Expr::new(ret.clone(), def.span, call),
        };
        let code = Arc::new(ir::Code::of(function, Vec::new()));
        self.change(|c| {
            c.unit.entry = Some((ret, code));
            Ok(())
        })
        .expect("a call of a compiled function is valid")
    }

    /// Evaluates one form in the current namespace.
    pub fn eval(&mut self, form: &Form) -> Result<Unit> {
        self.change(|c| {
            let ns = c.namespace.clone();
            if head(form) == Some("ns") {
                c.namespace = c.ns_form(form, None)?;
                // Not what the files that this loads define.
                (c.unit.defined, c.unit.extended) = (None, None);
                return Ok(());
            }
            let forms = c.expand_top(&ns, form)?;
            let count = forms.len();
            for (index, (form, expanded)) in forms.iter().enumerate() {
                c.eval_expanded(&ns, form, *expanded, index + 1 == count)?;
            }
            Ok(())
        })
    }

    /// Evaluates a form that isn't a use of a macro.
    fn eval_expanded(
        &mut self,
        ns: &str,
        form: &Form,
        expanded: bool,
        is_last: bool,
    ) -> Result<()> {
        let c = self;
        let scope = Scope { ns, expanded };
        // Of several forms, the last is what the evaluation defines.
        (c.unit.defined, c.unit.extended) = (None, None);
        match head(form) {
            Some("ns") => {
                let message = "a macro can't make an `ns` form";
                return Err(one(Diagnostic::at(form.span, message, "")));
            }
            Some("extend") => {
                let Extended { methods, is_new, protocol } =
                    c.extend(scope, form, true).map_err(one)?;
                let mut changed = Vec::new();
                if !c.compile(&methods, false)?.is_empty() || is_new {
                    // Any use of the protocol may be for this type.
                    changed.extend(c.methods(protocol).into_values());
                }
                c.recheck_dependents(&changed, &methods)?;
            }
            Some("defprotocol") => {
                let name = form.list().unwrap().get(1).and_then(Form::name);
                let old = name.and_then(|name| c.state.namespaces[ns].defs.get(name));
                let old = old.map(|id| c.methods(*id)).unwrap_or_default();
                let id = c.declare(scope, form, true)?;
                c.unit.defined = Some(id);
                let new = c.methods(id);
                if c.define_protocols(&[id], true)? || old != new {
                    let methods = c.implement_dynamics(&[id])?;
                    c.compile(&methods, false)?;
                    let mut changed = vec![id];
                    let is_its_type =
                        |def: &Def| matches!(def.part, Some(Part::Dynamic(p)) if p == id);
                    let types = c.state.defs().filter(|(_, def)| is_its_type(def));
                    changed.extend(types.map(|(id, _)| id));
                    changed.extend(old.into_values().chain(new.into_values()));
                    c.recheck_dependents(&changed, &[])?;
                }
            }
            _ if is_definition(form) => {
                let id = c.declare(scope, form, true)?;
                c.unit.defined = Some(id);
                let changed = match c.state.def(id).class {
                    Class::Type => match c.define_types(&[id])?[..] {
                        [] => Vec::new(),
                        _ => vec![id],
                    },
                    _ => c.compile(&[id], false)?,
                };
                let errors = c.check_macros(&[id]);
                if !errors.is_empty() {
                    return Err(errors);
                }
                c.recheck_dependents(&changed, &[id])?;
            }
            _ if !is_last => {
                let message = "a macro makes an expression before a definition";
                let label = "its result would be lost";
                return Err(one(Diagnostic::at(form.span, message, label)));
            }
            _ => {
                let resolver = Resolver::new(&c.state, scope, c.expander());
                let mut body = resolver.value("result", None, form)?;
                c.expansions.append(&mut body.expansions);
                let deps = body.deps.clone();
                let input = Input {
                    id: None,
                    name: "result".into(),
                    body,
                    expected: None,
                    concrete: true,
                    implementation: None,
                };
                let Solved { mut all, requests, needs } = infer(&c.state, &[input])?;
                let errors = c.check_needs(&needs);
                if !errors.is_empty() {
                    return Err(errors);
                }
                let Some(Inferred::Code(output)) = all.pop() else { unreachable!() };
                c.add_instances(requests, None)?;
                match c.keep_last {
                    true => c.keep(ns, form, deps, output),
                    false => {
                        c.unit.entry = Some((output.signature.ret, Arc::new(output.code)));
                    }
                }
                c.finish_instances(false)?;
                c.check_owned(false)?;
            }
        }
        Ok(())
    }

    /// Makes the value of an expression the one that `*1` names, and gives up the one before
    /// unless something can still use it.
    fn keep(&mut self, ns: &str, form: &Form, deps: BTreeSet<DefId>, output: Output) {
        let old = self.state.last;
        let id = DefId(self.state.defs.len() as u32);
        let def = Def { deps, ..Def::new(ns, LAST, form.span, form.clone(), Class::Value) };
        self.state.defs.push(def.into());
        self.install(id, output);
        self.state.last = Some(id);
        self.unit.last = Some(id);
        let Some(old) = old else { return };
        let is_used = self.state.defs().any(|(_, def)| {
            def.deps.contains(&old)
                && match &def.kind {
                    // Its own code is done, but functions that it made may not be.
                    Some(DefKind::Value { code, .. }) => {
                        let mut uses = Vec::new();
                        code.functions[1..].iter().for_each(|function| function.uses(&mut uses));
                        uses.contains(&old)
                    }
                    _ => true,
                }
        });
        if !is_used && let Some(DefKind::Value { ty, global, .. }) = &self.state.def(old).kind {
            self.unit.replaced.push((*global, ty.clone()));
            self.state.def_mut(old).is_released = true;
        }
    }

    pub(crate) fn require_from(&mut self, namespace: &str, span: Option<Span>) -> Result<()> {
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
        let bundled = |(name, file, text): &(&str, &str, &str)| {
            (*name == namespace).then(|| ((*file).to_owned(), (*text).to_owned()))
        };
        let found = BUNDLED.iter().find_map(bundled);
        let (is_bundled, start) = (found.is_some(), self.state.defs.len());
        let (name, text) = match found.map_or_else(|| self.loader.load(namespace), |f| Ok(Some(f)))
        {
            Ok(Some(found)) => found,
            Ok(None) => return Err(message(format!("can't find the namespace `{namespace}`"))),
            Err(error) => return Err(message(error)),
        };
        self.loading.push((namespace.to_owned(), span));
        let result = self.load(&name, &text, Some(namespace));
        // Others can require it too, and it isn't a cycle if it failed.
        self.loading.pop();
        result?;
        if is_bundled {
            self.state.hide_arities(start);
        }
        Ok(())
    }

    /// Loads a file's definitions, returning its namespace.
    fn load(&mut self, name: &str, text: &str, expected: Option<&str>) -> Result<String> {
        let file = self.sources.add(name, text);
        if expected.is_some_and(crate::library::is_bundled) {
            self.state.bundled_files.push(file);
        }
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
        let mut has_broken_type = false;
        let mut implementations = Vec::new();
        let is_macro = |form: &&Form| head(form) == Some("defmacro");
        let own_macros: Vec<_> =
            forms.iter().filter(is_macro).filter_map(|form| form.list()?.get(1)?.name()).collect();
        let mut expanded_forms = Vec::new();
        for form in forms {
            if let Some(name) = head(form).filter(|name| own_macros.contains(name)) {
                let message =
                    format!("the macro `{name}` can't be used in the file that defines it");
                diagnostics.push(
                    Diagnostic::at(form.span, message, "")
                        .note("move it to a namespace that this one requires"),
                );
                continue;
            }
            match self.expand_top(&ns, form) {
                Ok(forms) => expanded_forms.extend(forms),
                Err(errors) => diagnostics.extend(errors),
            }
        }
        if expected.is_some_and(|ns| self.loader.is_dependency(ns)) {
            expanded_forms.iter_mut().for_each(|(form, _)| remove_exports(form));
        }
        for entry in &ENTRIES {
            let mut first: Option<Span> = None;
            for index in 0..expanded_forms.len() {
                let form = &expanded_forms[index].0;
                let Some(mark) = entry.find(form) else { continue };
                let Some(definition) = entry.definition(form, mark) else {
                    let diagnostic = Diagnostic::at(mark, entry.wrong, "").note(entry.example);
                    diagnostics.push(diagnostic);
                    continue;
                };
                if let Some(first) = first {
                    let message = format!("a program can only have one `^:{}`", entry.mark);
                    diagnostics.push(Diagnostic::at(mark, message, "").label(first, "the first"));
                    continue;
                }
                first = Some(mark);
                match self.require_from(entry.library, Some(mark)) {
                    Ok(()) => expanded_forms.push((definition, true)),
                    Err(errors) => diagnostics.extend(errors),
                }
            }
        }
        for index in 0..expanded_forms.len() {
            // What is wrong with an export is reported when it is compiled.
            if let Some(wrapper) = self.wrapper(&expanded_forms[index].0) {
                expanded_forms.push((wrapper, true));
            }
        }
        for (form, expanded) in &expanded_forms {
            let scope = Scope { ns: &ns, expanded: *expanded };
            match head(form) {
                Some("extend") => implementations.push((form, scope)),
                _ if is_definition(form) => match self.declare(scope, form, false) {
                    Ok(id) => ids.push(id),
                    Err(errors) => {
                        diagnostics.extend(errors);
                        has_broken_type |= matches!(head(form), Some("defrecord" | "defvariant"));
                        undeclared.extend(form.list().unwrap().get(1).and_then(Form::name));
                        undeclared.extend(method_names(form));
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
        let (protocols, mut others): (Vec<_>, Vec<_>) =
            others.into_iter().partition(|id| self.state.def(*id).class == Class::Protocol);
        // Nothing that uses a broken type or protocol can be checked.
        let mut result = self.define_types(&types).map(|_| ());
        if result.is_ok() {
            result = self.define_protocols(&protocols, false).map(|_| ());
        }
        let mut unimplemented = Vec::new();
        if result.is_ok() && !has_broken_type {
            others.extend(self.implement_dynamics(&protocols)?);
            for (form, scope) in implementations {
                match self.extend(scope, form, false) {
                    Ok(extended) => others.extend(extended.methods),
                    Err(diagnostic) => {
                        diagnostics.push(diagnostic);
                        let name = form.list().unwrap().get(1).and_then(Form::symbol);
                        unimplemented.extend(name.map(|name| format!("implement `{}`", name.name)));
                    }
                }
            }
            result = self.compile(&others, false).and_then(|_| {
                let errors = self.order_values(&others);
                if !errors.is_empty() {
                    return Err(errors);
                }
                let values = others
                    .iter()
                    .filter(|id| !self.state.is_function(**id) && !self.state.def(**id).is_lazy());
                let mut errors: Vec<_> =
                    values.filter_map(|id| self.check_initializer(*id)).collect();
                errors.extend(self.check_macros(&others));
                if errors.is_empty() { Ok(()) } else { Err(errors) }
            });
        }
        if let Err(errors) = result {
            let unknown: Vec<_> = (undeclared.iter())
                .flat_map(|n| {
                    ["name", "type", "protocol"].map(|what| format!("unknown {what} `{n}`"))
                })
                .collect();
            // An implementation with an error isn't missing.
            let is_known = |e: &Diagnostic| {
                unknown.contains(&e.message)
                    || unimplemented.iter().any(|end| e.message.ends_with(end))
            };
            diagnostics.extend(errors.into_iter().filter(|e| !is_known(e)));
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
        if always_visible(name).is_some() && self.state.library > 0 {
            let message = format!("the namespace `{name}` belongs to Abel");
            return Err(one(Diagnostic::at(items[1].span, message, "choose another name")));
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
    fn declare(&mut self, scope: Scope, form: &Form, redefine: bool) -> Result<DefId> {
        let ns = scope.ns;
        let (function, macro_params);
        let form = match head(form) {
            Some("defmacro") if form.list().is_some_and(|items| items.len() > 1) => {
                (function, macro_params) =
                    macro_function(form).map(|(form, params)| (form, Some(params))).map_err(one)?;
                &function
            }
            _ => {
                macro_params = None;
                form
            }
        };
        let syntax = def_syntax(form).map_err(one)?;
        let namespace = &self.state.namespaces[ns];
        if namespace.refers.contains_key(syntax.name) {
            let message = format!("`{}` is already referred from another namespace", syntax.name);
            return Err(one(Diagnostic::at(syntax.span, message, "")));
        }
        let test = test_mark(form);
        if let Some(mark) = test {
            let can_be_test = match &syntax.content {
                Content::Function(f) => {
                    macro_params.is_none()
                        && matches!(&f.params.kind, Kind::Vector(params) if params.is_empty())
                }
                _ => false,
            };
            if !can_be_test {
                let message = "a test must be a function without parameters";
                return Err(one(
                    Diagnostic::at(syntax.span, message, "").label(mark, "marked here")
                ));
            }
        }
        let old = namespace.defs.get(syntax.name).copied();
        if let Some(old) = old.filter(|_| !redefine) {
            return Err(one(self.already_defined(syntax.name, syntax.span, old)));
        }
        // Protocols and their methods can only be replaced together.
        let is_protocol = matches!(syntax.content, Content::Protocol(_));
        if let Some(old) = old
            && (self.state.def(old).part.is_some()
                || is_protocol != (self.state.def(old).class == Class::Protocol))
        {
            return Err(one(self.already_defined(syntax.name, syntax.span, old)));
        }
        if let Some((owner, case)) = namespace.cases.get(syntax.name).copied()
            && Some(owner) != old
        {
            return Err(one(self.case_conflict(syntax.name, syntax.span, owner, case)));
        }
        let id = old.unwrap_or(DefId(self.state.defs.len() as u32));
        let namespace = self.state.namespaces.get_mut(ns).unwrap();
        namespace.defs.insert(syntax.name.to_owned(), id);
        namespace.cases.retain(|_, (owner, _)| *owner != id);
        let param_spans = match &syntax.content {
            Content::Function(f) => match &f.params.kind {
                Kind::Vector(params) => params.iter().map(|p| p.span).collect(),
                _ => unreachable!(),
            },
            Content::Value(..) | Content::Lazy(..) | Content::Type(_) | Content::Protocol(_) => {
                Vec::new()
            }
        };
        let class = match &syntax.content {
            Content::Function(_) => Class::Function,
            Content::Value(..) | Content::Lazy(..) => Class::Value,
            Content::Type(_) => Class::Type,
            Content::Protocol(_) => Class::Protocol,
        };
        let def = Def {
            param_spans,
            export: syntax.export,
            kind: old.and_then(|old| self.state.def(old).kind.clone()),
            ownership: old.map(|old| self.state.def(old).ownership.clone()).unwrap_or_default(),
            macro_params,
            expanded: scope.expanded,
            is_private: has_mark(form, "private"),
            is_test: test.is_some(),
            docs: documentation(form),
            ..Def::new(ns, syntax.name, syntax.span, form.clone(), class)
        };
        match old {
            Some(old) => *self.state.def_mut(old) = def,
            None => self.state.defs.push(def.into()),
        }
        if let Content::Type(content) = &syntax.content {
            let declared = self.declare_type(id, content, syntax.params.len());
            if let Err(diagnostic) = declared {
                // Nothing can use it.
                self.state.namespaces.get_mut(ns).unwrap().defs.remove(syntax.name);
                return Err(one(diagnostic));
            }
        }
        if let Content::Protocol(methods) = &syntax.content {
            self.declare_methods(id, methods).map_err(one)?;
        }
        Ok(id)
    }

    /// The methods of a protocol, or nothing if it is something else.
    fn methods(&self, id: DefId) -> BTreeMap<String, DefId> {
        match &self.state.def(id).kind {
            Some(DefKind::Protocol { methods }) => methods.clone(),
            _ => BTreeMap::new(),
        }
    }

    pub(crate) fn already_defined(&self, name: &str, span: Span, old: DefId) -> Diagnostic {
        let message = format!("`{name}` is already defined");
        let old = self.state.def(old);
        let what = match (&old.part, old.class) {
            (Some(Part::Method(protocol)), _) => {
                format!("a method of `{}`", self.state.def(*protocol).name)
            }
            (_, Class::Protocol) => "a protocol".to_owned(),
            _ => "defined here".to_owned(),
        };
        Diagnostic::at(span, message, "").label(old.span, what)
    }

    pub(crate) fn case_conflict(
        &self,
        name: &str,
        span: Span,
        owner: DefId,
        case: usize,
    ) -> Diagnostic {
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
        params: usize,
    ) -> std::result::Result<(), Diagnostic> {
        let def = self.state.def(id);
        let (name, ns) = (def.name.clone(), def.namespace.clone());
        let is_owned = has_mark(&def.form, OWNED);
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
        let mut exported = None;
        if let Some(export) = self.state.def(id).export.clone() {
            let names = self.wit.export_type(&name, &export)?;
            let mut others = self.state.exported_types();
            if let Some((other, _)) =
                others.find(|(ty, found)| **found == names && self.state.type_def(*ty).def != id)
            {
                let first = self.state.def(self.state.type_def(other).def).span;
                let message = format!("`{}` is exported twice", names.1);
                return Err(Diagnostic::at(export.span, message, "").label(first, "first here"));
            }
            exported = Some(names.into());
        }
        let type_id = TypeId(self.state.types.len() as u32);
        let new = TypeDef {
            name,
            def: id,
            params,
            is_owned,
            resource: None,
            exported,
            is_flags: false,
            kind,
        };
        self.state.types.push(Arc::new(new));
        self.state.def_mut(id).kind = Some(DefKind::Type(type_id));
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
            if !diagnostics.is_empty() {
                break;
            }
            let ty = self.state.type_of_def(*id);
            let span = self.state.def(*id).span;
            let layouts = Layouts::new(&self.state);
            if layouts.is_endless(&ty) {
                let message = format!("`{ty}` contains itself with ever larger types");
                diagnostics.push(
                    Diagnostic::at(span, message, "")
                        .note("inside its definition, apply it to its own parameters"),
                );
                continue;
            }
            if let Some(export) = &self.state.def(*id).export
                && self.state.is_owned(&ty)
            {
                let message = format!("`{ty}` can't be exported, because it has one owner");
                diagnostics.push(
                    Diagnostic::at(export.span, message, "")
                        .note("other components share its values with this one")
                        .note("a field can hold a stream or another resource as a `Shared`"),
                );
                continue;
            }
            // A generic type has at least the size it has for numbers.
            let Type::Con(_, params) = &ty else { unreachable!() };
            let sample = ty.substitute(&vec![Prim::S64.into(); params.len()]);
            if layouts.flat(&sample).len() > MAX_FLAT {
                let message = format!("`{ty}` holds too many values");
                diagnostics
                    .push(Diagnostic::at(span, message, "").note("put some of them in an `Array`"));
            }
        }
        if !diagnostics.is_empty() {
            sort(&mut diagnostics);
            return Err(diagnostics);
        }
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
        let (ns, form, expanded) = (def.namespace.clone(), def.form.clone(), def.expanded);
        let scope = Scope { ns: &ns, expanded };
        let DefSyntax { content: Content::Type(syntax), params, .. } =
            def_syntax(&form).map_err(one)?
        else {
            unreachable!()
        };
        let (mut deps, mut diagnostics) = (BTreeSet::new(), Vec::new());
        let mut vars = params.clone();
        let mut read = |forms: &[Form]| {
            let mut fields: Vec<Field> = Vec::new();
            for form in forms {
                let Some(name) = form.name() else {
                    let label = format!("this is {}", form.describe());
                    diagnostics.push(Diagnostic::at(form.span, "expected a field's name", label));
                    continue;
                };
                if let Some(first) = fields.iter().find(|f| f.name == name) {
                    let message = format!("duplicate field `{name}`");
                    diagnostics.push(
                        Diagnostic::at(form.span, message, "")
                            .label(first.span, "first defined here"),
                    );
                }
                let ty = match annotation_form(form) {
                    Ok(Some(ty)) => {
                        parse_part(&self.state, scope, ty, &mut deps, &mut vars, Some(id))
                    }
                    Ok(None) => {
                        let message = format!("the field `{name}` needs a type");
                        Err(Diagnostic::at(form.span, message, "")
                            .note(format!("such as `^s64 {name}`, or `^a {name}` for any type")))
                    }
                    Err(diagnostic) => Err(diagnostic),
                };
                let ty = ty.unwrap_or_else(|diagnostic| {
                    diagnostics.push(diagnostic);
                    Type::UNIT
                });
                if let Err(diagnostic) = no_mark(form) {
                    diagnostics.push(diagnostic);
                }
                let modes = annotation_form(form).ok().flatten().map(Modes::read);
                let (name, modes) = (name.to_owned(), modes.unwrap_or_default());
                fields.push(Field { name, ty, modes, span: form.span });
            }
            fields
        };
        let kind = match syntax {
            TypeSyntax::Record(forms) => TypeKind::Record(read(forms)),
            TypeSyntax::Variant(forms) => {
                let case = |form: &Form| {
                    let name = &form.list().unwrap()[0];
                    let fields = read(case_fields(form));
                    Case { name: name.name().unwrap().to_owned(), fields, span: name.span }
                };
                TypeKind::Variant(forms.iter().map(case).collect())
            }
        };
        if !diagnostics.is_empty() {
            return Err(diagnostics);
        }
        let def = self.state.def_mut(id);
        def.deps = deps;
        let Some(DefKind::Type(type_id)) = def.kind else { unreachable!() };
        let name = def.name.clone();
        let (params, is_owned) = (params.len(), has_mark(&def.form, OWNED));
        let exported = self.state.type_def(type_id).exported.clone();
        self.state.types[type_id.0 as usize] = Arc::new(TypeDef {
            name,
            def: id,
            params,
            is_owned,
            resource: None,
            exported,
            is_flags: false,
            kind,
        });
        Ok(())
    }

    /// If the newest type repeats the previous definition of its name, goes back to that.
    pub(crate) fn keep_same_type(&mut self, id: DefId) -> bool {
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
        let params = self.state.type_def(new_id).params;
        let is_owned = self.state.type_def(new_id).is_owned;
        let same_fields = |old: &[Field], new: &[Field]| {
            old.len() == new.len()
                && (old.iter().zip(new))
                    .all(|(o, n)| o.name == n.name && o.ty == rename(&n.ty, new_id, old_id))
                && old.iter().zip(new).all(|(o, n)| o.modes == n.modes)
        };
        let same = match (&self.state.type_def(old_id).kind, &self.state.type_def(new_id).kind) {
            _ if params != self.state.type_def(old_id).params => false,
            _ if is_owned != self.state.type_def(old_id).is_owned => false,
            (TypeKind::Record(old), TypeKind::Record(new)) => same_fields(old, new),
            (TypeKind::Variant(old), TypeKind::Variant(new)) => {
                old.len() == new.len()
                    && (old.iter().zip(new))
                        .all(|(o, n)| o.name == n.name && same_fields(&o.fields, &n.fields))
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
                    for field in cases.iter_mut().flat_map(|c| &mut c.fields) {
                        field.ty = rename(&field.ty, new_id, old_id);
                    }
                }
            }
            let name = self.state.def(id).name.clone();
            let exported = self.state.type_def(new_id).exported.clone();
            self.state.types[old_id.0 as usize] = Arc::new(TypeDef {
                name,
                def: id,
                params,
                is_owned,
                resource: None,
                exported,
                is_flags: false,
                kind,
            });
            self.state.types.pop();
            self.state.def_mut(id).kind = Some(DefKind::Type(old_id));
        }
        same
    }

    /// Whether a name stood for a type until the current change.
    fn was_current(&self, id: DefId, ty: TypeId) -> bool {
        self.previous.get(&id) == Some(&ty)
    }

    /// The function that is exported in place of one whose types have resources of the program.
    fn wrapper(&self, form: &Form) -> Option<Form> {
        is_definition(form).then_some(())?;
        let syntax = def_syntax(form).ok()?;
        let (Some(export), Content::Function(function)) = (&syntax.export, &syntax.content) else {
            return None;
        };
        let Kind::Vector(params) = &function.params.kind else { return None };
        let found = self.wit.export(syntax.name, export, params.len()).ok()??;
        found.signature.has_exported().then(|| {
            crate::export::wrapper(syntax.name, &found.path, &found.signature, export.span)
        })
    }

    /// Resolves a definition's names, returning what `infer` needs.
    fn resolve(&mut self, id: DefId) -> Result<(Input, Exported)> {
        let def = self.state.def(id);
        let form = def.form.clone();
        if let Some(Part::Implementation(protocol, ty)) = &def.part {
            let input = self.resolve_implementation(id, *protocol, ty)?;
            return Ok((input, Exported::default()));
        }
        let syntax = def_syntax(&form).map_err(one)?;
        let resolver = Resolver::new(&self.state, def.scope(), self.expander());
        let name = def.name.clone();
        let body = match &syntax.content {
            Content::Function(function) => resolver.function(&name, function)?,
            Content::Value(ty, init) => resolver.value(&name, *ty, init)?,
            Content::Lazy(ty, init) => resolver.lazy(&name, *ty, init)?,
            Content::Type(_) | Content::Protocol(_) => {
                unreachable!("these are defined before functions")
            }
        };
        let (mut expected, mut exported) = (None, Exported::default());
        // A component's functions have one type each, and a value has one too.
        let concrete =
            def.export.is_some() || def.class == Class::Value || def.is_macro() || def.is_test;
        if let Some(export) = def.export.clone()
            && let Some(found) =
                self.wit.export(&name, &export, def.param_spans.len()).map_err(one)?
        {
            let is_wrapped = found.signature.has_exported() && !crate::export::is_wrapper(&name);
            let types = match is_wrapped {
                true => found.signature.clone(),
                false => found.signature.shared(),
            };
            let signature = self.wit_signature(&types, export.span)?;
            expected = Some((signature, found.description));
            exported = ((!is_wrapped).then_some(found.core_name), found.signature.borrows);
            self.state.def_mut(id).is_wrapped = is_wrapped;
        }
        let implementation = None;
        Ok((Input { id: Some(id), name, body, expected, concrete, implementation }, exported))
    }

    /// Compiles definitions in dependency order, returning those whose type changed.
    ///
    /// When rechecking, a function that fails is marked as broken and keeps its old
    /// type. Otherwise any failure is an error.
    fn compile(&mut self, ids: &[DefId], recheck: bool) -> Result<Vec<DefId>> {
        self.rechecking = recheck;
        for id in ids.iter().filter(|_| recheck) {
            // No order is known between implementations and what calls them.
            if let Some(Part::Implementation(..)) = self.state.def(*id).part {
                self.forget_instances(*id);
            }
        }
        let mut diagnostics = Vec::new();
        let mut inputs = HashMap::new();
        let mut failed: BTreeSet<DefId> = BTreeSet::new();
        let mut reported = HashSet::new();
        for id in ids {
            match self.resolve(*id) {
                Ok((mut input, (core_name, borrows))) => {
                    self.expansions.append(&mut input.body.expansions);
                    let def = self.state.def_mut(*id);
                    def.deps = input.body.deps.clone();
                    def.export_name = core_name;
                    def.borrows = borrows;
                    inputs.insert(*id, input);
                }
                Err(errors) => {
                    failed.insert(*id);
                    match recheck {
                        true => self.mark_broken(&[*id], errors),
                        // One mistake is enough for all functions that use a resource.
                        false => diagnostics.extend(errors.into_iter().filter(|error| {
                            !error.message.starts_with(UNIMPLEMENTED)
                                || reported.insert(error.message.clone())
                        })),
                    }
                }
            }
        }
        let mut changed = Vec::new();
        let (mut inferred, mut needs) = (Vec::new(), Vec::new());
        for group in groups(&self.state, ids) {
            let members: Vec<_> = group.iter().filter_map(|id| inputs.remove(id)).collect();
            let members = Arc::new(members);
            // Errors in what a definition uses would only be repeated here.
            let blocked = |id: &DefId| self.state.def(*id).deps.iter().any(|d| failed.contains(d));
            if members.len() < group.len() || (!recheck && group.iter().any(blocked)) {
                failed.extend(&group);
                continue;
            }
            if group.len() > 1 {
                // Its members may refer to new versions of each other.
                group.iter().for_each(|id| self.forget_instances(*id));
            }
            let mut result = match self.value_cycle(&group) {
                Some(diagnostic) => Err(one(diagnostic)),
                None => infer(&self.state, &members),
            };
            if let Err(errors) = &mut result
                && group.iter().any(|id| self.state.is_macro(*id))
            {
                errors.iter_mut().for_each(explain_result);
            }
            match result {
                Ok(solved) => {
                    inferred.extend(&group);
                    needs.push((group.clone(), solved.needs));
                    for (index, (id, output)) in group.iter().zip(solved.all).enumerate() {
                        let is_new = match output {
                            Inferred::Code(output) => self.install(*id, output),
                            Inferred::Generic(generic, suspension) => {
                                let def = self.state.def_mut(*id);
                                def.suspension = suspension.into();
                                self.install_generic(*id, generic, members.clone(), index)
                            }
                        };
                        if is_new {
                            changed.push(*id);
                        }
                    }
                    self.add_instances(solved.requests, None)?;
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
        for (group, error) in self.solve_needs(&inferred, &needs) {
            match recheck {
                true => self.mark_broken(&group, one(error)),
                false => diagnostics.push(error),
            }
        }
        if diagnostics.is_empty() {
            let samples = inferred.iter().filter_map(|id| self.sample(*id)).collect();
            self.add_instances(samples, None)?;
            self.finish_instances(recheck)?;
            for id in &inferred {
                if self.state.def(*id).export.is_some() && self.state.def(*id).broken.is_none() {
                    self.add_channels(&self.state.signature(*id).clone())?;
                }
            }
            changed.extend(self.check_owned(recheck)?);
            return Ok(changed);
        }
        sort(&mut diagnostics);
        Err(diagnostics)
    }

    /// Adds the specialized functions that new code refers to.
    pub(crate) fn add_instances(
        &mut self,
        requests: Vec<Request>,
        parent: Option<DefId>,
    ) -> Result<()> {
        for Request { generic, args } in requests {
            let id = DefId(self.state.defs.len() as u32);
            // A program can't use a function for endlessly many types, but redefining a
            // function in a session can make it part of a cycle that does.
            let ancestors = std::iter::successors(parent, |id| {
                self.state.def(*id).instance.as_ref().unwrap().parent
            });
            // What the compiler writes only follows the parts of a type.
            let is_derived = |id: &DefId| self.state.is_derived(self.state.origin(*id));
            let same = ancestors
                .take_while(|id| !is_derived(id))
                .filter(|id| self.state.def(*id).instance.as_ref().unwrap().generic == generic);
            let def = self.state.def(generic);
            if same.take(MAX_NESTED).count() == MAX_NESTED
                || args.iter().any(|ty| ty.is_larger_than(MAX_TYPE))
            {
                let message = format!("`{}` is needed for endlessly many types", def.name);
                return Err(one(Diagnostic::at(def.span, message, "")
                    .note("it calls itself, maybe through others, with ever larger types")));
            }
            let mut def = def.clone();
            (def.kind, def.export, def.broken) = (None, None, None);
            def.instance = Some(Instance { generic, args: args.clone(), parent });
            self.state.defs.push(def.into());
            self.state.instances.insert((generic, args), id);
            self.unfinished.push(id);
        }
        Ok(())
    }

    /// Compiles specialized functions, and those that they need in turn.
    pub(crate) fn finish_instances(&mut self, recheck: bool) -> Result<()> {
        while let Some(id) = self.unfinished.pop() {
            let Instance { generic: origin, args, .. } =
                self.state.def(id).instance.clone().unwrap();
            let def = self.state.def(origin);
            let Some(DefKind::Generic { generic, group, index }) = &def.kind else {
                unreachable!("only generic functions are specialized")
            };
            let (deps, form, span) = (def.deps.clone(), def.form.clone(), def.span);
            let (mut broken, mut is_unfit) = (def.broken.clone(), false);
            if recheck && broken.is_none() && !self.state.fits(generic, &args) {
                // What asked for it is broken, and must ask again once it no longer is.
                let message = format!("`{}` doesn't work for these types", def.name);
                let diagnostics = Arc::new(vec![Diagnostic::at(span, message, "")]);
                broken = Some(Broken { diagnostics });
                is_unfit = true;
            }
            let result = match &broken {
                Some(_) => Ok((Output::broken(generic.specialize(&args)), Vec::new())),
                None if self.state.is_derived(origin) => {
                    let input = self.state.derive(origin, &args[0]);
                    specialize(&self.state, &[input], 0, &[])
                }
                None => specialize(&self.state, group, *index, &args),
            };
            if is_unfit {
                self.state.instances.remove(&(origin, args.clone()));
            }
            let def = self.state.def_mut(id);
            (def.deps, def.form, def.span) = (deps, form, span);
            match result {
                Ok((output, requests)) => {
                    self.add_instances(requests, Some(id))?;
                    self.install(id, output);
                    self.state.def_mut(id).broken = broken;
                }
                Err(errors) if recheck => {
                    if self.state.def(id).kind.is_none() {
                        let signature = self.state.generic(origin).unwrap().specialize(&args);
                        self.install(id, Output::broken(signature));
                    }
                    self.mark_instance_broken(id, Arc::new(errors));
                }
                Err(errors) => return Err(errors),
            }
        }
        Ok(())
    }

    /// A version of a generic function that has owned arguments, so that mistakes with these
    /// are found before something calls it.
    fn sample(&self, id: DefId) -> Option<Request> {
        let Some(DefKind::Generic { generic, .. }) = &self.state.def(id).kind else { return None };
        let has_owned = generic.signature.params.iter().any(|ty| self.state.is_owned(ty));
        if self.state.is_library(id) || !has_owned || !generic.needs.is_empty() {
            return None;
        }
        let args: Option<Arc<[Type]>> = generic.vars.iter().map(Limits::sample).collect();
        let args = args.filter(|args| !self.state.instances.contains_key(&(id, args.clone())))?;
        Some(Request { generic: id, args })
    }

    /// Checks the owned values in new code. Returns the functions that now do something else
    /// with them, so that what is in the code that uses these must be checked too.
    fn check_owned(&mut self, recheck: bool) -> Result<Vec<DefId>> {
        let ids = std::mem::take(&mut self.unchecked);
        let (new, mistakes) = Checker::new(&self.state).settle(&ids);
        let mut changed = Vec::new();
        for (id, ownership) in new {
            self.state.def_mut(id).ownership = ownership;
            changed.push(self.state.origin(id));
        }
        let mut diagnostics = Vec::new();
        for (id, errors) in mistakes {
            match recheck {
                true if self.state.def(id).instance.is_some() => {
                    self.mark_instance_broken(id, Arc::new(errors));
                }
                true => self.mark_broken(&[id], errors),
                false => diagnostics.extend(errors),
            }
        }
        if let Some((_, code)) = &self.unit.entry {
            let (modes, mistakes) = Checker::new(&self.state).entry(code);
            self.unit.entry_modes = modes;
            diagnostics.extend(mistakes);
        }
        if diagnostics.is_empty() {
            return Ok(changed);
        }
        sort(&mut diagnostics);
        // Versions of a function for several types can have the same mistake.
        diagnostics.dedup_by(|a, b| a.message == b.message && a.labels[0].span == b.labels[0].span);
        Err(diagnostics)
    }

    /// The specialized versions of a function, in the order they were made.
    fn instances(&self, id: DefId) -> Vec<DefId> {
        let all = self.state.instances.iter().filter(|((generic, _), _)| *generic == id);
        let mut all: Vec<_> = all.map(|(_, instance)| *instance).collect();
        all.sort();
        all
    }

    /// Stores a generic function. Returns whether its type changed.
    pub(crate) fn install_generic(
        &mut self,
        id: DefId,
        mut generic: Generic,
        group: Arc<Vec<Input>>,
        index: usize,
    ) -> bool {
        let is_reader = self.state.is_library(id) && self.state.core_def(READ) == Some(id);
        self.unit.broken.retain(|broken| *broken != id);
        let def = self.state.def_mut(id);
        let old = def.kind.take();
        def.broken = None;
        let is_implementation = matches!(def.part, Some(Part::Implementation(..)));
        let same = matches!(&old, Some(DefKind::Generic { generic: old, .. }) if *old == generic);
        if is_reader {
            generic.vars[0].readable = true;
        }
        def.kind = Some(DefKind::Generic { generic, group, index });
        if let Some(DefKind::Value { ty, global, .. }) = &old {
            self.unit.replaced.push((*global, ty.clone()));
        }
        match same {
            // Code that calls the specialized functions can stay.
            true => self.unfinished.extend(self.instances(id)),
            // Callers that were compiled before this may refer to new ones already, which
            // `compile` made sure of.
            false if self.rechecking && is_implementation => {}
            false => self.forget_instances(id),
        }
        old.is_some() && !same
    }

    /// Makes new uses of a function specialize it again.
    fn forget_instances(&mut self, id: DefId) {
        self.state.instances.retain(|(generic, _), _| *generic != id);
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

    fn mark_broken(&mut self, ids: &[DefId], mut diagnostics: Vec<Diagnostic>) {
        for diagnostic in &mut diagnostics {
            explain_expansion(diagnostic, &self.expansions);
        }
        let diagnostics = Arc::new(diagnostics);
        for id in ids {
            self.retype_broken(*id);
            let broken = Broken { diagnostics: diagnostics.clone() };
            self.state.def_mut(*id).broken = Some(broken);
            self.unit.broken.push(*id);
            self.unit.functions.push(*id);
            for instance in self.instances(*id) {
                self.mark_instance_broken(instance, diagnostics.clone());
            }
        }
    }

    fn mark_instance_broken(&mut self, id: DefId, diagnostics: Arc<Vec<Diagnostic>>) {
        self.state.def_mut(id).broken = Some(Broken { diagnostics });
        self.unit.functions.push(id);
    }

    /// Stores compiled code. Returns whether the definition's type changed.
    pub(crate) fn install(&mut self, id: DefId, output: Output) -> bool {
        let code = Arc::new(output.code);
        self.unchecked.insert(id);
        self.unit.broken.retain(|broken| *broken != id);
        let def = self.state.def_mut(id);
        let old = def.kind.take();
        let existed = old.is_some();
        if let Some(DefKind::Value { ty, global, .. }) = &old {
            self.unit.replaced.push((*global, ty.clone()));
        }
        def.broken = None;
        def.suspension = output.suspension.into();
        let was_generic = matches!(old, Some(DefKind::Generic { .. }));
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
        if was_generic {
            self.forget_instances(id);
        }
        existed && !same
    }

    /// Checks every function that uses `changed`, directly or not. Macros that use
    /// `redefined` can give something else even if its type is the same.
    fn recheck_dependents(&mut self, changed: &[DefId], redefined: &[DefId]) -> Result<()> {
        let mut affected: BTreeSet<DefId> = changed.iter().copied().collect();
        affected.extend(self.affected_macros(redefined));
        loop {
            let more: Vec<_> = self
                .state
                .defs()
                .filter(|(id, def)| {
                    def.class != Class::Value
                        && def.instance.is_none()
                        && !affected.contains(id)
                        && def.deps.iter().any(|d| affected.contains(d))
                })
                .map(|(id, _)| id)
                .collect();
            // What a type with arguments needs to implement a protocol may change too.
            let implements =
                |id: &DefId| match (&self.state.def(*id).part, &self.state.def(*id).kind) {
                    (Some(Part::Implementation(protocol, _)), Some(DefKind::Generic { .. })) => {
                        self.methods(*protocol).into_values().collect()
                    }
                    _ => Vec::new(),
                };
            let methods: Vec<_> = more.iter().flat_map(implements).collect();
            if more.is_empty() {
                break;
            }
            affected.extend(more);
            affected.extend(methods);
        }
        // Values keep what they were initialized with, since effects happen once.
        let is_done = |id: &DefId| redefined.contains(id) && self.state.is_macro(*id);
        let dependents = affected.into_iter().filter(|id| !changed.contains(id) && !is_done(id));
        let (types, dependents): (Vec<_>, Vec<_>) =
            dependents.partition(|id| self.state.def(*id).class == Class::Type);
        // Other types can mention those of dynamic values, which follow from protocols.
        let is_dynamic = |id: &DefId| matches!(self.state.def(*id).part, Some(Part::Dynamic(_)));
        let (dynamic, types): (Vec<_>, Vec<_>) = types.into_iter().partition(is_dynamic);
        dynamic.iter().for_each(|id| self.renew_dynamic(*id));
        for id in &types {
            let def = self.state.def(*id);
            let (form, ns) = (def.form.clone(), def.namespace.clone());
            self.state.namespaces.get_mut(&ns).unwrap().cases.retain(|_, (owner, _)| owner != id);
            let DefSyntax { content: Content::Type(syntax), params, .. } =
                def_syntax(&form).map_err(one)?
            else {
                unreachable!()
            };
            self.declare_type(*id, &syntax, params.len()).map_err(one)?;
        }
        if !types.is_empty() {
            self.define_types(&types)?;
        }
        let (protocols, mut dependents): (Vec<_>, Vec<_>) =
            dependents.into_iter().partition(|id| self.state.def(*id).class == Class::Protocol);
        self.define_protocols(&protocols, false)?;
        dependents.retain(|id| !matches!(self.state.def(*id).part, Some(Part::Method(_))));
        self.stale = dependents.iter().copied().collect();
        for step in self.before_expansion(&dependents) {
            self.compile(&step, true)?;
            step.iter().for_each(|id| {
                self.stale.remove(id);
            });
        }
        self.compile(&dependents, true)?;
        self.stale.clear();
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
