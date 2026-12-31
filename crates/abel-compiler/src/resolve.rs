//! Turns forms into expressions whose names are resolved, expanding macros on the way.
//! Short forms such as `and` and `cond` are built in, and expanded here too.

use crate::expand::{Expander, Expansion, endless, explain_expansion};
use crate::ir::LoopId;
use crate::library::{CORE, is_bundled};
use crate::modes::{Declared, Mark, Modes, mark, no_mark};
use crate::op::{Builtin, Maker, Op, Printed, builtin, internal};
use crate::quote::core_name;
use crate::state::{Class, DefKind, Dynamic, Field, Scope, State, TypeKind};
use crate::types::{Con, Prim, Type};
use crate::{DefId, LocalId};
use abel_syntax::{Diagnostic, Form, Kind, Span, Symbol};
use std::collections::{BTreeSet, HashMap};
use std::sync::Arc;

/// How deeply expressions can be nested. The reader allows less, so only macros can
/// reach this.
const MAX_DEPTH: usize = 250;

/// Names that can't be redefined or shadowed.
pub const SPECIAL: &[&str] = &[
    "ns",
    "def",
    "deflazy",
    "defn",
    "defrecord",
    "defvariant",
    "defprotocol",
    "defmacro",
    "extend",
    "fn",
    "let",
    "if",
    "do",
    "loop",
    "recur",
    "defer",
    "and",
    "or",
    "cond",
    "when",
    "match",
    "if-let",
    "when-let",
    "?",
    "quote",
    "syntax-quote",
    "unquote",
    "unquote-splicing",
];

#[derive(Clone, Debug)]
pub struct Annotation {
    pub ty: Type,
    pub span: Span,
    /// For a function's result, whether `~>` says that the function may suspend.
    pub suspends: bool,
    /// What it says about which arguments functions borrow.
    pub modes: Modes,
}

#[derive(Debug)]
pub struct Local {
    pub name: String,
    pub span: Span,
    pub annotation: Option<Annotation>,
    /// For a parameter, whether it is borrowed or taken over, if that was written.
    pub mark: Option<(Mark, Span)>,
    /// The local function that binds it, or zero for the definition itself.
    owner: usize,
}

impl Local {
    /// A local of the definition itself that the source doesn't name.
    pub(crate) fn hidden(span: Span) -> Self {
        Self { name: String::new(), span, annotation: None, mark: None, owner: 0 }
    }

    /// What was written about who owns its value.
    pub(crate) fn declared(&self) -> Option<Declared> {
        let modes = self.annotation.as_ref().map(|annotation| annotation.modes.clone());
        (modes.is_some() || self.mark.is_some()).then_some(Declared { mark: self.mark, modes })
    }
}

#[derive(Debug)]
pub struct Lambda {
    pub name: String,
    pub params: Vec<LocalId>,
    pub ret: Option<Annotation>,
    pub body: Expr,
    pub captures: BTreeSet<LocalId>,
    /// For the body of a form that `?` can leave, the function that contains the form. The
    /// result is then a `Result`: the body's value, or what that function returns.
    pub leaves: Option<usize>,
    /// The span of the parameter vector.
    pub span: Span,
    calls: BTreeSet<usize>,
}

impl Lambda {
    /// A definition without local functions.
    pub(crate) fn outermost(name: &str, params: Vec<LocalId>, body: Expr, span: Span) -> Self {
        let (captures, calls) = (BTreeSet::new(), BTreeSet::new());
        let name = name.to_owned();
        Self { name, params, ret: None, body, captures, leaves: None, span, calls }
    }
}

/// A resolved definition or expression.
#[derive(Debug)]
pub struct Body {
    /// The definition is the first function, and is the only one for a value.
    pub functions: Vec<Lambda>,
    pub locals: Vec<Local>,
    pub exprs: usize,
    pub deps: BTreeSet<DefId>,
    /// The type variables that annotations use, with where each was first.
    pub vars: Vec<(String, Span)>,
    /// For the implementation of a method, what the protocol says about its parameters and
    /// its result.
    pub(crate) method: Option<(Arc<[Declared]>, Modes)>,
    pub(crate) expansions: Vec<Expansion>,
}

#[derive(Debug)]
pub struct Expr {
    pub id: usize,
    pub span: Span,
    pub kind: ExprKind,
}

#[derive(Debug)]
pub enum ExprKind {
    Unit,
    Bool(bool),
    Char(char),
    Int(i128),
    Float(Box<str>),
    String(Arc<str>),
    Local(LocalId),
    Value(DefId),
    /// A function used as a value.
    Function(DefId),
    LocalFunction(usize),
    /// The operation, the name it was written with, and its span.
    Op(Op, String, Span, Vec<Expr>),
    CallDef(DefId, Vec<Expr>),
    CallLocal(usize, Vec<Expr>),
    CallValue(Box<Expr>, Vec<Expr>),
    /// Constructs a value, with a constructor that was written with the given name.
    Make(Maker, String, Vec<Expr>),
    Array(Vec<Expr>),
    Vector(Vec<Expr>),
    /// Keys and values take turns.
    Map(Vec<Expr>),
    Set(Vec<Expr>),
    Keyword(String),
    /// The value of a record's field.
    Field(Box<Expr>, String, Span),
    /// A record with some fields replaced.
    Update(Box<Expr>, Vec<(String, Span, Expr)>),
    Match(Box<Expr>, Vec<(Pattern, Expr)>),
    /// Unwraps a success or returns the failure, converting an error with an expression
    /// over the local if there is one. The span is where it was written.
    Try(Box<Expr>, Option<(LocalId, Box<Expr>)>, Span),
    Let(Vec<(LocalId, Expr)>, Box<Expr>),
    Do(Vec<Expr>, Box<Expr>),
    /// The condition's requirement is explained at this span.
    If(Box<Expr>, Box<Expr>, Box<Expr>, Span),
    /// The locals that `recur` sets, and their initial values unless they are the
    /// function's parameters.
    Loop(LoopId, Vec<LocalId>, Vec<(LocalId, Expr)>, Box<Expr>),
    Recur(LoopId, Vec<LocalId>, Vec<Expr>),
    Ascribe(Annotation, Box<Expr>),
    /// An expression that must finish without suspending, because of what is at the span.
    Steady(Box<Expr>, Span, &'static str),
    /// The value of the body of a form that `?` left or didn't, given the result of the
    /// function for that body. If it did, the function around the form returns too.
    Left(Box<Expr>),
    /// Changes what is called instead of an import, which this value holds, and returns
    /// what was before.
    Replace(DefId, Box<Expr>),
    /// Reported already.
    Error,
}

#[derive(Debug)]
pub struct Pattern {
    pub id: usize,
    pub span: Span,
    pub kind: PatternKind,
}

#[derive(Debug)]
pub enum PatternKind {
    Any,
    Bind(LocalId),
    Bool(bool),
    Char(char),
    Int(i128),
    String(Arc<str>),
    /// The name of a keyword.
    Keyword(Arc<str>),
    /// A case with a pattern for each of its fields. The name decides the case if the
    /// type is known already, and what it means in the current scope otherwise.
    Case(String, Span, Option<Maker>, Vec<Pattern>),
    /// A record with patterns for some of its fields.
    Fields(Vec<(String, Span, Pattern)>),
}

#[derive(Clone, Copy)]
enum Binding {
    Local(LocalId),
    /// A local function, by index.
    Lambda(usize),
}

/// Where `recur` can go from a tail position.
#[derive(Clone)]
struct Target {
    id: LoopId,
    params: Vec<LocalId>,
    /// Whether the function ends after what is in this position, if it isn't repeated.
    ends: bool,
    /// Whether `defer` must run something before.
    is_deferred: bool,
}

/// Why what is in `Steady` can't suspend.
const SWAP_IS_STEADY: &str = "`swap!` needs a function that can't suspend";
/// This one is about each call in it, not about one function.
pub(crate) const ATOMIC_IS_STEADY: &str = "`atomic` needs a body that can't suspend";
pub(crate) const DEFER_IS_STEADY: &str = "`defer` needs cleanup that can't suspend";

/// The parts of a function form after its name.
pub struct FnSyntax<'f> {
    pub params: &'f Form,
    pub body: &'f [Form],
}

/// A name and the form bound to it.
type Pair<'f> = (&'f Form, &'f Form);

pub struct Resolver<'a> {
    pub(crate) state: &'a State,
    pub(crate) ns: &'a str,
    pub diagnostics: Vec<Diagnostic>,
    scope: Vec<(String, Binding)>,
    locals: Vec<Local>,
    functions: Vec<Option<Lambda>>,
    /// The local functions around the current expression, innermost last.
    active: Vec<usize>,
    captures: Vec<(BTreeSet<LocalId>, BTreeSet<usize>)>,
    /// The local functions that are bodies of forms, and whether `?` leaves them.
    inner: HashMap<usize, bool>,
    /// The names that each `par` around this will bind.
    together: Vec<String>,
    exprs: usize,
    loops: u32,
    used_loops: BTreeSet<LoopId>,
    pub(crate) deps: BTreeSet<DefId>,
    vars: Vec<(String, Span)>,
    /// Whether the outermost code is a value, which has no function to return from.
    is_value: bool,
    /// Parts of the quoted form being read that are made before it.
    pub(crate) parts: Vec<(LocalId, Expr)>,
    pub(crate) expander: Expander<'a>,
    pub(crate) expansions: Vec<Expansion>,
    /// How many expansions contain the current form.
    expanded: usize,
    /// How many expressions and expansions do.
    depth: usize,
    /// Nothing more is expanded, because of an error.
    pub(crate) stopped: bool,
}

/// Finds a type annotation in a form's metadata.
pub fn annotation_form(form: &Form) -> Result<Option<&Form>, Diagnostic> {
    let mut found: Option<&Form> = None;
    for meta in &form.meta {
        if !matches!(meta.kind, Kind::Symbol(_) | Kind::List(_)) {
            continue;
        }
        if let Some(first) = found {
            return Err(Diagnostic::at(meta.span, "this already has a type", "second type")
                .label(first.span, "first type"));
        }
        found = Some(meta);
    }
    Ok(found)
}

/// The type variables that types use, with where each was first.
pub type Vars = Vec<(String, Span)>;

/// Whether a name in a type is a variable. A single letter can't be a misspelled type.
pub fn is_type_variable(name: &str) -> bool {
    matches!(name.as_bytes(), [b'a'..=b'z'])
}

/// Collects the type variables in a type that can't be read yet.
pub fn type_variables(form: &Form, vars: &mut Vars) {
    if let Some(name) = form.name().filter(|name| is_type_variable(name)) {
        if vars.iter().all(|(known, _)| known != name) {
            vars.push((name.to_owned(), form.span));
        }
    } else if let Kind::List(parts) | Kind::Vector(parts) = &form.kind {
        parts.iter().for_each(|part| type_variables(part, vars));
    }
}

/// The type that implements a protocol, in the types of the protocol's methods.
pub(crate) const SELF: &str = "Self";

/// The type in `(~> r)`, which marks the result of a function that may suspend.
pub(crate) fn suspending_result(form: &Form) -> Option<&Form> {
    match form.list()? {
        [arrow, result] if arrow.name() == Some("~>") => Some(result),
        _ => None,
    }
}

/// Reads a type, adding the definitions it uses to `deps`.
pub fn parse_type(
    state: &State,
    scope: Scope,
    form: &Form,
    deps: &mut BTreeSet<DefId>,
    vars: &mut Vars,
) -> Result<Type, Diagnostic> {
    parse_part(state, scope, form, deps, vars, None)
}

/// Reads a type in the definition of the type `own`, whose name alone stands for the type
/// with its own parameters there.
pub fn parse_part(
    state: &State,
    scope: Scope,
    form: &Form,
    deps: &mut BTreeSet<DefId>,
    vars: &mut Vars,
    own: Option<DefId>,
) -> Result<Type, Diagnostic> {
    no_mark(form)?;
    parse_marked(state, scope, form, deps, vars, own)
}

/// Reads the type of a parameter in a function's type, which can have a mark.
fn parse_marked(
    state: &State,
    scope: Scope,
    form: &Form,
    deps: &mut BTreeSet<DefId>,
    vars: &mut Vars,
    own: Option<DefId>,
) -> Result<Type, Diagnostic> {
    if let Some(name) = form.name().filter(|name| is_type_variable(name)) {
        let known = vars.iter().position(|(known, _)| known == name);
        let index = known.unwrap_or_else(|| {
            vars.push((name.to_owned(), form.span));
            vars.len() - 1
        });
        return Ok(Type::Var(index as u32));
    }
    if form.name() == Some(SELF)
        && let Some(index) = vars.iter().position(|(known, _)| known == SELF)
    {
        return Ok(Type::Var(index as u32));
    }
    if let Some(symbol) = form.symbol() {
        if let Some(id) = state.lookup_visible(scope, symbol, form.span)? {
            if state.def(id).class == Class::Type {
                deps.insert(id);
                let ty = state.type_of_def(id);
                let Type::Con(_, params) = &ty else { unreachable!() };
                if !params.is_empty() && own != Some(id) {
                    let message =
                        format!("`{symbol}` needs {}", count(params.len(), "type argument"));
                    return Err(Diagnostic::at(form.span, message, "")
                        .label(state.def(id).span, "defined here")
                        .note(format!("write it as in `{ty}`")));
                }
                return Ok(ty);
            }
            let message = format!("`{symbol}` isn't a type");
            return Err(
                Diagnostic::at(form.span, message, "").label(state.def(id).span, "defined here")
            );
        }
        if let Some(ty) = state.lookup_type_name(scope, symbol, form.span) {
            return Ok(ty.clone());
        }
        if let Some(reason) = state.lookup_unsupported(scope, symbol, form.span) {
            let message = format!("`{symbol}` can't be used: {reason}");
            return Err(Diagnostic::at(form.span, message, ""));
        }
        let name = core_name(symbol);
        if let Some(prim) = name.and_then(Prim::from_name) {
            return Ok(prim.into());
        }
        match name {
            Some("string") => return Ok(Type::string()),
            Some("Bytes") => return Ok(Type::new(Con::Array, [Prim::U8.into()])),
            _ => {}
        }
    }
    if let Some([head, args @ ..]) = form.list() {
        let mut defined = None;
        let is_dynamic = head.symbol().and_then(core_name) == Some("Dyn");
        if let Some(symbol) = head.symbol()
            && let Some(id) = state.lookup_visible(scope, symbol, head.span)?
            && state.def(id).class == Class::Type
        {
            deps.insert(id);
            defined = Some(state.type_of_def(id));
        }
        if is_dynamic && defined.is_none() {
            let [protocol] = args else {
                let message = format!("`Dyn` needs 1 protocol, found {}", args.len());
                return Err(Diagnostic::at(form.span, message, "such as `(Dyn Show)`"));
            };
            let (protocol, id) = dynamic_type(state, scope, protocol)?;
            deps.extend([protocol, id]);
            return Ok(state.type_of_def(id));
        }
        let mut parse = |form: &Form| parse_part(state, scope, form, deps, vars, own);
        let (con, arity) = match head.symbol().and_then(core_name) {
            _ if let Some(Type::Con(con, params)) = &defined => (con.clone(), params.len()),
            Some("Fn") => {
                let [Form { kind: Kind::Vector(params), .. }, ret] = args else {
                    let example = "such as `(Fn [s64 s64] bool)`";
                    return Err(Diagnostic::at(
                        form.span,
                        "a function type needs a vector of parameter types and a result",
                        example,
                    ));
                };
                no_mark(ret)?;
                let suspends = suspending_result(ret);
                let mut parts = Vec::new();
                for param in params {
                    mark(param)?;
                    parts.push(parse_marked(state, scope, param, deps, vars, own)?);
                }
                parts.push(parse_part(state, scope, suspends.unwrap_or(ret), deps, vars, own)?);
                parts.push(Type::suspension(suspends.is_some()));
                return Ok(Type::new(Con::Fn, parts));
            }
            Some("Option") => (Con::Option, 1),
            Some("Result") => (Con::Result, 2),
            Some("Array") => (Con::Array, 1),
            Some("Atom") => (Con::Atom, 1),
            Some("Tuple") if !args.is_empty() => (Con::Tuple, args.len()),
            _ => return Err(unknown_type(form, head)),
        };
        if args.len() != arity {
            let message =
                format!("`{}` needs {}, found {}", shown(head), count(arity, "type"), args.len());
            return Err(Diagnostic::at(form.span, message, ""));
        }
        return Ok(Type::new(con, args.iter().map(&mut parse).collect::<Result<Vec<_>, _>>()?));
    }
    Err(unknown_type(form, form))
}

/// The name of a value that `dyn` puts into functions. It can't be written.
pub(crate) const DYNAMIC: &str = "(dyn)";

/// Finds a protocol, and the type of its dynamic values.
fn dynamic_type(state: &State, scope: Scope, form: &Form) -> Result<(DefId, DefId), Diagnostic> {
    let Some(symbol) = form.symbol() else {
        let label = format!("this is {}", form.describe());
        return Err(Diagnostic::at(form.span, "expected a protocol", label));
    };
    let Some(protocol) = state.lookup_visible(scope, symbol, form.span)? else {
        let message = format!("unknown protocol `{symbol}`");
        return Err(Diagnostic::at(form.span, message, ""));
    };
    match state.dynamics.get(&protocol) {
        Some(Dynamic::Type(id)) => Ok((protocol, *id)),
        Some(Dynamic::Unable(span, reason)) => {
            let message = format!("`{symbol}` can't be used with `Dyn`");
            Err(Diagnostic::at(form.span, message, "").label(*span, reason.clone()).note(
                "which method is called is only known when the program runs, but not its types",
            ))
        }
        None => Err(Diagnostic::at(form.span, format!("`{symbol}` isn't a protocol"), "")
            .label(state.def(protocol).span, "defined here")),
    }
}

fn unknown_type(form: &Form, head: &Form) -> Diagnostic {
    let diagnostic = Diagnostic::at(form.span, format!("unknown type `{form}`"), "");
    match head.name() {
        Some("~>") => Diagnostic::at(form.span, "`~>` marks the result of a function", "")
            .note("such as `(defn f ^(~> s64) [x] ...)` or `(Fn [s64] (~> s64))`"),
        Some("Dyn") => diagnostic.note("`Dyn` is applied to a protocol, as in `(Dyn Show)`"),
        Some(SELF) => diagnostic.note("`Self` is only for the methods of a protocol"),
        Some("int" | "long" | "i64") => {
            diagnostic.note("Abel's integers are named as in WIT, such as `s64`")
        }
        Some("double" | "float") => diagnostic.note("Abel's decimal types are `f64` and `f32`"),
        Some("String" | "str") => diagnostic.note("did you mean `string`?"),
        Some(
            name
            @ ("Option" | "Result" | "Vec" | "Map" | "Set" | "Array" | "Atom" | "Tuple" | "Fn"),
        ) => diagnostic.note(format!("`{name}` is applied to types, as in `({name} ...)`")),
        _ => diagnostic,
    }
}

/// Splits `[params] body...`, reporting unsupported shapes.
pub fn fn_syntax<'f>(span: Span, rest: &'f [Form]) -> Result<FnSyntax<'f>, Diagnostic> {
    match rest {
        [params, body @ ..] if matches!(params.kind, Kind::Vector(_)) => {
            Ok(FnSyntax { params, body })
        }
        [first, ..]
            if first
                .list()
                .is_some_and(|l| l.first().is_some_and(|f| matches!(f.kind, Kind::Vector(_)))) =>
        {
            Err(Diagnostic::at(first.span, "a function has one parameter vector", "")
                .note("Abel has no functions with several arities"))
        }
        [first, ..] => Err(Diagnostic::at(
            first.span,
            "expected a parameter vector",
            format!("this is {}", first.describe()),
        )),
        [] => Err(Diagnostic::at(span, "a function needs a parameter vector", "")),
    }
}

impl<'a> Resolver<'a> {
    pub(crate) fn new(state: &'a State, scope: Scope<'a>, expander: Expander<'a>) -> Self {
        Self {
            state,
            ns: scope.ns,
            diagnostics: Vec::new(),
            scope: Vec::new(),
            locals: Vec::new(),
            functions: Vec::new(),
            active: Vec::new(),
            captures: Vec::new(),
            inner: HashMap::new(),
            together: Vec::new(),
            exprs: 0,
            loops: 0,
            used_loops: BTreeSet::new(),
            deps: BTreeSet::new(),
            vars: Vec::new(),
            is_value: false,
            parts: Vec::new(),
            expander,
            expansions: Vec::new(),
            expanded: scope.expanded as usize,
            depth: 0,
            stopped: false,
        }
    }

    pub(crate) fn names(&self) -> Scope<'a> {
        Scope { ns: self.ns, expanded: self.expanded > 0 }
    }

    pub fn function(mut self, name: &str, syntax: &FnSyntax) -> Result<Body, Vec<Diagnostic>> {
        self.lambda(name, None, syntax);
        self.finish()
    }

    /// Resolves a function that implements a protocol's method, given the type variables
    /// in the types of both.
    pub fn implementation(
        mut self,
        name: &str,
        syntax: &FnSyntax,
        vars: Vec<(String, Span)>,
    ) -> Result<Body, Vec<Diagnostic>> {
        self.vars = vars;
        self.function(name, syntax)
    }

    /// Resolves an expression as the body of a function with no parameters.
    pub fn value(
        self,
        name: &str,
        ret: Option<&Form>,
        form: &Form,
    ) -> Result<Body, Vec<Diagnostic>> {
        self.value_of(name, ret, form.span, |this| this.expr(form, None))
    }

    /// Resolves the value of `deflazy`, which has a function that computes what the program
    /// sees.
    pub fn lazy(self, name: &str, ty: Option<&Form>, form: &Form) -> Result<Body, Vec<Diagnostic>> {
        self.value_of(name, None, form.span, |this| {
            let annotation = ty.and_then(|form| this.parse_type(form));
            let (index, _) = this.inner(name, form.span, |this| {
                let value = this.expr(form, None);
                match annotation {
                    Some(ty) => this.new_expr(form.span, ExprKind::Ascribe(ty, Box::new(value))),
                    None => value,
                }
            });
            let init = this.new_expr(form.span, ExprKind::LocalFunction(index));
            this.library_call(form.span, "make-lazy", vec![init])
        })
    }

    fn value_of(
        mut self,
        name: &str,
        ret: Option<&Form>,
        span: Span,
        body: impl FnOnce(&mut Self) -> Expr,
    ) -> Result<Body, Vec<Diagnostic>> {
        self.is_value = true;
        let ret = ret.and_then(|form| self.parse_type(form));
        self.functions.push(None);
        self.captures.push(Default::default());
        self.active.push(0);
        let body = body(&mut self);
        self.functions[0] = Some(Lambda {
            name: name.to_owned(),
            params: Vec::new(),
            ret,
            body,
            captures: BTreeSet::new(),
            leaves: None,
            span,
            calls: BTreeSet::new(),
        });
        self.finish()
    }

    fn finish(mut self) -> Result<Body, Vec<Diagnostic>> {
        if !self.diagnostics.is_empty() {
            for diagnostic in &mut self.diagnostics {
                explain_expansion(diagnostic, &self.expansions);
            }
            return Err(self.diagnostics);
        }
        let mut functions: Vec<Lambda> = self.functions.into_iter().map(Option::unwrap).collect();
        for (function, (captures, calls)) in functions.iter_mut().zip(self.captures) {
            (function.captures, function.calls) = (captures, calls);
        }
        // Calling a local function takes its captures too, so whoever calls it must
        // have them. Repeat until nothing is added.
        loop {
            let mut changed = false;
            for i in 0..functions.len() {
                let mut needed: BTreeSet<LocalId> = BTreeSet::new();
                for callee in &functions[i].calls {
                    needed.extend(&functions[*callee].captures);
                }
                needed.retain(|local| self.locals[local.0 as usize].owner != i);
                let before = functions[i].captures.len();
                functions[i].captures.extend(needed);
                changed |= functions[i].captures.len() != before;
            }
            if !changed {
                break;
            }
        }
        debug_assert!(functions[0].captures.is_empty());
        Ok(Body {
            functions,
            locals: self.locals,
            exprs: self.exprs,
            deps: self.deps,
            vars: self.vars,
            method: None,
            expansions: self.expansions,
        })
    }

    pub(crate) fn new_expr(&mut self, span: Span, kind: ExprKind) -> Expr {
        self.exprs += 1;
        Expr { id: self.exprs - 1, span, kind }
    }

    pub(crate) fn report(&mut self, diagnostic: Diagnostic) -> ExprKind {
        self.diagnostics.push(diagnostic);
        ExprKind::Error
    }

    pub(crate) fn new_local(
        &mut self,
        name: &str,
        span: Span,
        annotation: Option<Annotation>,
    ) -> LocalId {
        let owner = *self.active.last().unwrap();
        self.locals.push(Local { name: name.to_owned(), span, annotation, mark: None, owner });
        LocalId(self.locals.len() as u32 - 1)
    }

    /// Checks a form that names a new local.
    fn binding_name<'f>(&mut self, form: &'f Form) -> Option<&'f str> {
        let diagnostic = match form.name() {
            Some("&") => Diagnostic::at(form.span, "variable argument lists aren't supported", ""),
            Some(name) if SPECIAL.contains(&name) => {
                Diagnostic::at(form.span, format!("`{name}` is reserved"), "choose another name")
            }
            Some(name) => return Some(name),
            None if matches!(form.kind, Kind::Vector(_) | Kind::Map(_)) => {
                Diagnostic::at(form.span, "destructuring isn't supported yet", "expected a name")
            }
            None => {
                let label = format!("this is {}", form.describe());
                qualified_name(form, Diagnostic::at(form.span, "expected a name", label))
            }
        };
        self.diagnostics.push(diagnostic);
        None
    }

    /// Reads the annotation of something that isn't a parameter.
    fn annotation(&mut self, form: &Form) -> Option<Annotation> {
        if let Err(diagnostic) = no_mark(form) {
            self.diagnostics.push(diagnostic);
        }
        self.type_of(form)
    }

    fn type_of(&mut self, form: &Form) -> Option<Annotation> {
        match annotation_form(form) {
            Ok(ty) => self.parse_type(ty?),
            Err(diagnostic) => {
                self.diagnostics.push(diagnostic);
                None
            }
        }
    }

    fn parse_type(&mut self, form: &Form) -> Option<Annotation> {
        match parse_type(self.state, self.names(), form, &mut self.deps, &mut self.vars) {
            Ok(ty) => {
                let modes = Modes::read(form);
                Some(Annotation { ty, span: form.span, suspends: false, modes })
            }
            Err(diagnostic) => {
                self.diagnostics.push(diagnostic);
                None
            }
        }
    }

    /// Reads the annotation of a function's result.
    fn result_annotation(&mut self, params: &Form) -> Option<Annotation> {
        if let Ok(Some(form)) = annotation_form(params)
            && let Some(result) = suspending_result(form)
        {
            if let Err(diagnostic) = no_mark(form).and_then(|()| no_mark(params)) {
                self.diagnostics.push(diagnostic);
            }
            let annotation = self.parse_type(result)?;
            return Some(Annotation { span: form.span, suspends: true, ..annotation });
        }
        self.annotation(params)
    }

    /// Resolves a function, returning its index.
    fn lambda(&mut self, name: &str, own_name: Option<&str>, syntax: &FnSyntax) -> usize {
        let index = self.functions.len();
        self.functions.push(None);
        self.captures.push(Default::default());
        self.active.push(index);
        let scope = self.scope.len();
        if let Some(own) = own_name {
            self.scope.push((own.to_owned(), Binding::Lambda(index)));
        }
        let Kind::Vector(names) = &syntax.params.kind else { unreachable!() };
        let mut params = Vec::new();
        for form in names {
            let annotation = self.type_of(form);
            let mark = mark(form).unwrap_or_else(|diagnostic| {
                self.diagnostics.push(diagnostic);
                None
            });
            let in_library = self.state.is_library_file(form.span);
            let mark = mark.filter(|(mark, _)| in_library || *mark != Mark::TakeOwned);
            let Some(name) = self.binding_name(form) else { continue };
            if let Some(first) =
                params.iter().map(|p: &LocalId| &self.locals[p.0 as usize]).find(|l| l.name == name)
            {
                let diagnostic =
                    Diagnostic::at(form.span, format!("duplicate parameter `{name}`"), "")
                        .label(first.span, "first used here");
                self.diagnostics.push(diagnostic);
            }
            let local = self.new_local(name, form.span, annotation);
            self.locals[local.0 as usize].mark = mark;
            self.scope.push((name.to_owned(), Binding::Local(local)));
            params.push(local);
        }
        let ret = self.result_annotation(syntax.params);
        self.loops += 1;
        let (id, is_deferred) = (self.loops - 1, false);
        let target = Target { id, params: params.clone(), ends: true, is_deferred };
        let mut body = self.body(syntax.body, syntax.params.span, Some(&target));
        if self.used_loops.contains(&id) {
            body = self.new_expr(
                body.span,
                ExprKind::Loop(id, params.clone(), Vec::new(), Box::new(body)),
            );
        }
        self.scope.truncate(scope);
        self.active.pop();
        self.functions[index] = Some(Lambda {
            name: name.to_owned(),
            params,
            ret,
            body,
            captures: BTreeSet::new(),
            leaves: None,
            span: syntax.params.span,
            calls: BTreeSet::new(),
        });
        index
    }

    /// Resolves the body of a form as a function without parameters, returning its index and
    /// whether `?` leaves it, and the form.
    fn inner(
        &mut self,
        name: &str,
        span: Span,
        body: impl FnOnce(&mut Self) -> Expr,
    ) -> (usize, bool) {
        let index = self.functions.len();
        let around = *self.active.last().unwrap();
        self.functions.push(None);
        self.captures.push(Default::default());
        self.inner.insert(index, false);
        self.active.push(index);
        let body = body(self);
        self.active.pop();
        let is_left = self.inner[&index];
        self.functions[index] = Some(Lambda {
            name: name.to_owned(),
            params: Vec::new(),
            ret: None,
            body,
            captures: BTreeSet::new(),
            leaves: is_left.then_some(around),
            span,
            calls: BTreeSet::new(),
        });
        self.captures[around].1.insert(index);
        (index, is_left)
    }

    /// Calls a function of the library that a form stands for.
    fn library_call(&mut self, span: Span, name: &str, args: Vec<Expr>) -> Expr {
        let id = self.state.core_def(name).unwrap_or_else(|| panic!("the library has `{name}`"));
        self.deps.insert(id);
        self.new_expr(span, ExprKind::CallDef(id, args))
    }

    /// Calls such a function with a body, which `?` can leave.
    fn call_with_body(&mut self, form: &Form, name: &str, body: &[Form]) -> ExprKind {
        let (index, is_left) = self.inner(name, form.span, |this| this.body(body, form.span, None));
        let body = self.new_expr(form.span, ExprKind::LocalFunction(index));
        let call = self.library_call(form.span, name, vec![body]);
        if is_left { ExprKind::Left(Box::new(call)) } else { call.kind }
    }

    /// A sequence of expressions whose last one is the result.
    fn body(&mut self, forms: &[Form], span: Span, target: Option<&Target>) -> Expr {
        if let Some(expr) = self.deferring(forms, span, target, Self::body) {
            return expr;
        }
        let Some((last, rest)) = forms.split_last() else {
            return self.new_expr(span, ExprKind::Unit);
        };
        if rest.is_empty() {
            return self.expr(last, target);
        }
        let first = rest.iter().map(|form| self.expr(form, None)).collect();
        let last = self.expr(last, target);
        self.new_expr(forms[0].span.to(last.span), ExprKind::Do(first, Box::new(last)))
    }

    /// Resolves a body with a `defer` at the end of a function. What follows that is a function
    /// of its own, which `?` can leave.
    fn deferring(
        &mut self,
        forms: &[Form],
        span: Span,
        target: Option<&Target>,
        body: fn(&mut Self, &[Form], Span, Option<&Target>) -> Expr,
    ) -> Option<Expr> {
        let target = target.filter(|target| target.ends)?;
        let is_defer = |form: &Form| {
            let head = form.list().and_then(|parts| parts.first());
            head.and_then(Form::symbol).and_then(core_name) == Some("defer")
        };
        let index = forms.iter().position(is_defer)?;
        let (form, rest) = (&forms[index], &forms[index + 1..]);
        let (head, cleanup) = form.list().unwrap().split_first().unwrap();
        let first: Vec<_> = forms[..index].iter().map(|form| self.expr(form, None)).collect();
        let problem = match (cleanup, rest) {
            ([], _) => {
                Some(("`defer` needs something to do", "such as `(defer (reset! busy false))`"))
            }
            (_, []) => Some((
                "nothing follows this `defer`",
                "it runs when what follows it in the body has ended",
            )),
            _ => None,
        };
        if let Some((message, note)) = problem {
            self.diagnostics.push(Diagnostic::at(form.span, message, "").note(note));
            return Some(self.new_expr(form.span, ExprKind::Error));
        }
        let target = Target { is_deferred: true, ..target.clone() };
        let (rest, is_left) =
            self.inner("defer", span, |this| body(this, rest, span, Some(&target)));
        let (cleanup, leaves) = self.inner("defer", form.span, |this| {
            let body = this.body(cleanup, form.span, None);
            let body = ExprKind::Steady(Box::new(body), head.span, DEFER_IS_STEADY);
            let body = this.new_expr(form.span, body);
            let unit = this.new_expr(form.span, ExprKind::Unit);
            this.new_expr(form.span, ExprKind::Do(vec![body], Box::new(unit)))
        });
        if leaves {
            let message = "`?` can't be used in `defer`";
            let diagnostic = Diagnostic::at(form.span, message, "")
                .note("the function already has its result when this runs");
            self.diagnostics.push(diagnostic);
        }
        let functions =
            [rest, cleanup].map(|index| self.new_expr(form.span, ExprKind::LocalFunction(index)));
        let call = ExprKind::Op(Op::Finally, "defer".into(), form.span, functions.into());
        let mut last = self.new_expr(form.span, call);
        if is_left {
            last = self.new_expr(form.span, ExprKind::Left(Box::new(last)));
        }
        if first.is_empty() {
            return Some(last);
        }
        Some(self.new_expr(span, ExprKind::Do(first, Box::new(last))))
    }

    /// Resolves an expression that isn't in tail position.
    pub(crate) fn operand(&mut self, form: &Form) -> Expr {
        self.expr(form, None)
    }

    fn expr(&mut self, form: &Form, target: Option<&Target>) -> Expr {
        let annotation = self.annotation(form);
        // An annotated expression isn't a tail position for `recur`, but nothing is
        // lost: `recur` has no value to annotate.
        let target = target.filter(|_| annotation.is_none());
        self.depth += 1;
        let kind = match self.depth > MAX_DEPTH {
            true => self.too_deep(form.span),
            false => self.kind(form, target),
        };
        self.depth -= 1;
        let expr = self.new_expr(form.span, kind);
        match annotation {
            Some(annotation) => {
                self.new_expr(form.span, ExprKind::Ascribe(annotation, Box::new(expr)))
            }
            None => expr,
        }
    }

    /// Reports code that is nested too deeply, which only macros can make.
    fn too_deep(&mut self, span: Span) -> ExprKind {
        if self.stopped {
            return ExprKind::Error;
        }
        self.stopped = true;
        let mut names: Vec<_> = self.expansions.iter().rev().map(|(_, name)| name).collect();
        names.truncate(MAX_DEPTH / 2);
        let diagnostic = match names.first() {
            Some(name) if names.iter().all(|other| other == name) && names.len() > 1 => {
                endless(span, name)
            }
            _ => Diagnostic::at(span, "macros make code that is nested too deeply", ""),
        };
        self.report(diagnostic)
    }

    /// Resolves what a use of a macro stands for.
    fn expansion(&mut self, id: DefId, form: &Form, target: Option<&Target>) -> ExprKind {
        let Some(form) = self.expand(id, form) else { return ExprKind::Error };
        self.expanded += 1;
        let expr = self.expr(&form, target);
        self.expanded -= 1;
        expr.kind
    }

    fn kind(&mut self, form: &Form, target: Option<&Target>) -> ExprKind {
        match &form.kind {
            Kind::Bool(value) => ExprKind::Bool(*value),
            Kind::Int(value) => ExprKind::Int(*value),
            Kind::Float(text) => ExprKind::Float(text.clone()),
            Kind::Char(c) => ExprKind::Char(*c),
            Kind::String(text) => ExprKind::String((&**text).into()),
            Kind::Keyword(name) => ExprKind::Keyword(name.to_string()),
            Kind::Vector(items) => {
                self.uses_collections();
                ExprKind::Vector(self.args(items))
            }
            // The reader has rejected duplicate keys.
            Kind::Map(entries) => {
                self.uses_collections();
                ExprKind::Map(self.args(entries))
            }
            Kind::Set(items) => {
                self.uses_collections();
                ExprKind::Set(self.args(items))
            }
            Kind::Symbol(_) => match self.lookup(form) {
                Ok(Found::Local(local)) => {
                    self.capture(local);
                    ExprKind::Local(local)
                }
                Ok(Found::Lambda(index)) => {
                    let user = *self.active.last().unwrap();
                    self.captures[user].1.insert(index);
                    ExprKind::LocalFunction(index)
                }
                Ok(Found::Def(id)) => {
                    self.deps.insert(id);
                    match self.state.def(id).class {
                        _ if self.state.is_macro(id) => {
                            let message = format!("`{form}` is a macro, not a value");
                            self.report(Diagnostic::at(form.span, message, ""))
                        }
                        Class::Function => ExprKind::Function(id),
                        Class::Value => self.value_def(form.span, id),
                        Class::Type => {
                            let message = format!("`{form}` is a type, not a value");
                            self.report(Diagnostic::at(form.span, message, ""))
                        }
                        Class::Protocol => {
                            let message = format!("`{form}` is a protocol, not a value");
                            self.report(Diagnostic::at(form.span, message, ""))
                        }
                    }
                }
                Ok(Found::Make(maker)) => match self.arity(maker) {
                    Some(0) => {
                        let diagnostic = Diagnostic::at(form.span, "expected a value", "")
                            .note(format!("write `({form})` to construct it"));
                        self.report(diagnostic)
                    }
                    arity => self.wrap(form, arity),
                },
                Ok(Found::Builtin(builtin)) => self.wrap(form, builtin.arity()),
                Err(diagnostic) => self.report(diagnostic),
            },
            Kind::List(items) => match items.split_first() {
                None => ExprKind::Unit,
                Some((head, args)) => self.list(form, head, args, target),
            },
        }
    }

    /// Reads a value, computing it first if that is still to be done.
    fn value_def(&mut self, span: Span, id: DefId) -> ExprKind {
        if !self.state.def(id).is_lazy() {
            return ExprKind::Value(id);
        }
        let args = ["state", "init"].map(|name| {
            let lazy = self.new_expr(span, ExprKind::Value(id));
            self.new_expr(span, ExprKind::Field(Box::new(lazy), name.into(), span))
        });
        self.library_call(span, "lazy-value", args.into()).kind
    }

    /// Makes a function that only calls a built-in one, so that it can be a value.
    fn wrap(&mut self, form: &Form, arity: Option<usize>) -> ExprKind {
        let Some(arity) = arity else {
            let message = format!("`{form}` can't be used as a value");
            return self.report(
                Diagnostic::at(form.span, message, "")
                    .note("it takes any number of arguments; use `fn` to choose one"),
            );
        };
        let symbol = |name: String| {
            let symbol = Symbol { namespace: None, name: name.into() };
            Form::new(Kind::Symbol(symbol), form.span)
        };
        // These names can't be written in source, so they hide nothing.
        let params: Vec<_> = (0..arity).map(|i| symbol(format!("({i})"))).collect();
        let call = Form::new(
            Kind::List([form.clone()].into_iter().chain(params.clone()).collect()),
            form.span,
        );
        let params = Form::new(Kind::Vector(params), form.span);
        let syntax = FnSyntax { params: &params, body: std::slice::from_ref(&call) };
        let index = self.lambda(&form.to_string(), None, &syntax);
        let user = *self.active.last().unwrap();
        self.captures[user].1.insert(index);
        ExprKind::LocalFunction(index)
    }

    /// How many values a constructor takes, or `None` if that varies.
    fn arity(&self, maker: Maker) -> Option<usize> {
        match maker {
            Maker::Case(id, case) => {
                let ty = self.state.type_of_def(id);
                Some(match &self.state.type_def(ty.named().unwrap().id).kind {
                    TypeKind::Record(fields) => fields.len(),
                    TypeKind::Variant(cases) => cases[case].fields.len(),
                })
            }
            Maker::None => Some(0),
            Maker::Some | Maker::Ok | Maker::Err => Some(1),
            Maker::Tuple => None,
        }
    }

    fn capture(&mut self, local: LocalId) {
        let owner = self.locals[local.0 as usize].owner;
        for function in self.active.iter().rev().take_while(|f| **f != owner) {
            self.captures[*function].0.insert(local);
        }
    }

    fn lookup(&self, form: &Form) -> Result<Found, Diagnostic> {
        let symbol = form.symbol().unwrap();
        if let Some(name) = form.name() {
            if let Some((_, binding)) = self.scope.iter().rev().find(|(n, _)| n == name) {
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
                return Ok(Found::Def(id));
            }
            if let Some((id, case)) = self.state.library_case(name) {
                return Ok(Found::Make(Maker::Case(id, case)));
            }
            if let Some(id) = self.state.library_record(name) {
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
                .note("a function with nothing to return ends with `()`");
        } else if self.together.iter().any(|other| other == name) {
            diagnostic = diagnostic
                .note("`par` evaluates its values at the same time, so they can't use each other")
                .note("use `let` for what one needs from another");
        } else if let Some(similar) = self.similar(symbol.namespace.as_deref(), name) {
            diagnostic = diagnostic.note(format!("did you mean `{similar}`?"));
        }
        Err(diagnostic)
    }

    fn is_record(&self, id: DefId) -> bool {
        self.state.def(id).class == Class::Type
            && self.state.record(&self.state.type_of_def(id)).is_some()
    }

    fn is_flags(&self, id: DefId) -> bool {
        self.state.flags(&self.state.type_of_def(id)).is_some()
    }

    /// Resolves `(->open-flags :create :truncate)`: a record of whether each flag is there.
    fn make_flags(&mut self, head: &Form, id: DefId, args: &[Form]) -> ExprKind {
        let state = self.state;
        let ty = state.type_of_def(id);
        let fields = state.record(&ty).unwrap();
        let mut found = vec![false; fields.len()];
        for form in args {
            let Some(name) = field_name(form) else {
                let message = "expected the name of a flag, such as `:name`";
                let note = "`(assoc flags :name condition)` changes a flag";
                self.diagnostics.push(Diagnostic::at(form.span, message, "").note(note));
                continue;
            };
            match fields.iter().position(|f| f.name == name) {
                Some(index) => found[index] = true,
                None => {
                    let own = &state.def(id).name;
                    self.diagnostics.push(unknown_field(own, &fields, &name, form.span));
                }
            }
        }
        let flag = |value| self.new_expr(head.span, ExprKind::Bool(value));
        let values = found.into_iter().map(flag).collect();
        ExprKind::Make(Maker::Case(id, 0), shown(head), values)
    }

    /// The closest known name, if one is close.
    fn similar(&self, namespace: Option<&str>, name: &str) -> Option<String> {
        let mut names = self.state.visible_names(self.ns, namespace);
        if namespace.is_none() {
            names.extend(self.scope.iter().map(|(n, _)| n.clone()));
            names.extend(SPECIAL.iter().map(|n| n.to_string()));
            names.extend(crate::op::BUILTINS.iter().map(|(n, _)| n.to_string()));
        }
        let limit = name.chars().count().div_ceil(3).min(name.chars().count() - 1);
        names.into_iter().map(|n| (distance(name, &n), n)).filter(|(d, _)| *d <= limit).min().map(
            |(_, n)| match namespace {
                Some(alias) => format!("{alias}/{n}"),
                None => n,
            },
        )
    }

    fn args(&mut self, forms: &[Form]) -> Vec<Expr> {
        forms.iter().map(|form| self.expr(form, None)).collect()
    }

    fn list(
        &mut self,
        form: &Form,
        head: &Form,
        args: &[Form],
        target: Option<&Target>,
    ) -> ExprKind {
        // `((fn [x] ...) 1)`
        if head.list().and_then(|l| l.first()).and_then(Form::name) == Some("fn") {
            let Some(index) = self.fn_form(head, "fn") else { return ExprKind::Error };
            return self.call_local(form, index, args);
        }
        if let Kind::Keyword(field) = &head.kind {
            let args = self.args(args);
            let name = field.to_string();
            let Ok([record]) = <[Expr; 1]>::try_from(args) else {
                let message = format!("`{head}` needs one record");
                return self.report(Diagnostic::at(form.span, message, ""));
            };
            return ExprKind::Field(Box::new(record), name, head.span);
        }
        if head.list().is_some_and(|items| !items.is_empty()) {
            let callee = self.expr(head, None);
            return ExprKind::CallValue(Box::new(callee), self.args(args));
        }
        if head.symbol().is_none() {
            return self.report(Diagnostic::at(
                head.span,
                "expected a function to call",
                format!("this is {}", head.describe()),
            ));
        }
        if let Some(name) = head.name().filter(|n| SPECIAL.contains(n)) {
            return self.special(form, name, head.span, args, target);
        }
        if let Some(symbol) = head.symbol()
            && let Some(record) = symbol.name.strip_prefix("map->")
        {
            let symbol = Symbol { namespace: symbol.namespace.clone(), name: record.into() };
            if let Ok(Some(id)) = self.state.lookup(self.names(), &symbol, head.span)
                && self.is_record(id)
            {
                return self.make_from_map(form, head, id, args);
            }
        }
        match self.lookup(head) {
            Ok(Found::Make(maker)) => {
                if let Maker::Case(id, _) = maker {
                    self.deps.insert(id);
                    if self.is_flags(id) {
                        return self.make_flags(head, id, args);
                    }
                }
                let args = self.args(args);
                match self.arity(maker) {
                    Some(arity) if arity != args.len() => {
                        let mut diagnostic =
                            arity_error(form.span, &head.to_string(), arity, args.len());
                        if let Maker::Case(id, case) = maker {
                            let ty = self.state.type_of_def(id).named().unwrap().id;
                            diagnostic = diagnostic
                                .label(self.state.def(id).span, "defined here")
                                .note(self.state.case_example(ty, case, &head.to_string()));
                        }
                        self.report(diagnostic)
                    }
                    None if args.is_empty() => {
                        self.report(Diagnostic::at(form.span, "a tuple needs values", ""))
                    }
                    _ => ExprKind::Make(maker, shown(head), args),
                }
            }
            Ok(Found::Local(local)) => {
                self.capture(local);
                let callee = self.new_expr(head.span, ExprKind::Local(local));
                ExprKind::CallValue(Box::new(callee), self.args(args))
            }
            Ok(Found::Def(id)) if self.state.is_macro(id) => self.expansion(id, form, target),
            Ok(Found::Def(id)) if self.state.def(id).class == Class::Value => {
                self.deps.insert(id);
                let callee = self.value_def(head.span, id);
                let callee = self.new_expr(head.span, callee);
                ExprKind::CallValue(Box::new(callee), self.args(args))
            }
            Ok(Found::Builtin(builtin)) => self.builtin(form, head, builtin, args, target),
            Ok(Found::Lambda(index)) => self.call_local(form, index, args),
            Ok(Found::Def(id)) if self.state.is_function(id) => {
                let id = self.state.overload(id, args.len()).unwrap_or(id);
                self.deps.insert(id);
                let arity = self.state.arity(id);
                if args.len() > 2 && self.state.is_folded(id) {
                    let mut args = self.args(args).into_iter();
                    let mut result = args.next().unwrap();
                    for arg in args {
                        result = self.new_expr(form.span, ExprKind::CallDef(id, vec![result, arg]));
                    }
                    return result.kind;
                }
                if arity != args.len() {
                    let name = head.to_string();
                    let def = self.state.def(id);
                    let mut diagnostic = arity_error(form.span, &name, arity, args.len())
                        .label(def.span, "defined here");
                    if let Some(docs) = &def.docs {
                        diagnostic = diagnostic.note(docs.lines().next().unwrap_or(""));
                    }
                    self.args(args);
                    return self.report(diagnostic);
                }
                ExprKind::CallDef(id, self.args(args))
            }
            Ok(Found::Def(id)) if self.state.def(id).class == Class::Protocol => {
                self.args(args);
                let message = format!("`{head}` is a protocol, not a function");
                self.report(Diagnostic::at(head.span, message, ""))
            }
            Ok(Found::Def(_)) => {
                self.args(args);
                let mut diagnostic =
                    Diagnostic::at(head.span, format!("`{head}` is a type, not a function"), "");
                if matches!(self.lookup_name(&format!("->{head}"), head), Ok(Found::Make(_))) {
                    diagnostic = diagnostic.note(format!("`(->{head} ...)` constructs one"));
                }
                self.report(diagnostic)
            }
            Err(diagnostic) => {
                self.args(args);
                self.report(diagnostic)
            }
        }
    }

    fn lookup_name(&self, name: &str, form: &Form) -> Result<Found, Diagnostic> {
        let symbol = Symbol { namespace: None, name: name.into() };
        self.lookup(&Form::new(Kind::Symbol(symbol), form.span))
    }

    /// Resolves `(map->Item {:name value ...})`.
    fn make_from_map(&mut self, form: &Form, head: &Form, id: DefId, args: &[Form]) -> ExprKind {
        self.deps.insert(id);
        let [Form { kind: Kind::Map(entries), .. }] = args else {
            self.args(args);
            let message = format!("`{head}` needs a map of fields");
            return self.report(
                Diagnostic::at(form.span, message, "")
                    .note("it must be written out, as in `{:name value}`"),
            );
        };
        let ty = self.state.type_of_def(id);
        let state = self.state;
        let fields = state.record(&ty).unwrap();
        // Evaluate in the order written.
        let (mut bindings, mut found) = (Vec::new(), vec![None; fields.len()]);
        for entry in entries.chunks(2) {
            let value = self.expr(&entry[1], None);
            let Some(name) = field_name(&entry[0]) else {
                let message = "expected the name of a field, such as `:name`";
                self.diagnostics.push(Diagnostic::at(entry[0].span, message, ""));
                continue;
            };
            let Some(index) = fields.iter().position(|f| f.name == name) else {
                self.diagnostics.push(unknown_field(
                    &self.state.def(id).name,
                    &fields,
                    &name,
                    entry[0].span,
                ));
                continue;
            };
            let local = self.new_local("", entry[1].span, None);
            bindings.push((local, value));
            found[index] = Some((local, entry[1].span));
        }
        let missing: Vec<_> = (fields.iter().zip(&found))
            .filter(|(_, found)| found.is_none())
            .map(|(field, _)| format!("`:{}`", field.name))
            .collect();
        if !missing.is_empty() {
            if self.diagnostics.is_empty() {
                let message = format!("this `{ty}` has no {}", missing.join(", "));
                self.diagnostics.push(Diagnostic::at(args[0].span, message, ""));
            }
            return ExprKind::Error;
        }
        let args = (found.into_iter().flatten())
            .map(|(local, span)| self.new_expr(span, ExprKind::Local(local)))
            .collect();
        let make = ExprKind::Make(Maker::Case(id, 0), head.to_string(), args);
        let make = self.new_expr(form.span, make);
        ExprKind::Let(bindings, Box::new(make))
    }

    fn pattern(&mut self, form: &Form) -> Pattern {
        self.exprs += 1;
        let id = self.exprs - 1;
        let kind = self.pattern_kind(form).unwrap_or_else(|diagnostic| {
            self.diagnostics.push(diagnostic);
            PatternKind::Any
        });
        Pattern { id, span: form.span, kind }
    }

    fn pattern_kind(&mut self, form: &Form) -> Result<PatternKind, Diagnostic> {
        Ok(match &form.kind {
            Kind::Bool(value) => PatternKind::Bool(*value),
            Kind::Char(c) => PatternKind::Char(*c),
            Kind::Int(value) => PatternKind::Int(*value),
            Kind::String(text) => PatternKind::String((&**text).into()),
            Kind::Keyword(name) => PatternKind::Keyword(name.to_string().into()),
            Kind::Float(_) => {
                return Err(Diagnostic::at(form.span, "decimal numbers can't be patterns", "")
                    .note("compare with `=` or `<` instead"));
            }
            Kind::Symbol(_) if form.name() == Some("_") => PatternKind::Any,
            Kind::Symbol(_) => {
                if let Ok(Found::Make(maker)) = self.lookup(form)
                    && self.arity(maker) == Some(0)
                {
                    let message = format!("`{form}` is a case, so it can't be a new name");
                    return Err(Diagnostic::at(form.span, message, "")
                        .note(format!("write `({form})` to match it")));
                }
                let annotation = self.annotation(form);
                let Some(name) = self.binding_name(form) else { return Ok(PatternKind::Any) };
                let local = self.new_local(name, form.span, annotation);
                self.scope.push((name.to_owned(), Binding::Local(local)));
                PatternKind::Bind(local)
            }
            Kind::List(items) if items.first().is_some_and(|f| f.symbol().is_some()) => {
                let head = &items[0];
                let maker = match self.lookup(head) {
                    Ok(Found::Make(maker)) => Some(maker),
                    _ => None,
                };
                if let Some(Maker::Case(id, _)) = maker {
                    self.deps.insert(id);
                    if self.is_flags(id) {
                        return Err(flags_pattern(form.span));
                    }
                }
                let args = items[1..].iter().map(|form| self.pattern(form)).collect();
                let name = head.symbol().unwrap().name.to_string();
                PatternKind::Case(name, head.span, maker, args)
            }
            Kind::Map(entries) => {
                let mut fields: Vec<(String, Span, Pattern)> = Vec::new();
                for entry in entries.chunks(2) {
                    let Some(name) = field_name(&entry[0]) else {
                        let message = "expected the name of a field, such as `:name`";
                        return Err(Diagnostic::at(entry[0].span, message, ""));
                    };
                    fields.push((name, entry[0].span, self.pattern(&entry[1])));
                }
                PatternKind::Fields(fields)
            }
            Kind::List(items) if items.is_empty() => PatternKind::Any,
            _ => {
                let message = format!("{} can't be a pattern", form.describe());
                return Err(Diagnostic::at(form.span, message, ""));
            }
        })
    }

    /// Resolves the arms of a `match`, given as patterns and bodies.
    fn arm(
        &mut self,
        pattern: &Form,
        body: &[Form],
        span: Span,
        target: Option<&Target>,
    ) -> (Pattern, Expr) {
        let scope = self.scope.len();
        let pattern = self.pattern(pattern);
        let names: Vec<_> = self.scope[scope..].iter().map(|(name, _)| name.clone()).collect();
        if let Some(twice) = (1..names.len()).find(|i| names[..*i].contains(&names[*i])) {
            let message = format!("this pattern binds `{}` twice", names[twice]);
            self.diagnostics.push(Diagnostic::at(pattern.span, message, ""));
        }
        let body = self.body(body, span, target);
        self.scope.truncate(scope);
        (pattern, body)
    }

    fn call_local(&mut self, form: &Form, index: usize, args: &[Form]) -> ExprKind {
        let caller = *self.active.last().unwrap();
        self.captures[caller].1.insert(index);
        let args = self.args(args);
        // While a function's own body is resolved, its arity is checked by `infer`.
        if let Some(function) = &self.functions[index]
            && function.params.len() != args.len()
        {
            let (name, arity) = (function.name.clone(), function.params.len());
            return self.report(arity_error(form.span, &name, arity, args.len()));
        }
        ExprKind::CallLocal(index, args)
    }

    /// Resolves `(fn name? [params] body...)`.
    fn fn_form(&mut self, form: &Form, default_name: &str) -> Option<usize> {
        let mut rest = &form.list().unwrap()[1..];
        let mut own_name = None;
        if let Some(first) = rest.first().filter(|f| f.symbol().is_some()) {
            own_name = Some(self.binding_name(first)?);
            rest = &rest[1..];
        }
        match fn_syntax(form.span, rest) {
            Ok(syntax) => Some(self.lambda(own_name.unwrap_or(default_name), own_name, &syntax)),
            Err(diagnostic) => {
                self.diagnostics.push(diagnostic);
                None
            }
        }
    }

    /// Splits a binding vector into names and values.
    fn pairs<'f>(
        &mut self,
        form: &Form,
        args: &'f [Form],
        what: &str,
    ) -> Option<(Vec<Pair<'f>>, &'f [Form])> {
        let diagnostic = match args.split_first() {
            Some((Form { kind: Kind::Vector(items), .. }, body)) if items.len() % 2 == 0 => {
                return Some((items.chunks(2).map(|pair| (&pair[0], &pair[1])).collect(), body));
            }
            Some((Form { kind: Kind::Vector(items), .. }, _)) => {
                Diagnostic::at(items.last().unwrap().span, "this binding has no value", "")
            }
            _ => Diagnostic::at(form.span, format!("`{what}` needs a vector of bindings"), ""),
        };
        self.diagnostics.push(diagnostic);
        None
    }

    fn special(
        &mut self,
        form: &Form,
        name: &str,
        head: Span,
        args: &[Form],
        target: Option<&Target>,
    ) -> ExprKind {
        match name {
            "do" => self.body(args, form.span, target).kind,
            "if" => {
                let [condition, then, other] = args else {
                    return self.report(Diagnostic::at(
                        form.span,
                        "`if` needs a condition and two branches",
                        format!("found {} forms", args.len()),
                    ));
                };
                let condition = self.expr(condition, None);
                let then = self.expr(then, target);
                let other = self.expr(other, target);
                ExprKind::If(Box::new(condition), Box::new(then), Box::new(other), head)
            }
            "when" => {
                let Some((condition, body)) = args.split_first() else {
                    return self.report(Diagnostic::at(form.span, "`when` needs a condition", ""));
                };
                let condition = self.expr(condition, None);
                let then = self.then_unit(body, form.span, target);
                let other = self.new_expr(form.span, ExprKind::Unit);
                ExprKind::If(Box::new(condition), Box::new(then), Box::new(other), head)
            }
            "match" => {
                let Some((value, arms)) = args.split_first() else {
                    return self.report(Diagnostic::at(form.span, "`match` needs a value", ""));
                };
                let value = self.expr(value, None);
                if arms.is_empty() {
                    return self.report(Diagnostic::at(form.span, "`match` needs cases", ""));
                }
                if arms.len() % 2 == 1 {
                    let span = arms.last().unwrap().span;
                    return self.report(Diagnostic::at(span, "this pattern has no result", ""));
                }
                let arms = (arms.chunks(2))
                    .map(|arm| self.arm(&arm[0], &arm[1..], arm[1].span, target))
                    .collect();
                ExprKind::Match(Box::new(value), arms)
            }
            "if-let" | "when-let" => {
                let Some((pairs, body)) = self.pairs(form, args, name) else {
                    return ExprKind::Error;
                };
                let ([(pattern, value)], true) =
                    (&pairs[..], name == "when-let" || body.len() == 2)
                else {
                    let message = match name {
                        "if-let" => "`if-let` needs one binding and two branches",
                        _ => "`when-let` needs one binding",
                    };
                    return self.report(Diagnostic::at(form.span, message, ""));
                };
                let value = self.expr(value, None);
                let scope = self.scope.len();
                let inner = self.pattern(pattern);
                let then = match name {
                    "if-let" => self.expr(&body[0], target),
                    _ => self.then_unit(body, form.span, target),
                };
                self.scope.truncate(scope);
                let other = match name {
                    "if-let" => self.expr(&body[1], target),
                    _ => self.new_expr(form.span, ExprKind::Unit),
                };
                self.exprs += 2;
                let some = PatternKind::Case("some".into(), head, Some(Maker::Some), vec![inner]);
                let some = Pattern { id: self.exprs - 1, span: pattern.span, kind: some };
                let any = Pattern { id: self.exprs - 2, span: form.span, kind: PatternKind::Any };
                ExprKind::Match(Box::new(value), vec![(some, then), (any, other)])
            }
            "?" => {
                let (value, convert) = match args {
                    [value] => (value, None),
                    [value, convert] => (value, Some(convert)),
                    _ => {
                        let message = "`?` needs a value, and possibly a function for its error";
                        return self.report(Diagnostic::at(form.span, message, ""));
                    }
                };
                // It returns from the function around the forms that it is in.
                let forms = self.active.iter().rev().take_while(|f| self.inner.contains_key(f));
                let forms: Vec<_> = forms.copied().collect();
                if self.is_value && self.active.len() == 1 + forms.len() {
                    self.expr(value, None);
                    return self.report(Diagnostic::at(
                        form.span,
                        "`?` can only be used in a function",
                        "there is nothing to return from",
                    ));
                }
                self.inner.extend(forms.into_iter().map(|form| (form, true)));
                let value = self.expr(value, None);
                let convert = convert.map(|convert| {
                    let scope = self.scope.len();
                    let local = self.new_local("(error)", convert.span, None);
                    self.scope.push(("(error)".into(), Binding::Local(local)));
                    let symbol = Symbol { namespace: None, name: "(error)".into() };
                    let error = Form::new(Kind::Symbol(symbol), convert.span);
                    let call = Kind::List([convert.clone(), error].into_iter().collect());
                    let call = self.expr(&Form::new(call, convert.span), None);
                    self.scope.truncate(scope);
                    (local, Box::new(call))
                });
                ExprKind::Try(Box::new(value), convert, head)
            }
            "and" | "or" => {
                let Some((first, rest)) = args.split_first() else {
                    return ExprKind::Bool(name == "and");
                };
                let first_expr = self.expr(first, None);
                let Some(_) = rest.first() else {
                    // Still require a `bool`.
                    let constant = self.new_expr(first.span, ExprKind::Bool(true));
                    let other = self.new_expr(first.span, ExprKind::Bool(false));
                    return ExprKind::If(
                        Box::new(first_expr),
                        Box::new(constant),
                        Box::new(other),
                        head,
                    );
                };
                let kind = self.special(form, name, head, rest, None);
                let rest = self.new_expr(rest[0].span.to(rest[rest.len() - 1].span), kind);
                let constant = self.new_expr(first.span, ExprKind::Bool(name == "or"));
                let (then, other) = if name == "and" { (rest, constant) } else { (constant, rest) };
                ExprKind::If(Box::new(first_expr), Box::new(then), Box::new(other), head)
            }
            "cond" => {
                let [condition, value, rest @ ..] = args else {
                    let diagnostic = match args {
                        [] => {
                            Diagnostic::at(form.span, "`cond` must end with an `:else` branch", "")
                        }
                        _ => Diagnostic::at(args[0].span, "this `cond` branch has no value", ""),
                    };
                    return self.report(diagnostic);
                };
                if matches!(&condition.kind, Kind::Keyword(k) if *k.name == *"else") {
                    let value = self.expr(value, target);
                    if let Some(extra) = rest.first() {
                        return self.report(Diagnostic::at(
                            extra.span,
                            "nothing can follow `:else`",
                            "",
                        ));
                    }
                    return value.kind;
                }
                let condition = self.expr(condition, None);
                let value = self.expr(value, target);
                let kind = self.special(form, name, head, rest, target);
                let rest = self.new_expr(rest.first().map_or(form.span, |f| f.span), kind);
                ExprKind::If(Box::new(condition), Box::new(value), Box::new(rest), head)
            }
            "let" | "loop" => {
                let Some((pairs, body)) = self.pairs(form, args, name) else {
                    return ExprKind::Error;
                };
                let scope = self.scope.len();
                let mut bindings = Vec::new();
                for (binding, value) in pairs {
                    let is_fn =
                        value.list().and_then(|l| l.first()).and_then(Form::name) == Some("fn");
                    let Some(local_name) = self.binding_name(binding) else {
                        self.expr(value, None);
                        continue;
                    };
                    if is_fn && name == "let" {
                        if let Err(diagnostic) = no_mark(binding) {
                            self.diagnostics.push(diagnostic);
                        }
                        if let Some(index) = self.fn_form(value, local_name) {
                            self.scope.push((local_name.to_owned(), Binding::Lambda(index)));
                        }
                        continue;
                    }
                    let annotation = self.annotation(binding);
                    let value = self.expr(value, None);
                    let local = self.new_local(local_name, binding.span, annotation);
                    self.scope.push((local_name.to_owned(), Binding::Local(local)));
                    bindings.push((local, value));
                }
                let kind = if name == "let" {
                    let body = self.body(body, form.span, target);
                    ExprKind::Let(bindings, Box::new(body))
                } else {
                    self.loops += 1;
                    let id = self.loops - 1;
                    let params: Vec<_> = bindings.iter().map(|(local, _)| *local).collect();
                    let ends = target.is_some_and(|target| target.ends);
                    let target = Target { id, params: params.clone(), ends, is_deferred: false };
                    let body = self.body(body, form.span, Some(&target));
                    ExprKind::Loop(id, params, bindings, Box::new(body))
                };
                self.scope.truncate(scope);
                kind
            }
            "recur" => {
                let args = self.args(args);
                let Some(target) = target else {
                    return self.report(
                        Diagnostic::at(
                            form.span,
                            "`recur` isn't in tail position",
                            "more work follows this",
                        )
                        .note("`recur` must be the last thing a `loop` or function does"),
                    );
                };
                if target.is_deferred {
                    let message = "`recur` can't go back over a `defer`";
                    return self
                        .report(Diagnostic::at(form.span, message, "").note(
                            "each round would need its own cleanup: call a function with it",
                        ));
                }
                if target.params.len() != args.len() {
                    let message = format!(
                        "`recur` needs {}, found {}",
                        count(target.params.len(), "value"),
                        args.len()
                    );
                    return self.report(Diagnostic::at(form.span, message, ""));
                }
                self.used_loops.insert(target.id);
                ExprKind::Recur(target.id, target.params.clone(), args)
            }
            "defer" => self
                .report(Diagnostic::at(form.span, "`defer` can't be used here", "").note(
                "it is for the body of a function, where what follows it is the last thing that \
                     the function does",
            )),
            "fn" => {
                let Some(index) = self.fn_form(form, "fn") else { return ExprKind::Error };
                let user = *self.active.last().unwrap();
                self.captures[user].1.insert(index);
                ExprKind::LocalFunction(index)
            }
            "quote" | "syntax-quote" => self.quoted(form, name, args),
            "unquote" | "unquote-splicing" => {
                let prefix = if name == "unquote" { "~" } else { "~@" };
                let message = format!("`{prefix}` is only allowed in a syntax quote");
                self.report(Diagnostic::at(form.span, message, ""))
            }
            _ => self.report(Diagnostic::at(
                form.span,
                format!("`{name}` is only allowed at the top level"),
                "",
            )),
        }
    }

    /// A body evaluated for its effects.
    fn then_unit(&mut self, body: &[Form], span: Span, target: Option<&Target>) -> Expr {
        if let Some(expr) = self.deferring(body, span, target, Self::then_unit) {
            return expr;
        }
        // What has no value can stay in tail position.
        if body.last().is_some_and(has_no_value) {
            return self.body(body, span, target);
        }
        let mut all: Vec<_> = body.iter().map(|form| self.expr(form, None)).collect();
        let unit = self.new_expr(span, ExprKind::Unit);
        match all.is_empty() {
            true => unit,
            false => self.new_expr(span, ExprKind::Do(std::mem::take(&mut all), Box::new(unit))),
        }
    }

    fn builtin(
        &mut self,
        form: &Form,
        head: &Form,
        builtin: Builtin,
        args: &[Form],
        target: Option<&Target>,
    ) -> ExprKind {
        let name = shown(head);
        if let (Builtin::Assoc, [record, pairs @ ..]) = (builtin, args)
            && pairs.first().is_some_and(|key| matches!(key.kind, Kind::Keyword(_)))
        {
            let record = self.expr(record, None);
            let mut fields = Vec::new();
            for pair in pairs.chunks(2) {
                let (Some(field), [_, value]) = (field_name(&pair[0]), pair) else {
                    let message = "expected a field and its new value";
                    return self.report(Diagnostic::at(pair[0].span, message, ""));
                };
                fields.push((field, pair[0].span, self.expr(value, None)));
            }
            return ExprKind::Update(Box::new(record), fields);
        }
        if let Builtin::Swap = builtin {
            return self.swap(form, head, args);
        }
        if let Builtin::Atomic = builtin {
            let body = self.body(args, form.span, target);
            return ExprKind::Steady(Box::new(body), head.span, ATOMIC_IS_STEADY);
        }
        if let Builtin::Dyn = builtin {
            return self.dynamic(form, args);
        }
        if let Builtin::WithRedefs = builtin {
            return self.with_redefs(form, args);
        }
        if let Builtin::Spawn = builtin {
            // Here `?` ends only the task.
            let params = Form::new(Kind::Vector(Vec::new()), form.span);
            let index = self.lambda("spawn", None, &FnSyntax { params: &params, body: args });
            self.captures[*self.active.last().unwrap()].1.insert(index);
            let body = self.new_expr(form.span, ExprKind::LocalFunction(index));
            return self.library_call(form.span, "spawn*", vec![body]).kind;
        }
        if let Builtin::WithScope = builtin {
            return self.call_with_body(form, "with-scope*", args);
        }
        if let Builtin::Par = builtin {
            return self.par(form, args, target);
        }
        if let Builtin::Select = builtin {
            return self.select(form, args, target);
        }
        if let Builtin::Assert = builtin {
            // The message is only for whoever reads the source or the explanation of a trap.
            if let Some(message) = args.get(1).filter(|a| !matches!(a.kind, Kind::String(_))) {
                let text = "the message of `assert` must be a literal string";
                return self.report(Diagnostic::at(message.span, text, ""));
            }
            if let [condition] | [condition, _] = args {
                let condition = self.expr(condition, None);
                return ExprKind::Op(Op::Assert, name.clone(), head.span, vec![condition]);
            }
            let message = format!("`{name}` needs a condition and maybe a message");
            return self.report(Diagnostic::at(form.span, message, ""));
        }
        let args = self.args(args);
        let wrong = |arity: &str| {
            let message = format!("`{name}` needs {arity}, found {}", args.len());
            Diagnostic::at(form.span, message, "")
        };
        let op = |op: Op, args| ExprKind::Op(op, name.clone(), head.span, args);
        if let Builtin::Exact(op, _) | Builtin::Fold(op) = builtin
            && op.collection().is_some()
        {
            self.uses_collections();
        }
        match (builtin, args.len()) {
            (Builtin::Exact(o, arity), n) if n == arity => op(o, args),
            (Builtin::Exact(_, arity), _) => self.report(wrong(&count(arity, "argument"))),
            (Builtin::Assoc, n) if n >= 3 && n % 2 == 1 => {
                self.uses_collections();
                let mut args = args.into_iter();
                let mut result = args.next().unwrap();
                while let (Some(key), Some(value)) = (args.next(), args.next()) {
                    let kind = op(Op::Assoc, vec![result, key, value]);
                    result = self.new_expr(form.span, kind);
                }
                result.kind
            }
            (Builtin::Assoc, _) => self.report(
                wrong("a collection with keys and values")
                    .note("as in `(assoc item :name value)` or `(assoc items 0 value)`"),
            ),
            (Builtin::Get, 2 | 3) => {
                self.uses_collections();
                let mut args = args.into_iter();
                let found = op(Op::Get, args.by_ref().take(2).collect());
                let Some(other) = args.next() else { return found };
                // Everything is evaluated before the choice, as for any function.
                let [local, value] = [(); 2].map(|()| self.new_local("", form.span, None));
                let absent = self.new_local("", other.span, None);
                let absent_value = self.new_expr(other.span, ExprKind::Local(absent));
                let found = self.new_expr(form.span, found);
                let bindings = vec![(local, found), (absent, other)];
                let found = self.new_expr(form.span, ExprKind::Local(local));
                let present = self.new_expr(form.span, ExprKind::Local(value));
                self.exprs += 3;
                let pattern = |id, kind| Pattern { id, span: form.span, kind };
                let bind = pattern(self.exprs - 1, PatternKind::Bind(value));
                let some =
                    PatternKind::Case("some".into(), head.span, Some(Maker::Some), vec![bind]);
                let arms = vec![
                    (pattern(self.exprs - 2, some), present),
                    (pattern(self.exprs - 3, PatternKind::Any), absent_value),
                ];
                let choice = self.new_expr(form.span, ExprKind::Match(Box::new(found), arms));
                ExprKind::Let(bindings, Box::new(choice))
            }
            (Builtin::Get, _) => self.report(wrong("2 or 3 arguments")),
            (Builtin::Array, _) => ExprKind::Array(args),
            (Builtin::Str, _) => op(Op::Str, args),
            (Builtin::Print(function, how), _) => {
                let text = |this: &mut Self, text: &str| {
                    this.new_expr(form.span, ExprKind::String(text.into()))
                };
                let mut parts = Vec::new();
                for arg in args {
                    if !parts.is_empty() {
                        parts.push(text(self, " "));
                    }
                    parts.push(match how {
                        Printed::Source => self.library_call(arg.span, "pr-str", vec![arg]),
                        _ => arg,
                    });
                }
                if how != Printed::Text {
                    parts.push(text(self, "\n"));
                }
                let text = self.new_expr(form.span, op(Op::Str, parts));
                self.library_call(form.span, function, vec![text]).kind
            }
            (
                Builtin::Make(_)
                | Builtin::Swap
                | Builtin::Assert
                | Builtin::Dyn
                | Builtin::WithRedefs
                | Builtin::Atomic
                | Builtin::Spawn
                | Builtin::WithScope
                | Builtin::Par
                | Builtin::Select,
                _,
            ) => unreachable!("handled before"),
            (Builtin::Minus, 1) => op(Op::Neg, args),
            (Builtin::Minus, 0) => self.report(wrong("at least 1 argument")),
            (Builtin::Fold(_) | Builtin::Chain(_), 0 | 1) => {
                self.report(wrong("at least 2 arguments"))
            }
            (Builtin::Minus, _) => self.fold(Op::Sub, op, args),
            (Builtin::Fold(o), _) => self.fold(o, op, args),
            (Builtin::Chain(o), 2) => op(o, args),
            (Builtin::Chain(o), _) => {
                // Evaluate every operand once, then compare neighbours.
                let mut bindings = Vec::new();
                for arg in args {
                    let local = self.new_local("", arg.span, None);
                    bindings.push((local, arg));
                }
                let mut result: Option<Expr> = None;
                for pair in (0..bindings.len() - 1).rev() {
                    let operands = [pair, pair + 1].map(|i| {
                        let (local, span) = (bindings[i].0, bindings[i].1.span);
                        self.new_expr(span, ExprKind::Local(local))
                    });
                    let compare = self.new_expr(form.span, op(o, operands.into()));
                    result = Some(match result {
                        None => compare,
                        Some(rest) => {
                            let no = self.new_expr(form.span, ExprKind::Bool(false));
                            let kind = ExprKind::If(
                                Box::new(compare),
                                Box::new(rest),
                                Box::new(no),
                                head.span,
                            );
                            self.new_expr(form.span, kind)
                        }
                    });
                }
                ExprKind::Let(bindings, Box::new(result.unwrap()))
            }
            (Builtin::With(o, n), 1) => {
                let n = self.new_expr(head.span, ExprKind::Int(n));
                op(o, args.into_iter().chain([n]).collect())
            }
            (Builtin::Zero(o), 1) => {
                let zero = self.new_expr(head.span, ExprKind::Int(0));
                op(o, args.into_iter().chain([zero]).collect())
            }
            (Builtin::Not, 1) => {
                let [yes, no] = [false, true].map(|b| self.new_expr(form.span, ExprKind::Bool(b)));
                let arg = args.into_iter().next().unwrap();
                ExprKind::If(Box::new(arg), Box::new(yes), Box::new(no), head.span)
            }
            (Builtin::With(..) | Builtin::Zero(_) | Builtin::Not, _) => {
                self.report(wrong("1 argument"))
            }
        }
    }

    /// The library must compile the functions that implement collections before those that
    /// use them.
    fn uses_collections(&mut self) {
        if self.ns == CORE && self.state.library == 0 {
            let implementations = self.state.implementations_of_collections();
            self.deps.extend(implementations);
        }
    }

    /// Resolves `(swap! atom f args...)`. Everything but the call of `f` comes first, since
    /// the atom can't be used while its value is taken out.
    /// Evaluates several expressions at the same time, each in a task. These belong to a scope
    /// that ends before the body begins.
    fn par(&mut self, form: &Form, args: &[Form], target: Option<&Target>) -> ExprKind {
        let Some((pairs, body)) = self.pairs(form, args, "par") else { return ExprKind::Error };
        if pairs.is_empty() {
            return self.body(body, form.span, target).kind;
        }
        let before = self.together.len();
        let mut names = Vec::new();
        for (binding, _) in &pairs {
            let Some(name) = self.binding_name(binding) else { return ExprKind::Error };
            if self.together[before..].iter().any(|other| other == name) {
                let message = format!("`par` binds `{name}` twice");
                self.diagnostics.push(Diagnostic::at(binding.span, message, ""));
            }
            self.together.push(name.to_owned());
            names.push((name, binding.span));
        }
        let span = form.span;
        let (index, is_left) = self.inner("par", span, |this| {
            let group = this.new_local("", span, None);
            let read = |this: &mut Self, local| this.new_expr(span, ExprKind::Local(local));
            let count = this.new_expr(span, ExprKind::Int(pairs.len() as i128));
            let mut bindings = vec![(group, this.library_call(span, "par-group", vec![count]))];
            let mut tasks = Vec::new();
            for (binding, value) in &pairs {
                let (index, can_fail) = this.inner("par", value.span, |this| {
                    let annotation = this.annotation(binding);
                    let kind = this.expr(value, None);
                    match annotation {
                        Some(ty) => {
                            this.new_expr(value.span, ExprKind::Ascribe(ty, Box::new(kind)))
                        }
                        None => kind,
                    }
                });
                let function = this.new_expr(value.span, ExprKind::LocalFunction(index));
                let args = vec![read(this, group), function];
                let name = if can_fail { "par-try" } else { "par-start" };
                let task = this.new_local("", value.span, None);
                bindings.push((task, this.library_call(value.span, name, args)));
                tasks.push((task, can_fail, value.span));
            }
            let args = vec![read(this, group)];
            let mut steps = vec![this.library_call(span, "par-wait", args)];
            let result = |this: &mut Self, (task, can_fail, span): (LocalId, bool, Span)| {
                let args = vec![read(this, task)];
                let value = this.library_call(span, "join", args);
                match can_fail {
                    true => this.new_expr(span, ExprKind::Left(Box::new(value))),
                    false => value,
                }
            };
            for (task, _, span) in &tasks {
                let args = vec![read(this, *task)];
                steps.push(this.library_call(*span, "par-check", args));
            }
            // The first in the source that has failed counts.
            for task in tasks.iter().filter(|(_, can_fail, _)| *can_fail) {
                let args = vec![read(this, task.0)];
                let has_failed = this.library_call(span, "par-failed?", args);
                let failure = result(this, *task);
                let units = [0; 2].map(|_| this.new_expr(span, ExprKind::Unit));
                let [then, other] = units.map(Box::new);
                let then = this.new_expr(span, ExprKind::Do(vec![failure], then));
                let check = ExprKind::If(Box::new(has_failed), Box::new(then), other, span);
                steps.push(this.new_expr(span, check));
            }
            let results = tasks.into_iter().map(|task| result(this, task)).collect();
            let results = ExprKind::Make(Maker::Tuple, "tuple".into(), results);
            let results = this.new_expr(span, results);
            let end = this.new_expr(span, ExprKind::Do(steps, Box::new(results)));
            this.new_expr(span, ExprKind::Let(bindings, Box::new(end)))
        });
        self.together.truncate(before);
        let all = self.new_expr(span, ExprKind::LocalFunction(index));
        let mut results = self.library_call(span, "par*", vec![all]);
        if is_left {
            results = self.new_expr(span, ExprKind::Left(Box::new(results)));
        }
        let scope = self.scope.len();
        let mut parts = Vec::new();
        for (name, span) in names {
            let local = self.new_local(name, span, None);
            self.scope.push((name.to_owned(), Binding::Local(local)));
            self.exprs += 1;
            parts.push(Pattern { id: self.exprs - 1, span, kind: PatternKind::Bind(local) });
        }
        let kind = PatternKind::Case("tuple".into(), span, Some(Maker::Tuple), parts);
        let body = self.body(body, span, target);
        self.scope.truncate(scope);
        self.exprs += 1;
        let pattern = Pattern { id: self.exprs - 1, span, kind };
        ExprKind::Match(Box::new(results), vec![(pattern, body)])
    }

    /// Evaluates the values of the clauses at the same time until one is done, and then what
    /// follows that one.
    fn select(&mut self, form: &Form, args: &[Form], target: Option<&Target>) -> ExprKind {
        let is_default =
            |form: &Form| matches!(&form.kind, Kind::Keyword(k) if *k.name == *"default");
        let (clauses, default) = match args {
            [clauses @ .., mark, default] if clauses.len() % 2 == 0 && is_default(mark) => {
                (clauses, Some(default))
            }
            _ => (args, None),
        };
        if clauses.is_empty() || clauses.len() % 2 != 0 {
            let message = "`select` needs pairs of an operation and what follows it";
            return self.report(
                Diagnostic::at(form.span, message, "")
                    .note("such as `(select [items (read! reader)] (use items) ...)`"),
            );
        }
        let span = form.span;
        let read = |this: &mut Self, local| {
            this.capture(local);
            this.new_expr(span, ExprKind::Local(local))
        };
        let group = self.new_local("", span, None);
        let mut bindings = vec![(group, self.library_call(span, "select-group", Vec::new()))];
        let mut all = Vec::new();
        for clause in clauses.chunks(2) {
            let Kind::Vector(items) = &clause[0].kind else {
                let label = format!("this is {}", clause[0].describe());
                let message = "expected a vector with a name and an operation";
                return self.report(Diagnostic::at(clause[0].span, message, label));
            };
            let [binding, value] = &items[..] else {
                let message = "expected a vector with one name and one operation";
                return self.report(Diagnostic::at(clause[0].span, message, ""));
            };
            let Some(name) = self.binding_name(binding) else { return ExprKind::Error };
            let cell = self.new_local("", value.span, None);
            bindings.push((cell, self.library_call(value.span, "select-cell", Vec::new())));
            all.push((name, binding, value, &clause[1], cell));
        }
        let around = *self.active.last().unwrap();
        let mut fails = Vec::new();
        let (index, _) = self.inner("select", span, |this| {
            let mut steps = Vec::new();
            for (number, (_, binding, value, _, cell)) in all.iter().enumerate() {
                let (index, can_fail) = this.inner("select", value.span, |this| {
                    let annotation = this.annotation(binding);
                    let expr = this.expr(value, None);
                    match annotation {
                        Some(ty) => {
                            this.new_expr(value.span, ExprKind::Ascribe(ty, Box::new(expr)))
                        }
                        None => expr,
                    }
                });
                if can_fail {
                    // Its result is only looked at after the scope.
                    this.functions[index].as_mut().unwrap().leaves = Some(around);
                }
                fails.push(can_fail);
                let function = this.new_expr(value.span, ExprKind::LocalFunction(index));
                let number = this.new_expr(span, ExprKind::Int(number as i128));
                let args = vec![read(this, group), number, read(this, *cell), function];
                steps.push(this.library_call(value.span, "select-start", args));
            }
            let end = match default {
                Some(_) => this.new_expr(span, ExprKind::Unit),
                None => {
                    let args = vec![read(this, group)];
                    this.library_call(span, "select-wait", args)
                }
            };
            this.new_expr(span, ExprKind::Do(steps, Box::new(end)))
        });
        let run = self.new_expr(span, ExprKind::LocalFunction(index));
        let run = self.library_call(span, "select*", vec![run]);
        let mut result = default.map(|form| self.expr(form, target));
        for (number, ((name, _, value, body, cell), can_fail)) in
            all.into_iter().zip(fails).enumerate().rev()
        {
            let args = vec![read(self, cell)];
            let mut taken = self.library_call(value.span, "select-take", args);
            if can_fail {
                taken = self.new_expr(value.span, ExprKind::Left(Box::new(taken)));
            }
            let scope = self.scope.len();
            let local = self.new_local(name, value.span, None);
            self.scope.push((name.to_owned(), Binding::Local(local)));
            let body = self.expr(body, target);
            self.scope.truncate(scope);
            let clause = ExprKind::Let(vec![(local, taken)], Box::new(body));
            let clause = self.new_expr(span, clause);
            result = Some(match result {
                None => clause,
                Some(other) => {
                    let args = vec![read(self, group)];
                    let first = self.library_call(span, "select-first", args);
                    let number = self.new_expr(span, ExprKind::Int(number as i128));
                    let is_first = ExprKind::Op(Op::Eq, "=".into(), span, vec![first, number]);
                    let is_first = self.new_expr(span, is_first);
                    let kind =
                        ExprKind::If(Box::new(is_first), Box::new(clause), Box::new(other), span);
                    self.new_expr(span, kind)
                }
            });
        }
        let body = ExprKind::Do(vec![run], Box::new(result.expect("there is a clause")));
        let body = self.new_expr(span, body);
        ExprKind::Let(bindings, Box::new(body))
    }

    fn swap(&mut self, form: &Form, head: &Form, args: &[Form]) -> ExprKind {
        let [atom, function, rest @ ..] = args else {
            self.args(args);
            let message = format!("`swap!` needs an atom and a function, found {}", args.len());
            return self.report(Diagnostic::at(form.span, message, ""));
        };
        let scope = self.scope.len();
        let mut bindings = Vec::new();
        let mut bind = |this: &mut Self, form: &Form, name: &str| {
            let value = this.expr(form, None);
            let local = this.new_local("", form.span, None);
            bindings.push((local, value, name.to_owned()));
            let symbol = Symbol { namespace: None, name: name.into() };
            Form::new(Kind::Symbol(symbol), form.span)
        };
        bind(self, atom, "(atom)");
        // What can be called without making a function value is.
        let is_direct = match &function.kind {
            _ if !function.meta.is_empty() => false,
            Kind::Symbol(_) => {
                !matches!(self.lookup(function), Ok(Found::Def(id)) if self.state.is_macro(id))
                    && self.lookup(function).is_ok()
            }
            Kind::Keyword(_) => true,
            Kind::List(items) => items.first().and_then(Form::name) == Some("fn"),
            _ => false,
        };
        let mut call = vec![match is_direct {
            true => function.clone(),
            false => bind(self, function, "(function)"),
        }];
        let taken = Symbol { namespace: None, name: "(taken)".into() };
        call.push(Form::new(Kind::Symbol(taken), atom.span));
        for (i, arg) in rest.iter().enumerate() {
            call.push(bind(self, arg, &format!("(arg {i})")));
        }
        let atom_local = bindings[0].0;
        let mut all = Vec::new();
        for (local, value, name) in bindings {
            self.scope.push((name, Binding::Local(local)));
            all.push((local, value));
        }
        let op = |this: &mut Self, op: Op, rest: Option<Expr>| {
            let read = this.new_expr(atom.span, ExprKind::Local(atom_local));
            let args = [read].into_iter().chain(rest).collect();
            ExprKind::Op(op, "swap!".into(), head.span, args)
        };
        let take = op(self, Op::AtomTake, None);
        let take = self.new_expr(atom.span, take);
        let taken = self.new_local("", atom.span, None);
        self.scope.push(("(taken)".into(), Binding::Local(taken)));
        all.push((taken, take));
        let call = self.expr(&Form::new(Kind::List(call), function.span), None);
        let call = self
            .new_expr(function.span, ExprKind::Steady(Box::new(call), head.span, SWAP_IS_STEADY));
        self.scope.truncate(scope);
        let put = op(self, Op::AtomPut, Some(call));
        let put = self.new_expr(form.span, put);
        ExprKind::Let(all, Box::new(put))
    }

    /// Resolves `(dyn Protocol value)`, which makes a record of functions that hold the value.
    fn dynamic(&mut self, form: &Form, args: &[Form]) -> ExprKind {
        let [protocol, value] = args else {
            let message = format!("`dyn` needs a protocol and a value, found {}", args.len());
            return self.report(Diagnostic::at(form.span, message, "such as `(dyn Show item)`"));
        };
        let value = self.expr(value, None);
        let found = dynamic_type(self.state, self.names(), protocol);
        let (protocol, id) = match found {
            Ok(found) => found,
            Err(diagnostic) => return self.report(diagnostic),
        };
        self.deps.extend([protocol, id]);
        let Some(DefKind::Protocol { methods }) = &self.state.def(protocol).kind else {
            unreachable!("it has a type for its values")
        };
        let local = self.new_local(DYNAMIC, value.span, None);
        let methods = methods.values().map(|method| self.method_of(*method, local, form.span));
        let methods = methods.collect();
        let make = ExprKind::Make(Maker::Case(id, 0), "dyn".into(), methods);
        let make = self.new_expr(form.span, make);
        ExprKind::Let(vec![(local, value)], Box::new(make))
    }

    /// A function that calls a method with a value and its own parameters.
    fn method_of(&mut self, method: DefId, value: LocalId, span: Span) -> Expr {
        self.deps.insert(method);
        let user = *self.active.last().unwrap();
        let index = self.functions.len();
        self.functions.push(None);
        self.captures.push(Default::default());
        self.active.push(index);
        self.capture(value);
        let count = self.state.arity(method) - 1;
        let params: Vec<_> = (0..count).map(|_| self.new_local("", span, None)).collect();
        let args = [value].into_iter().chain(params.iter().copied());
        let args: Vec<_> = args.map(|arg| self.new_expr(span, ExprKind::Local(arg))).collect();
        let body = self.new_expr(span, ExprKind::CallDef(method, args));
        self.active.pop();
        let name = self.state.def(method).name.clone();
        self.functions[index] = Some(Lambda::outermost(&name, params, body, span));
        self.captures[user].1.insert(index);
        self.new_expr(span, ExprKind::LocalFunction(index))
    }

    /// Resolves `(with-redefs [import function ...] body...)`. The functions are evaluated
    /// first. The body is a function of its own, so nothing can leave it without putting
    /// back what was there before.
    fn with_redefs(&mut self, form: &Form, args: &[Form]) -> ExprKind {
        let Some((pairs, body)) = self.pairs(form, args, "with-redefs") else {
            return ExprKind::Error;
        };
        let mut bindings = Vec::new();
        let mut replaced = Vec::new();
        for (name, value) in pairs {
            let found = match name.symbol().is_some().then(|| self.lookup(name)) {
                Some(Err(diagnostic)) => {
                    self.diagnostics.push(diagnostic);
                    continue;
                }
                Some(Ok(Found::Def(id))) => Some(id),
                _ => None,
            };
            let import = found.filter(|id| self.state.import(*id).is_some());
            let Some(import) = import else {
                let message = "`with-redefs` can only replace an import";
                let label = "this isn't a function of a WIT interface";
                self.diagnostics.push(Diagnostic::at(name.span, message, label));
                continue;
            };
            let held = self.state.replacements[&import];
            self.deps.extend([import, held]);
            let value_span = value.span;
            let value = self.expr(value, None);
            let local = self.new_local("", value_span, None);
            bindings.push((local, value));
            replaced.push((held, local, value_span));
        }
        let mut old = Vec::new();
        for (held, local, span) in replaced {
            let new = self.new_expr(span, ExprKind::Local(local));
            let new = ExprKind::Make(Maker::Some, "some".into(), vec![new]);
            let new = self.new_expr(span, new);
            let before = self.new_expr(span, ExprKind::Replace(held, Box::new(new)));
            let local = self.new_local("", span, None);
            bindings.push((local, before));
            old.push((held, local, span));
        }
        let (body, is_left) =
            self.inner("with-redefs", form.span, |this| this.body(body, form.span, None));
        // This also runs if the body is cancelled.
        let (restore, _) = self.inner(crate::emit::RESTORE, form.span, |this| {
            let mut restored = Vec::new();
            for (held, local, span) in old.into_iter().rev() {
                this.capture(local);
                let before = this.new_expr(span, ExprKind::Local(local));
                restored.push(this.new_expr(span, ExprKind::Replace(held, Box::new(before))));
            }
            let unit = this.new_expr(form.span, ExprKind::Unit);
            this.new_expr(form.span, ExprKind::Do(restored, Box::new(unit)))
        });
        let functions =
            [body, restore].map(|index| self.new_expr(form.span, ExprKind::LocalFunction(index)));
        let call = ExprKind::Op(Op::Finally, "with-redefs".into(), form.span, functions.into());
        let call = self.new_expr(form.span, call);
        let last = match is_left {
            true => self.new_expr(form.span, ExprKind::Left(Box::new(call))),
            false => call,
        };
        ExprKind::Let(bindings, Box::new(last))
    }

    fn fold(&mut self, o: Op, op: impl Fn(Op, Vec<Expr>) -> ExprKind, args: Vec<Expr>) -> ExprKind {
        let start = args[0].span;
        let mut args = args.into_iter();
        let mut left = args.next().unwrap();
        let last = args.next_back().unwrap();
        for arg in args {
            let span = start.to(arg.span);
            left = self.new_expr(span, op(o, vec![left, arg]));
        }
        op(o, vec![left, last])
    }
}

enum Found {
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

/// Whether the value of a form is always `unit`, or it has none, as far as its head tells.
fn has_no_value(form: &Form) -> bool {
    let Some([head, rest @ ..]) = form.list() else { return false };
    match head.name() {
        Some("recur" | "when" | "when-let") => true,
        Some("do" | "let") => rest.last().is_some_and(has_no_value),
        _ => false,
    }
}

/// How messages name what a symbol stands for.
fn shown(form: &Form) -> String {
    form.symbol().and_then(core_name).map_or_else(|| form.to_string(), str::to_owned)
}

/// The field that a keyword names.
/// Says that flags have no parts that a pattern could name.
pub(crate) fn flags_pattern(span: Span) -> Diagnostic {
    Diagnostic::at(span, "flags can't be matched", "")
        .note("`(:name flags)` tells whether a flag is there, and `=` compares all of them")
}

fn field_name(form: &Form) -> Option<String> {
    match &form.kind {
        Kind::Keyword(name) => Some(name.to_string()),
        _ => None,
    }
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
fn distance(a: &str, b: &str) -> usize {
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
