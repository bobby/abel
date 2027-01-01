//! Turns forms into expressions whose names are resolved, expanding macros on the way.
//! Short forms such as `and` and `cond` are built in, and expanded here too.

mod names;
mod special;
mod types;

use self::names::{Found, shown};
pub(crate) use self::names::{arity_error, count, qualified_name, unknown_field};
use self::types::dynamic_type;
pub(crate) use self::types::{
    DYNAMIC, SELF, Vars, annotation_form, is_type_variable, parse_part, parse_type,
    suspending_result, type_variables,
};
use crate::expand::{Expander, Expansion, endless, explain_expansion};
use crate::ir::LoopId;
use crate::library::{CORE, is_bundled};
use crate::modes::{Declared, Mark, Modes, mark, no_mark};
use crate::op::{Builtin, Maker, Op, Printed, builtin, internal};
use crate::quote::core_name;
use crate::state::{Class, DefKind, Dynamic, Field, INSIDE, Scope, State, TypeKind};
use crate::types::{Con, Prim, Type};
use crate::{DefId, LocalId};
use abel_syntax::{Diagnostic, Form, Kind, Span, Symbol};
use serde::{Deserialize, Serialize};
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
    UNIT,
];

/// The value of the type with the same name.
pub(crate) const UNIT: &str = "unit";

/// Says that a name can't be given to anything.
pub(crate) fn reserved(name: &str, span: Span) -> Diagnostic {
    let diagnostic = Diagnostic::at(span, format!("`{name}` is reserved"), "choose another name");
    match name {
        UNIT => diagnostic.note("it is the value of the type `unit`"),
        _ => diagnostic,
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Annotation {
    pub ty: Type,
    pub span: Span,
    /// For a function's result, whether `~>` says that the function may suspend.
    pub suspends: bool,
    /// What it says about which arguments functions borrow.
    pub modes: Modes,
}

#[derive(Debug, Serialize, Deserialize)]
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

#[derive(Debug, Serialize, Deserialize)]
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
#[derive(Debug, Serialize, Deserialize)]
pub struct Body {
    /// The definition is the first function, and is the only one for a value.
    pub functions: Vec<Lambda>,
    pub locals: Vec<Local>,
    /// Where local functions got their names.
    pub(crate) named: Vec<(usize, Span)>,
    pub exprs: usize,
    pub deps: BTreeSet<DefId>,
    /// The type variables that annotations use, with where each was first.
    pub vars: Vec<(String, Span)>,
    /// For the implementation of a method, what the protocol says about its parameters and
    /// its result.
    pub(crate) method: Option<(Arc<[Declared]>, Modes)>,
    pub(crate) expansions: Vec<Expansion>,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct Expr {
    pub id: usize,
    pub span: Span,
    pub kind: ExprKind,
}

#[derive(Debug, Serialize, Deserialize)]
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
    /// The last part says whether it only takes a value apart, as in `let`, where nothing else can
    /// follow if the pattern doesn't match.
    Match(Box<Expr>, Vec<(Pattern, Expr)>, bool),
    /// Unwraps a success or returns the failure, converting an error with an expression
    /// over the local if there is one. The span is where it was written. At the prompt, the last
    /// expression ends the evaluation instead of returning, and its local is the failure.
    Try(Box<Expr>, Option<(LocalId, Box<Expr>)>, Span, Option<(LocalId, Box<Expr>)>),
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
    Steady(Box<Expr>, Span, Steady),
    /// The value of the body of a form that `?` left or didn't, given the result of the
    /// function for that body. If it did, the function around the form returns too.
    Left(Box<Expr>),
    /// Changes what is called instead of an import, which this value holds, and returns
    /// what was before.
    Replace(DefId, Box<Expr>),
    /// What a dynamic definition is bound to, which has its type.
    Bound(DefId, Box<Expr>),
    /// Reported already.
    Error,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct Pattern {
    pub id: usize,
    pub span: Span,
    pub kind: PatternKind,
}

#[derive(Debug, Serialize, Deserialize)]
pub enum PatternKind {
    Any,
    Bind(LocalId),
    Unit,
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

/// Locals that are taken apart, with the patterns for that.
type Wholes = Vec<(LocalId, Pattern)>;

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

/// Why something can't suspend.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Steady {
    Swap,
    /// This one is about each call in it, not about one function.
    Atomic,
    Defer,
}

impl Steady {
    pub(crate) fn reason(self) -> &'static str {
        match self {
            Steady::Swap => "`swap!` needs a function that can't suspend",
            Steady::Atomic => "`atomic` needs a body that can't suspend",
            Steady::Defer => "`defer` needs cleanup that can't suspend",
        }
    }
}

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
    /// Where local functions got their names, of which one can have two.
    named: HashMap<(usize, String), Span>,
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
    /// Whether `?` ends the evaluation where there is no function to return from.
    pub(crate) at_prompt: bool,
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
            named: HashMap::new(),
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
            at_prompt: false,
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
            named: self.named.into_iter().map(|((index, _), span)| (index, span)).collect(),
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
        self.state.watch.binding(span, name);
        self.locals.push(Local { name: name.to_owned(), span, annotation, mark: None, owner });
        LocalId(self.locals.len() as u32 - 1)
    }

    /// Checks a form that names a new local.
    fn binding_name<'f>(&mut self, form: &'f Form) -> Option<&'f str> {
        let diagnostic = match form.name() {
            Some("&") => Diagnostic::at(form.span, "variable argument lists aren't supported", ""),
            Some(name) if SPECIAL.contains(&name) => reserved(name, form.span),
            Some(name) => return Some(name),
            None if matches!(form.kind, Kind::Vector(_)) => no_vector(form.span),
            None => {
                let label = format!("this is {}", form.describe());
                qualified_name(form, Diagnostic::at(form.span, "expected a name", label))
            }
        };
        self.diagnostics.push(diagnostic);
        None
    }

    /// The local for a value that a pattern takes apart, if that is there instead of a name.
    fn whole(&mut self, form: &Form, annotation: Option<Annotation>) -> Option<LocalId> {
        let is_pattern = match &form.kind {
            Kind::List(items) => !items.is_empty(),
            Kind::Map(_) => true,
            _ => false,
        };
        // Messages call it what is written there.
        let name = is_pattern.then(|| Form::new(form.kind.clone(), form.span).to_string())?;
        Some(self.new_local(&name, form.span, annotation))
    }

    /// Resolves a pattern and brings its names into scope.
    fn parts(&mut self, form: &Form) -> Pattern {
        let scope = self.scope.len();
        let pattern = self.pattern(form);
        let names: Vec<_> = self.scope[scope..].iter().map(|(name, _)| name.clone()).collect();
        if let Some(twice) = (1..names.len()).find(|i| names[..*i].contains(&names[*i])) {
            let message = format!("this pattern binds `{}` twice", names[twice]);
            self.diagnostics.push(Diagnostic::at(pattern.span, message, ""));
        }
        pattern
    }

    /// Takes values apart before something that uses the parts.
    fn take_apart(&mut self, wholes: Wholes, body: Expr) -> Expr {
        wholes.into_iter().rev().fold(body, |body, (local, pattern)| {
            let (span, value) = (body.span, self.new_expr(pattern.span, ExprKind::Local(local)));
            self.new_expr(span, ExprKind::Match(Box::new(value), vec![(pattern, body)], true))
        })
    }

    /// Resolves the bindings of a `let`, and then its body.
    fn let_form(
        &mut self,
        pairs: &[(&Form, &Form)],
        body: impl FnOnce(&mut Self) -> Expr,
    ) -> ExprKind {
        // Values up to the next one that is taken apart, with the pattern for that.
        let mut steps = Vec::new();
        let mut bindings = Vec::new();
        for (binding, value) in pairs {
            let is_fn = value.list().and_then(|l| l.first()).and_then(Form::name) == Some("fn");
            if let Some(name) = binding.name().filter(|_| is_fn) {
                if self.binding_name(binding).is_none() {
                    continue;
                }
                if let Err(diagnostic) = no_mark(binding) {
                    self.diagnostics.push(diagnostic);
                }
                if let Some(index) = self.fn_form(value, name) {
                    self.name_function(index, name, binding.span);
                    self.scope.push((name.to_owned(), Binding::Lambda(index)));
                }
                continue;
            }
            let annotation = self.annotation(binding);
            let value = self.expr(value, None);
            if let Some(local) = self.whole(binding, annotation.clone()) {
                bindings.push((local, value));
                steps.push((std::mem::take(&mut bindings), (local, self.parts(binding))));
            } else if let Some(name) = self.binding_name(binding) {
                let local = self.new_local(name, binding.span, annotation);
                self.scope.push((name.to_owned(), Binding::Local(local)));
                bindings.push((local, value));
            }
        }
        let body = body(self);
        let span = body.span;
        let last = ExprKind::Let(bindings, Box::new(body));
        steps.into_iter().rev().fold(last, |rest, (bindings, whole)| {
            let rest = self.new_expr(span, rest);
            ExprKind::Let(bindings, Box::new(self.take_apart(vec![whole], rest)))
        })
    }

    /// Resolves the initial values of a `loop`. Returns its locals with those, and the patterns that
    /// take them apart in each round.
    fn loop_bindings(&mut self, pairs: &[(&Form, &Form)]) -> (Vec<(LocalId, Expr)>, Wholes) {
        let scope = self.scope.len();
        let mut bindings = Vec::new();
        // Each name or pattern, with its local.
        let mut known: Vec<(&Form, LocalId)> = Vec::new();
        for (binding, value) in pairs {
            // The patterns belong to the rounds, so a value that needs parts of one before it takes
            // that apart itself.
            let mut wholes = Vec::new();
            for (form, local) in &known {
                match form.name() {
                    Some(name) => self.scope.push((name.to_owned(), Binding::Local(*local))),
                    None if shares_name(form, value) => wholes.push((*local, self.parts(form))),
                    None => {}
                }
            }
            let value = self.expr(value, None);
            let value = self.take_apart(wholes, value);
            self.scope.truncate(scope);
            let annotation = self.annotation(binding);
            let local = match self.whole(binding, annotation.clone()) {
                Some(local) => local,
                None => {
                    let Some(name) = self.binding_name(binding) else { continue };
                    self.new_local(name, binding.span, annotation)
                }
            };
            known.push((binding, local));
            bindings.push((local, value));
        }
        let mut wholes = Vec::new();
        for (form, local) in known {
            match form.name() {
                Some(name) => self.scope.push((name.to_owned(), Binding::Local(local))),
                None => wholes.push((local, self.parts(form))),
            }
        }
        (bindings, wholes)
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

    fn name_function(&mut self, index: usize, name: &str, span: Span) {
        self.state.watch.binding(span, name);
        self.named.insert((index, name.to_owned()), span);
    }

    /// Resolves a function, returning its index.
    fn lambda(&mut self, name: &str, own: Option<(&str, Span)>, syntax: &FnSyntax) -> usize {
        let index = self.functions.len();
        self.functions.push(None);
        self.captures.push(Default::default());
        self.active.push(index);
        let scope = self.scope.len();
        if let Some((own, span)) = own {
            self.name_function(index, own, span);
            self.scope.push((own.to_owned(), Binding::Lambda(index)));
        }
        let Kind::Vector(names) = &syntax.params.kind else { unreachable!() };
        let (mut params, mut wholes) = (Vec::new(), Vec::new());
        let first = self.scope.len();
        for form in names {
            let annotation = self.type_of(form);
            let mark = mark(form).unwrap_or_else(|diagnostic| {
                self.diagnostics.push(diagnostic);
                None
            });
            let in_library = self.state.is_library_file(form.span);
            let mark = mark.filter(|(mark, _)| in_library || *mark != Mark::TakeOwned);
            let before = self.scope.len();
            let local = match self.whole(form, annotation.clone()) {
                Some(local) => {
                    wholes.push((local, self.parts(form)));
                    local
                }
                None => {
                    let Some(name) = self.binding_name(form) else { continue };
                    let local = self.new_local(name, form.span, annotation);
                    self.scope.push((name.to_owned(), Binding::Local(local)));
                    local
                }
            };
            self.locals[local.0 as usize].mark = mark;
            self.check_params(first, before);
            params.push(local);
        }
        let ret = self.result_annotation(syntax.params);
        self.loops += 1;
        let (id, is_deferred) = (self.loops - 1, false);
        let target = Target { id, params: params.clone(), ends: true, is_deferred };
        let body = self.body(syntax.body, syntax.params.span, Some(&target));
        let mut body = self.take_apart(wholes, body);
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

    /// Reports names that a function's parameters have from `new` on if others before have them.
    fn check_params(&mut self, first: usize, new: usize) {
        let span = |binding: &Binding| match binding {
            Binding::Local(local) => self.locals[local.0 as usize].span,
            Binding::Lambda(_) => unreachable!("parameters are locals"),
        };
        let (before, added) = self.scope[first..].split_at(new - first);
        let twice = added.iter().filter_map(|(name, binding)| {
            let (_, other) = before.iter().find(|(other, _)| other == name)?;
            let diagnostic =
                Diagnostic::at(span(binding), format!("duplicate parameter `{name}`"), "");
            Some(diagnostic.label(span(other), "first used here"))
        });
        self.diagnostics.extend(twice);
    }

    /// Resolves `(or-else value default)` as a `match`, since the value can be an `Option` or a
    /// `Result`, which no type of a function says.
    fn or_else(&mut self, form: &Form, value: &Form, default: &Form) -> ExprKind {
        let value_span = value.span;
        let (value, default_value) = (self.expr(value, None), self.expr(default, None));
        let other = self.new_local("", default.span, None);
        let inside = self.new_local("", value_span, None);
        self.exprs += 3;
        let pattern = |id, span, kind| Pattern { id, span, kind };
        let bind = pattern(self.exprs - 1, value_span, PatternKind::Bind(inside));
        let case = PatternKind::Case(INSIDE.into(), value_span, None, vec![bind]);
        let case = pattern(self.exprs - 2, value_span, case);
        let any = pattern(self.exprs - 3, form.span, PatternKind::Any);
        let inside = self.new_expr(value_span, ExprKind::Local(inside));
        let default = self.new_expr(default.span, ExprKind::Local(other));
        let arms = vec![(case, inside), (any, default)];
        let choice = self.new_expr(form.span, ExprKind::Match(Box::new(value), arms, false));
        ExprKind::Let(vec![(other, default_value)], Box::new(choice))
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

    /// Calls such a function with arguments and then a body, which `?` can leave.
    fn call_with_body(
        &mut self,
        form: &Form,
        name: &str,
        mut args: Vec<Expr>,
        body: &[Form],
    ) -> ExprKind {
        let (index, is_left) = self.inner(name, form.span, |this| this.body(body, form.span, None));
        args.push(self.new_expr(form.span, ExprKind::LocalFunction(index)));
        let call = self.library_call(form.span, name, args);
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
            Kind::Symbol(_) if form.name() == Some(UNIT) => ExprKind::Unit,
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
                None => {
                    let diagnostic = Diagnostic::at(form.span, "`()` isn't a value", "");
                    self.report(diagnostic.note("write `unit` for the value of `unit`"))
                }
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
        if head.name() == Some(UNIT) {
            let message = "`unit` is a value, not a function";
            return self.report(Diagnostic::at(head.span, message, ""));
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
            Ok(Found::Def(id)) if args.len() == 2 && self.state.core_def("or-else") == Some(id) => {
                self.deps.insert(id);
                self.or_else(form, &args[0], &args[1])
            }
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
                // What is in `(try ...)` would only give errors that don't matter.
                if !self.advice(head).is_some_and(|advice| advice.is_form) {
                    self.args(args);
                }
                self.report(diagnostic)
            }
        }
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
            Kind::Symbol(_) if form.name() == Some(UNIT) => PatternKind::Unit,
            Kind::Symbol(_) => {
                // A new name hides what had it before.
                if let Ok(Found::Make(maker)) = self.state.watch.quietly(|| self.lookup(form))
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
                        let diagnostic = Diagnostic::at(entry[0].span, message, "");
                        return Err(match field_name(&entry[1]) {
                            Some(name) => {
                                diagnostic.note(format!("write `{{:{name} {}}}`", entry[0]))
                            }
                            None => diagnostic,
                        });
                    };
                    if name == "keys"
                        && let Kind::Vector(names) = &entry[1].kind
                    {
                        let fields: Vec<_> =
                            names.iter().map(|name| format!(":{name} {name}")).collect();
                        let message = "`:keys` isn't supported";
                        return Err(Diagnostic::at(entry[0].span, message, "")
                            .note(format!("write `{{{}}}`", fields.join(" "))));
                    }
                    fields.push((name, entry[0].span, self.pattern(&entry[1])));
                }
                PatternKind::Fields(fields)
            }
            Kind::List(items) if items.is_empty() => {
                return Err(Diagnostic::at(form.span, "`()` can't be a pattern", "")
                    .note("write `unit` for the value of `unit`"));
            }
            Kind::Vector(_) => return Err(no_vector(form.span)),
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
        let pattern = self.parts(pattern);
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
            own_name = Some((self.binding_name(first)?, first.span));
            rest = &rest[1..];
        }
        match fn_syntax(form.span, rest) {
            Ok(syntax) => {
                let name = own_name.map_or(default_name, |(name, _)| name);
                Some(self.lambda(name, own_name, &syntax))
            }
            Err(diagnostic) => {
                self.diagnostics.push(diagnostic);
                None
            }
        }
    }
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

/// Says that a vector can't be taken apart.
fn no_vector(span: Span) -> Diagnostic {
    Diagnostic::at(span, "a vector can't be taken apart, because its length isn't known", "")
        .note("write `(tuple a b)` for a tuple, or `{:name a}` for a record")
}

/// Whether a symbol in a pattern is also in another form.
fn shares_name(pattern: &Form, form: &Form) -> bool {
    fn visit(form: &Form, found: &mut dyn FnMut(&str)) {
        match &form.kind {
            Kind::Symbol(_) => form.name().into_iter().for_each(found),
            Kind::List(items) | Kind::Vector(items) | Kind::Map(items) | Kind::Set(items) => {
                items.iter().for_each(|item| visit(item, found));
            }
            _ => {}
        }
    }
    let mut names = BTreeSet::new();
    visit(pattern, &mut |name| {
        names.insert(name.to_owned());
    });
    let mut is_shared = false;
    visit(form, &mut |name| is_shared |= names.contains(name));
    is_shared
}

/// Says that flags have no parts that a pattern could name.
pub(crate) fn flags_pattern(span: Span) -> Diagnostic {
    Diagnostic::at(span, "flags can't be matched", "")
        .note("`(:name flags)` tells whether a flag is there, and `=` compares all of them")
}

/// The field that a keyword names.
fn field_name(form: &Form) -> Option<String> {
    match &form.kind {
        Kind::Keyword(name) => Some(name.to_string()),
        _ => None,
    }
}
