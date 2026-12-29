//! Turns forms into expressions whose names are resolved. Short forms such as `and`
//! and `cond` are expanded here until macros exist.

use crate::ir::LoopId;
use crate::op::{Builtin, Op, builtin};
use crate::state::State;
use crate::types::{Prim, Type};
use crate::{DefId, LocalId};
use abel_syntax::{Diagnostic, Form, Kind, Span};
use std::collections::BTreeSet;

/// Names that can't be redefined or shadowed.
pub const SPECIAL: &[&str] =
    &["ns", "def", "defn", "fn", "let", "if", "do", "loop", "recur", "and", "or", "cond", "quote"];

/// Forms in the design that aren't implemented yet.
const PLANNED: &[&str] = &[
    "match",
    "defrecord",
    "defvariant",
    "defprotocol",
    "extend",
    "defmacro",
    "deflazy",
    "when",
    "when-let",
    "if-let",
    "?",
    "atom",
    "swap!",
    "reset!",
    "deref",
    "compare-and-set!",
    "atomic",
    "par",
    "spawn",
    "with-scope",
    "defer",
    "select",
    "syntax-quote",
    "unquote",
    "unquote-splicing",
    "->",
    "->>",
    "str",
    "map",
    "filter",
    "reduce",
];

#[derive(Clone, Debug)]
pub struct Annotation {
    pub ty: Type,
    pub span: Span,
}

#[derive(Debug)]
pub struct Local {
    pub name: String,
    pub span: Span,
    pub annotation: Option<Annotation>,
    /// The local function that binds it, or zero for the definition itself.
    owner: usize,
}

#[derive(Debug)]
pub struct Lambda {
    pub name: String,
    pub params: Vec<LocalId>,
    pub ret: Option<Annotation>,
    pub body: Expr,
    pub captures: BTreeSet<LocalId>,
    /// The span of the parameter vector.
    pub span: Span,
    calls: BTreeSet<usize>,
}

/// A resolved definition or expression.
#[derive(Debug)]
pub struct Body {
    /// The definition is the first function, and is the only one for a value.
    pub functions: Vec<Lambda>,
    pub locals: Vec<Local>,
    pub exprs: usize,
    pub deps: BTreeSet<DefId>,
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
    Local(LocalId),
    Value(DefId),
    /// The operation, the name it was written with, and its span.
    Op(Op, String, Span, Vec<Expr>),
    CallDef(DefId, Vec<Expr>),
    CallLocal(usize, Vec<Expr>),
    Let(Vec<(LocalId, Expr)>, Box<Expr>),
    Do(Vec<Expr>, Box<Expr>),
    /// The condition's requirement is explained at this span.
    If(Box<Expr>, Box<Expr>, Box<Expr>, Span),
    Loop(LoopId, Vec<(LocalId, Expr)>, Box<Expr>),
    Recur(LoopId, Vec<LocalId>, Vec<Expr>),
    Ascribe(Annotation, Box<Expr>),
    /// Reported already.
    Error,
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
}

/// The parts of a function form after its name.
pub struct FnSyntax<'f> {
    pub params: &'f Form,
    pub body: &'f [Form],
}

/// A name and the form bound to it.
type Pair<'f> = (&'f Form, &'f Form);

pub struct Resolver<'a> {
    state: &'a State,
    ns: &'a str,
    pub diagnostics: Vec<Diagnostic>,
    scope: Vec<(String, Binding)>,
    locals: Vec<Local>,
    functions: Vec<Option<Lambda>>,
    /// The local functions around the current expression, innermost last.
    active: Vec<usize>,
    captures: Vec<(BTreeSet<LocalId>, BTreeSet<usize>)>,
    exprs: usize,
    loops: u32,
    used_loops: BTreeSet<LoopId>,
    deps: BTreeSet<DefId>,
}

/// Reads a type annotation from a form's metadata.
pub fn annotation(form: &Form) -> Result<Option<Annotation>, Diagnostic> {
    let mut found: Option<Annotation> = None;
    for meta in &form.meta {
        if !matches!(meta.kind, Kind::Symbol(_) | Kind::List(_)) {
            continue;
        }
        if let Some(first) = &found {
            return Err(Diagnostic::at(meta.span, "this already has a type", "second type")
                .label(first.span, "first type"));
        }
        found = Some(Annotation { ty: parse_type(meta)?, span: meta.span });
    }
    Ok(found)
}

fn parse_type(form: &Form) -> Result<Type, Diagnostic> {
    if let Some(prim) = form.name().and_then(Prim::from_name) {
        return Ok(prim.into());
    }
    let head = form.list().and_then(|items| items.first()).unwrap_or(form);
    let diagnostic = match head.name() {
        Some("~>") => Diagnostic::at(form.span, "suspending functions aren't supported yet", ""),
        Some("Fn") => Diagnostic::at(form.span, "functions can't be passed as values yet", ""),
        Some("string" | "Bytes")
        | Some("Vec" | "Map" | "Set" | "Array" | "Atom" | "Option" | "Result") => {
            Diagnostic::at(form.span, format!("the type `{form}` isn't supported yet"), "")
        }
        _ => {
            let diagnostic = Diagnostic::at(form.span, format!("unknown type `{form}`"), "");
            match head.name() {
                Some("int" | "long" | "i64") => {
                    diagnostic.note("Abel's integers are named as in WIT, such as `s64`")
                }
                Some("double" | "float") => {
                    diagnostic.note("Abel's decimal types are `f64` and `f32`")
                }
                _ => diagnostic,
            }
        }
    };
    Err(diagnostic.note("so far, types are numbers such as `s64`, `char`, `bool` and `unit`"))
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
    pub fn new(state: &'a State, ns: &'a str) -> Self {
        Self {
            state,
            ns,
            diagnostics: Vec::new(),
            scope: Vec::new(),
            locals: Vec::new(),
            functions: Vec::new(),
            active: Vec::new(),
            captures: Vec::new(),
            exprs: 0,
            loops: 0,
            used_loops: BTreeSet::new(),
            deps: BTreeSet::new(),
        }
    }

    pub fn function(mut self, name: &str, syntax: &FnSyntax) -> Result<Body, Vec<Diagnostic>> {
        self.lambda(name, None, syntax);
        self.finish()
    }

    /// Resolves an expression as the body of a function with no parameters.
    pub fn value(
        mut self,
        name: &str,
        ret: Option<Annotation>,
        form: &Form,
    ) -> Result<Body, Vec<Diagnostic>> {
        self.functions.push(None);
        self.captures.push(Default::default());
        self.active.push(0);
        let body = self.expr(form, None);
        self.functions[0] = Some(Lambda {
            name: name.to_owned(),
            params: Vec::new(),
            ret,
            body,
            captures: BTreeSet::new(),
            span: form.span,
            calls: BTreeSet::new(),
        });
        self.finish()
    }

    fn finish(self) -> Result<Body, Vec<Diagnostic>> {
        if !self.diagnostics.is_empty() {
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
        Ok(Body { functions, locals: self.locals, exprs: self.exprs, deps: self.deps })
    }

    fn new_expr(&mut self, span: Span, kind: ExprKind) -> Expr {
        self.exprs += 1;
        Expr { id: self.exprs - 1, span, kind }
    }

    fn report(&mut self, diagnostic: Diagnostic) -> ExprKind {
        self.diagnostics.push(diagnostic);
        ExprKind::Error
    }

    fn new_local(&mut self, name: &str, span: Span, annotation: Option<Annotation>) -> LocalId {
        let owner = *self.active.last().unwrap();
        self.locals.push(Local { name: name.to_owned(), span, annotation, owner });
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
                Diagnostic::at(form.span, "expected a name", format!("this is {}", form.describe()))
            }
        };
        self.diagnostics.push(diagnostic);
        None
    }

    fn annotation(&mut self, form: &Form) -> Option<Annotation> {
        annotation(form).unwrap_or_else(|diagnostic| {
            self.diagnostics.push(diagnostic);
            None
        })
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
            let annotation = self.annotation(form);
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
            self.scope.push((name.to_owned(), Binding::Local(local)));
            params.push(local);
        }
        let ret = self.annotation(syntax.params);
        self.loops += 1;
        let target = Target { id: self.loops - 1, params: params.clone() };
        let id = target.id;
        let mut body = self.body(syntax.body, syntax.params.span, Some(&target));
        if self.used_loops.contains(&id) {
            body = self.new_expr(body.span, ExprKind::Loop(id, Vec::new(), Box::new(body)));
        }
        self.scope.truncate(scope);
        self.active.pop();
        self.functions[index] = Some(Lambda {
            name: name.to_owned(),
            params,
            ret,
            body,
            captures: BTreeSet::new(),
            span: syntax.params.span,
            calls: BTreeSet::new(),
        });
        index
    }

    /// A sequence of expressions whose last one is the result.
    fn body(&mut self, forms: &[Form], span: Span, target: Option<&Target>) -> Expr {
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

    fn expr(&mut self, form: &Form, target: Option<&Target>) -> Expr {
        let annotation = self.annotation(form);
        // An annotated expression isn't a tail position for `recur`, but nothing is
        // lost: `recur` has no value to annotate.
        let target = target.filter(|_| annotation.is_none());
        let kind = self.kind(form, target);
        let expr = self.new_expr(form.span, kind);
        match annotation {
            Some(annotation) => {
                self.new_expr(form.span, ExprKind::Ascribe(annotation, Box::new(expr)))
            }
            None => expr,
        }
    }

    fn kind(&mut self, form: &Form, target: Option<&Target>) -> ExprKind {
        let unsupported =
            |what: &str| Diagnostic::at(form.span, format!("{what} aren't supported yet"), "");
        match &form.kind {
            Kind::Bool(value) => ExprKind::Bool(*value),
            Kind::Int(value) => ExprKind::Int(*value),
            Kind::Float(text) => ExprKind::Float(text.clone()),
            Kind::Char(c) => ExprKind::Char(*c),
            Kind::String(_) => self.report(unsupported("strings")),
            Kind::Keyword(_) => self.report(unsupported("keywords")),
            Kind::Vector(_) | Kind::Map(_) | Kind::Set(_) => {
                self.report(unsupported("collections"))
            }
            Kind::Symbol(_) => match self.lookup(form) {
                Ok(Found::Local(local)) => {
                    self.capture(local);
                    ExprKind::Local(local)
                }
                Ok(Found::Def(id)) if !self.state.is_function(id) => {
                    self.deps.insert(id);
                    ExprKind::Value(id)
                }
                Ok(_) => self.report(
                    Diagnostic::at(
                        form.span,
                        "functions can't be used as values yet",
                        format!("`{form}` is a function"),
                    )
                    .note("so far, a function can only be called"),
                ),
                Err(diagnostic) => self.report(diagnostic),
            },
            Kind::List(items) => match items.split_first() {
                None => ExprKind::Unit,
                Some((head, args)) => self.list(form, head, args, target),
            },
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
        if let Some(id) = self.state.lookup(self.ns, symbol, form.span)? {
            return Ok(Found::Def(id));
        }
        let name = &*symbol.name;
        if let (None, Some(builtin)) = (&symbol.namespace, builtin(name)) {
            return Ok(Found::Builtin(builtin));
        }
        let mut diagnostic = Diagnostic::at(form.span, format!("unknown name `{symbol}`"), "");
        if name == "nil" {
            diagnostic = Diagnostic::at(form.span, "Abel has no `nil`", "")
                .note("a function with nothing to return ends with `()`");
        } else if PLANNED.contains(&name) {
            diagnostic = Diagnostic::at(form.span, format!("`{name}` isn't supported yet"), "");
        } else if let Some(similar) = self.similar(symbol.namespace.as_deref(), name) {
            diagnostic = diagnostic.note(format!("did you mean `{similar}`?"));
        }
        Err(diagnostic)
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
        if head.symbol().is_none() {
            self.expr(head, None);
            return self.report(Diagnostic::at(
                head.span,
                "expected a function to call",
                format!("this is {}", head.describe()),
            ));
        }
        if let Some(name) = head.name().filter(|n| SPECIAL.contains(n)) {
            return self.special(form, name, head.span, args, target);
        }
        match self.lookup(head) {
            Ok(Found::Builtin(builtin)) => self.builtin(form, head, builtin, args),
            Ok(Found::Lambda(index)) => self.call_local(form, index, args),
            Ok(Found::Def(id)) if self.state.is_function(id) => {
                self.deps.insert(id);
                let arity = self.state.arity(id);
                if arity != args.len() {
                    let name = head.to_string();
                    let diagnostic = arity_error(form.span, &name, arity, args.len())
                        .label(self.state.def(id).span, "defined here");
                    self.args(args);
                    return self.report(diagnostic);
                }
                ExprKind::CallDef(id, self.args(args))
            }
            Ok(_) => {
                self.args(args);
                self.report(
                    Diagnostic::at(head.span, format!("`{head}` isn't a function"), "")
                        .note("so far, functions can't be passed as values"),
                )
            }
            Err(diagnostic) => {
                self.args(args);
                self.report(diagnostic)
            }
        }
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
                    let params = bindings.iter().map(|(local, _)| *local).collect();
                    let body = self.body(body, form.span, Some(&Target { id, params }));
                    ExprKind::Loop(id, bindings, Box::new(body))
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
            "fn" => self.report(
                Diagnostic::at(form.span, "functions can't be used as values yet", "")
                    .note("so far, `fn` can only be called or bound with `let` or `def`"),
            ),
            "quote" => {
                self.report(Diagnostic::at(form.span, "quoted forms aren't supported yet", ""))
            }
            _ => self.report(Diagnostic::at(
                form.span,
                format!("`{name}` is only allowed at the top level"),
                "",
            )),
        }
    }

    fn builtin(&mut self, form: &Form, head: &Form, builtin: Builtin, args: &[Form]) -> ExprKind {
        let name = head.to_string();
        let args = self.args(args);
        let wrong = |arity: &str| {
            let message = format!("`{name}` needs {arity}, found {}", args.len());
            Diagnostic::at(form.span, message, "")
        };
        let op = |op, args| ExprKind::Op(op, name.clone(), head.span, args);
        match (builtin, args.len()) {
            (Builtin::Exact(o, arity), n) if n == arity => op(o, args),
            (Builtin::Exact(_, arity), _) => self.report(wrong(&count(arity, "argument"))),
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
}

fn count(n: usize, what: &str) -> String {
    format!("{n} {what}{}", if n == 1 { "" } else { "s" })
}

fn arity_error(span: Span, name: &str, expected: usize, found: usize) -> Diagnostic {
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
