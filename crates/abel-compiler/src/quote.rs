//! Quoted source as values of the type `Syntax`.
//!
//! The types are ordinary ones, in the library's namespace `abel.syntax`. `'x` and `` `x ``
//! construct them.

use crate::DefId;
use crate::library::{CORE, SYNTAX};
use crate::modes::Modes;
use crate::op::{Maker, Op, builtin};
use crate::resolve::{Annotation, Expr, ExprKind, Resolver, SPECIAL, is_type_variable};
use crate::state::State;
use crate::types::{Con, Prim, Type};
use abel_syntax::{Diagnostic, Form, Kind, Span, Symbol};

/// Which field of `Syntax` is its span.
pub(crate) const SPAN_FIELD: usize = 1;

/// How many levels of a quoted form become one expression.
const MAX_NESTED: usize = 8;

/// Built-in types that aren't scalars.
const CORE_TYPES: &[&str] = &["string", "Bytes", "Fn", "Option", "Result", "Array", "Tuple"];
/// Names that mean the same everywhere without being definitions.
const UNQUALIFIED: &[&str] = &["&", "_", "Self", "~>"];

/// The name of something built in, if a symbol could stand for that.
pub(crate) fn core_name(symbol: &Symbol) -> Option<&str> {
    match symbol.namespace.as_deref() {
        None | Some(CORE) => Some(&symbol.name),
        Some(_) => None,
    }
}

impl State {
    /// A definition of `abel.syntax`.
    pub fn syntax_def(&self, name: &str) -> Option<DefId> {
        self.namespaces.get(SYNTAX)?.defs.get(name).copied()
    }

    /// Whether values of a type are syntax.
    pub fn is_syntax(&self, ty: &Type) -> bool {
        ty.named()
            .is_some_and(|named| Some(self.type_def(named.id).def) == self.syntax_def("Syntax"))
    }
}

/// How a quoted form is read.
#[derive(Clone, Copy)]
enum Mode<'m> {
    /// Exactly as it is written.
    Plain,
    /// With names qualified, and unquoted forms evaluated in as many nested syntax quotes
    /// as the number says. The text makes the names that end with `#` unique.
    Template(u32, &'m str),
}

/// The form in `(name form)`.
fn argument<'f>(form: &'f Form, name: &str) -> Option<&'f Form> {
    match form.list()? {
        [head, argument] if head.name() == Some(name) => Some(argument),
        _ => None,
    }
}

impl Resolver<'_> {
    /// Resolves `'form` or `` `form ``.
    pub(crate) fn quoted(&mut self, form: &Form, name: &str, args: &[Form]) -> ExprKind {
        let [quoted] = args else {
            let message = format!("`{name}` needs one form");
            return self.report(Diagnostic::at(form.span, message, ""));
        };
        let span = form.span;
        let site = format!("{}_{}", span.file.index(), span.start);
        let mode = if name == "quote" { Mode::Plain } else { Mode::Template(1, &site) };
        // An unquoted form can contain quoted ones.
        let outer = std::mem::take(&mut self.parts);
        let value = self.syntax(quoted, mode, false, 0);
        match std::mem::replace(&mut self.parts, outer) {
            parts if parts.is_empty() => value.kind,
            parts => ExprKind::Let(parts, Box::new(value)),
        }
    }

    fn syntax_make(&mut self, span: Span, ty: &str, case: &str, args: Vec<Expr>) -> Expr {
        let id = self.state.syntax_def(ty).expect("loaded before what mentions it");
        let index = self.state.namespaces[SYNTAX].cases.get(case).map_or(0, |(_, index)| *index);
        self.deps.insert(id);
        self.new_expr(span, ExprKind::Make(Maker::Case(id, index), case.to_owned(), args))
    }

    /// Requires that an unquoted form is syntax, or an array of it.
    fn unquoted(&mut self, form: &Form, is_spliced: bool) -> Expr {
        let id = self.state.syntax_def("Syntax").unwrap();
        self.deps.insert(id);
        let mut ty = self.state.type_of_def(id);
        if is_spliced {
            ty = Type::new(Con::Array, [ty]);
        }
        let value = self.operand(form);
        let annotation = Annotation { ty, span: form.span, suspends: false, modes: Modes::Plain };
        self.new_expr(form.span, ExprKind::Ascribe(annotation, Box::new(value)))
    }

    /// An expression that makes a form.
    fn syntax(&mut self, form: &Form, mode: Mode, is_type: bool, depth: usize) -> Expr {
        let span = form.span;
        if depth == MAX_NESTED {
            // Later stages visit nested expressions recursively, and a form takes several.
            let part = self.syntax(form, mode, is_type, 0);
            let local = self.new_local("", span, None);
            self.parts.push((local, part));
            return self.new_expr(span, ExprKind::Local(local));
        }
        let depth = depth + 1;
        if let Mode::Template(1, _) = mode {
            if let Some(value) = argument(form, "unquote") {
                let value = self.unquoted(value, false);
                if form.meta.is_empty() {
                    return value;
                }
                let meta = self.syntax_array(&form.meta, span, mode, true, depth);
                let add = self.state.syntax_def("add-meta").unwrap();
                self.deps.insert(add);
                return self.new_expr(span, ExprKind::CallDef(add, vec![value, meta]));
            }
            if argument(form, "unquote-splicing").is_some() {
                let message = "`~@` puts forms into the list, vector, map or set around it";
                let error = self.report(Diagnostic::at(span, message, "there is none here"));
                return self.new_expr(span, error);
            }
        }
        let text = |text: &str| ExprKind::String(text.into());
        let (case, args) = match &form.kind {
            Kind::Bool(value) => ("bool", vec![ExprKind::Bool(*value)]),
            Kind::Int(value) if i64::try_from(*value).is_ok() => {
                ("int", vec![ExprKind::Int(*value)])
            }
            Kind::Int(value) => {
                if u64::try_from(*value).is_err() {
                    let message = "this integer is too large for any type";
                    self.diagnostics.push(Diagnostic::at(span, message, ""));
                }
                ("unsigned", vec![ExprKind::Int(*value)])
            }
            Kind::Float(literal) => ("float", vec![text(literal)]),
            Kind::Char(c) => ("char", vec![ExprKind::Char(*c)]),
            Kind::String(value) => ("string", vec![text(value)]),
            Kind::Symbol(symbol) => {
                let symbol = match mode {
                    Mode::Plain => symbol.clone(),
                    Mode::Template(level, site) => self.qualify(symbol, span, level, site, is_type),
                };
                ("symbol", self.symbol_parts(&symbol, span))
            }
            Kind::Keyword(symbol) => ("keyword", self.symbol_parts(symbol, span)),
            Kind::List(items) => {
                let mode = match (mode, items.first().and_then(Form::name)) {
                    (Mode::Template(n, site), Some("syntax-quote")) => Mode::Template(n + 1, site),
                    (Mode::Template(n, site), Some("unquote" | "unquote-splicing")) if n > 1 => {
                        Mode::Template(n - 1, site)
                    }
                    _ => mode,
                };
                ("list", vec![self.syntax_array(items, span, mode, is_type, depth).kind])
            }
            Kind::Vector(items) => {
                ("vector", vec![self.syntax_array(items, span, mode, is_type, depth).kind])
            }
            Kind::Map(items) => {
                // In metadata, a map can have a type.
                ("map", vec![self.syntax_array(items, span, mode, is_type, depth).kind])
            }
            Kind::Set(items) => {
                ("set", vec![self.syntax_array(items, span, mode, false, depth).kind])
            }
        };
        let args = args.into_iter().map(|kind| self.new_expr(span, kind)).collect();
        let kind = self.syntax_make(span, "Kind", case, args);
        let place = [span.file.index(), span.start, span.end];
        let place = place.map(|n| self.new_expr(span, ExprKind::Int(n.into()))).into();
        let place = self.syntax_make(span, "Span", "->Span", place);
        let meta = self.syntax_array(&form.meta, span, mode, true, depth);
        self.syntax_make(span, "Syntax", "->Syntax", vec![kind, place, meta])
    }

    fn symbol_parts(&mut self, symbol: &Symbol, span: Span) -> Vec<ExprKind> {
        let namespace = match &symbol.namespace {
            Some(namespace) => {
                let namespace = self.new_expr(span, ExprKind::String((&**namespace).into()));
                ExprKind::Make(Maker::Some, "some".into(), vec![namespace])
            }
            None => ExprKind::Make(Maker::None, "none".into(), Vec::new()),
        };
        vec![namespace, ExprKind::String((&*symbol.name).into())]
    }

    /// An array of forms, some of which may be spliced into it.
    fn syntax_array(
        &mut self,
        forms: &[Form],
        span: Span,
        mode: Mode,
        is_type: bool,
        depth: usize,
    ) -> Expr {
        let (mut parts, mut run) = (Vec::new(), Vec::new());
        for form in forms {
            let spliced = argument(form, "unquote-splicing");
            let Some(value) = spliced.filter(|_| matches!(mode, Mode::Template(1, _))) else {
                run.push(self.syntax(form, mode, is_type, depth));
                continue;
            };
            if let Some(meta) = form.meta.first() {
                let message = "forms that `~@` puts in can't get metadata together";
                self.diagnostics.push(Diagnostic::at(meta.span, message, ""));
            }
            if !run.is_empty() {
                parts.push(self.new_expr(span, ExprKind::Array(std::mem::take(&mut run))));
            }
            parts.push(self.unquoted(value, true));
        }
        if !run.is_empty() || parts.is_empty() {
            parts.push(self.new_expr(span, ExprKind::Array(run)));
        }
        let mut parts = parts.into_iter();
        let first = parts.next().unwrap();
        parts.fold(first, |all, part| {
            let concat = ExprKind::Op(Op::ArrayConcat, "~@".into(), span, vec![all, part]);
            self.new_expr(span, concat)
        })
    }

    /// What a symbol in a syntax quote stands for, written so that it means the same in
    /// other namespaces.
    fn qualify(
        &mut self,
        symbol: &Symbol,
        span: Span,
        level: u32,
        site: &str,
        is_type: bool,
    ) -> Symbol {
        let name = &*symbol.name;
        let within = |namespace: &str| Symbol {
            namespace: Some(namespace.into()),
            name: symbol.name.clone(),
        };
        if symbol.namespace.is_some() {
            return match self.state.full_namespace(self.names(), symbol, span) {
                Ok(namespace) => within(namespace),
                Err(diagnostic) => {
                    self.diagnostics.push(diagnostic.note(format!(
                        "write `~'{symbol}` for a symbol that syntax quote leaves as it is"
                    )));
                    symbol.clone()
                }
            };
        }
        if let Some(base) = name.strip_suffix('#').filter(|base| !base.is_empty()) {
            return match level {
                1 => Symbol::plain(&format!("{base}__{site}#")),
                _ => symbol.clone(),
            };
        }
        // The parameters of `#(...)` mustn't meet those in what a macro is given.
        if name.starts_with('%') && level == 1 {
            return Symbol::plain(&format!("{name}__{site}#"));
        }
        if SPECIAL.contains(&name)
            || UNQUALIFIED.contains(&name)
            || is_type && is_type_variable(name)
        {
            return symbol.clone();
        }
        let home = |id: DefId| &*self.state.def(id).namespace;
        let find = |name: &str| {
            let symbol = Symbol::plain(name);
            self.state.lookup(self.names(), &symbol, span).ok().flatten()
        };
        if let Some(id) = find(name) {
            return within(home(id));
        }
        if let Ok(Some((id, _))) = self.state.lookup_case(self.names(), symbol, span) {
            return within(home(id));
        }
        let record = name.strip_prefix("map->").or(name.strip_prefix("->"));
        if let Some(id) = record.and_then(find) {
            return within(home(id));
        }
        if let Some(id) = self.state.library_def(name) {
            return within(home(id));
        }
        let case = self.state.library_case(name).map(|(id, _)| id);
        if let Some(id) = case.or_else(|| self.state.library_record(name)) {
            return within(home(id));
        }
        let is_core = builtin(name).is_some()
            || Prim::from_name(name).is_some()
            || CORE_TYPES.contains(&name);
        within(if is_core { CORE } else { self.ns })
    }
}
