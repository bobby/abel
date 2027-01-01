//! Functions that the compiler writes for each type: those that write a value as text and
//! those that make one from a form.
//!
//! The library declares `write-value` and `read-value` for any type, and their versions for
//! a certain type get a body from here. Bodies are made of resolved expressions, which name
//! types and cases by identity, so no program's names can change what they mean. What
//! doesn't depend on a type's cases is written in Abel.

use crate::infer::Input;
use crate::layout::Layouts;
use crate::op::{Maker, Op};
use crate::resolve::{Body, Expr, ExprKind, Lambda, Local, Pattern, PatternKind};
use crate::state::State;
use crate::types::{Collection, Con, Prim, Type};
use crate::{DefId, LocalId};
use abel_syntax::Span;
use std::collections::BTreeSet;
use std::sync::Arc;

const WRITE: &str = "write-value";
/// The function whose type must be readable.
pub(crate) const READ: &str = "read-value";

struct Builder<'a> {
    state: &'a State,
    span: Span,
    exprs: usize,
    locals: Vec<Local>,
    deps: BTreeSet<DefId>,
}

impl State {
    /// Whether the compiler writes the versions of a library function.
    pub(crate) fn is_derived(&self, id: DefId) -> bool {
        self.is_library(id) && [WRITE, READ].iter().any(|name| self.core_def(name) == Some(id))
    }

    /// The version of such a function for a type.
    pub(crate) fn derive(&self, id: DefId, ty: &Type) -> Input {
        let span = self.def(id).span;
        let mut builder =
            Builder { state: self, span, exprs: 0, locals: Vec::new(), deps: BTreeSet::new() };
        let is_write = self.core_def(WRITE) == Some(id);
        let params: Vec<_> = (0..1 + usize::from(is_write)).map(|_| builder.local()).collect();
        let body = match is_write {
            true => builder.write(ty, params[0], params[1]),
            false => builder.read(ty, params[0]),
        };
        let signature =
            self.generic(id).expect("it is generic").specialize(std::slice::from_ref(ty));
        let main = Lambda::outermost(&self.def(id).name, params, body, span);
        Input {
            // Any definition of the library, so that the body can see what is hidden from
            // programs. It isn't `id`, whose other versions the body calls.
            id: self.core_def("Vec"),
            name: self.def(id).name.clone(),
            body: Body {
                functions: vec![main],
                named: Vec::new(),
                locals: builder.locals,
                exprs: builder.exprs,
                deps: builder.deps,
                method: None,
                vars: Vec::new(),
                expansions: Vec::new(),
            },
            expected: Some((signature, "the library".into())),
            concrete: true,
            implementation: None,
        }
    }
}

impl Builder<'_> {
    fn local(&mut self) -> LocalId {
        self.locals.push(Local::hidden(self.span));
        LocalId(self.locals.len() as u32 - 1)
    }

    fn id(&mut self) -> usize {
        self.exprs += 1;
        self.exprs - 1
    }

    fn expr(&mut self, kind: ExprKind) -> Expr {
        Expr { id: self.id(), span: self.span, kind }
    }

    fn pattern(&mut self, kind: PatternKind) -> Pattern {
        Pattern { id: self.id(), span: self.span, kind }
    }

    fn get(&mut self, local: LocalId) -> Expr {
        self.expr(ExprKind::Local(local))
    }

    fn text(&mut self, text: &str) -> Expr {
        self.expr(ExprKind::String(text.into()))
    }

    fn int(&mut self, value: i128) -> Expr {
        self.expr(ExprKind::Int(value))
    }

    fn call(&mut self, name: &str, args: Vec<Expr>) -> Expr {
        let id = self.state.core_def(name).unwrap_or_else(|| panic!("the library has `{name}`"));
        self.deps.insert(id);
        self.expr(ExprKind::CallDef(id, args))
    }

    fn convert(&mut self, to: Prim, value: Expr) -> Expr {
        let op = ExprKind::Op(Op::Convert(to), to.to_string(), self.span, vec![value]);
        self.expr(op)
    }

    /// The value of an `ok`, or returns the error.
    fn unwrap(&mut self, value: Expr) -> Expr {
        self.expr(ExprKind::Try(Box::new(value), None, self.span, None))
    }

    fn ok(&mut self, value: Expr) -> Expr {
        self.expr(ExprKind::Make(Maker::Ok, "ok".into(), vec![value]))
    }

    /// The names of a type's cases, and how many fields each has.
    fn cases(&self, ty: &Type) -> Vec<(String, usize)> {
        let Type::Con(con, _) = ty else { unreachable!("scalars have no cases") };
        let is_hidden = matches!(con, Con::Named(named) if self.state.is_opaque(named));
        assert!(!is_hidden, "the text of `{ty}` would show what is hidden");
        let cases = Layouts::new(self.state).cases(ty).expect("it has cases").cases;
        let named = cases.iter().enumerate();
        named.map(|(i, fields)| (self.state.case_name(con, i), fields.len())).collect()
    }

    fn collection(&self, ty: &Type) -> Option<Collection> {
        match ty {
            Type::Con(con, _) => self.state.collection(con),
            _ => None,
        }
    }

    fn is_keyword(&self, ty: &Type) -> bool {
        matches!(ty, Type::Con(con, _) if *con == self.state.core_con("Keyword"))
    }

    /// Adds the text of a value to the bytes in `out`.
    fn write(&mut self, ty: &Type, out: LocalId, value: LocalId) -> Expr {
        let (out, given) = (self.get(out), self.get(value));
        if let Some(kind) = self.collection(ty) {
            let name = match kind {
                Collection::Vec => "write-vec",
                Collection::Map => "write-map",
                Collection::Set => "write-set",
                Collection::Array => "write-array",
            };
            return self.call(name, vec![out, given]);
        }
        if self.is_keyword(ty) {
            return self.call("write-keyword", vec![out, given]);
        }
        if self.state.is_syntax(ty) {
            return self.call("write-syntax", vec![out, given]);
        }
        if let Some(text) = self.state.unreadable(ty) {
            return self.write_text(out, &text);
        }
        match ty {
            Type::Prim(prim) => match prim {
                Prim::Unit => self.write_text(out, "unit"),
                Prim::Bool => self.call("write-bool", vec![out, given]),
                Prim::Char => self.call("write-char", vec![out, given]),
                Prim::F32 => self.call("write-f32", vec![out, given]),
                Prim::F64 => self.call("write-f64", vec![out, given]),
                Prim::U64 => self.call("write-u64", vec![out, given]),
                _ => {
                    let wide = self.convert(Prim::S64, given);
                    self.call("write-s64", vec![out, wide])
                }
            },
            Type::Con(Con::String, _) => self.call("write-string", vec![out, given]),
            Type::Con(Con::Fn, _) => self.write_text(out, "#<function>"),
            Type::Con(Con::Atom, _) => {
                let out = self.write_text(out, "(atom ");
                let held =
                    self.expr(ExprKind::Op(Op::AtomGet, "deref".into(), self.span, vec![given]));
                let out = self.call(WRITE, vec![out, held]);
                self.write_text(out, ")")
            }
            Type::Con(Con::Named(_) | Con::Option | Con::Result | Con::Tuple, _) => {
                self.write_cases(ty, value)
            }
            Type::Con(Con::Array | Con::Weak | Con::Suspension(_), _) | Type::Var(_) => {
                unreachable!("`{ty}` is handled before, or has no values")
            }
        }
    }

    fn write_text(&mut self, out: Expr, text: &str) -> Expr {
        let text = self.text(text);
        self.call("write-text", vec![out, text])
    }

    /// The names of the flags of a type.
    fn flags(&self, ty: &Type) -> Option<(String, Vec<String>)> {
        self.state.flags(ty)?;
        let names = self.state.record(ty)?.iter().map(|field| field.name.clone()).collect();
        Some((self.cases(ty).swap_remove(0).0, names))
    }

    fn write_flags(&mut self, name: &str, flags: &[String], value: LocalId) -> Expr {
        let out = self.get(LocalId(0));
        let mut out = self.write_text(out, &format!("({name}"));
        for flag in flags {
            let given = self.get(value);
            let is_set = self.expr(ExprKind::Field(Box::new(given), flag.clone(), self.span));
            let text = self.text(&format!(" :{flag}"));
            out = self.call("write-flag", vec![out, is_set, text]);
        }
        self.write_text(out, ")")
    }

    fn write_cases(&mut self, ty: &Type, value: LocalId) -> Expr {
        if let Some((name, flags)) = self.flags(ty) {
            return self.write_flags(&name, &flags, value);
        }
        // The bytes are the function's first parameter.
        let out = LocalId(0);
        let mut branches = Vec::new();
        for (name, count) in self.cases(ty) {
            let fields: Vec<_> = (0..count).map(|_| self.local()).collect();
            let mut out = self.get(out);
            out = self.write_text(out, &format!("({name}"));
            for field in &fields {
                out = self.write_text(out, " ");
                let field = self.get(*field);
                out = self.call(WRITE, vec![out, field]);
            }
            out = self.write_text(out, ")");
            branches.push((self.case(&name, &fields), out));
        }
        let value = self.get(value);
        self.expr(ExprKind::Match(Box::new(value), branches, false))
    }

    fn case(&mut self, name: &str, fields: &[LocalId]) -> Pattern {
        let fields = fields.iter().map(|field| self.pattern(PatternKind::Bind(*field))).collect();
        self.pattern(PatternKind::Case(name.to_owned(), self.span, None, fields))
    }

    /// The value that a form stands for, as a `Result`.
    fn read(&mut self, ty: &Type, form: LocalId) -> Expr {
        let given = self.get(form);
        if let Some(kind) = self.collection(ty) {
            let name = match kind {
                Collection::Vec => "read-vec",
                Collection::Map => "read-map",
                Collection::Set => "read-set",
                Collection::Array => "read-array",
            };
            return self.call(name, vec![given]);
        }
        if self.is_keyword(ty) {
            return self.call("read-keyword", vec![given]);
        }
        if self.state.is_syntax(ty) {
            return self.call("read-syntax", vec![given]);
        }
        match ty {
            Type::Prim(prim) => self.read_scalar(*prim, given),
            Type::Con(Con::String, _) => self.call("read-text", vec![given]),
            Type::Con(Con::Fn | Con::Atom | Con::Weak, _) => unreachable!("inference rejects it"),
            Type::Con(Con::Named(_) | Con::Option | Con::Result | Con::Tuple, _) => {
                self.read_cases(ty, given)
            }
            Type::Con(Con::Array | Con::Suspension(_), _) | Type::Var(_) => {
                unreachable!("`{ty}` is handled before, or has no values")
            }
        }
    }

    fn read_scalar(&mut self, prim: Prim, form: Expr) -> Expr {
        let name = match prim {
            Prim::Unit => "read-unit",
            Prim::Bool => "read-bool",
            Prim::Char => "read-char",
            Prim::F32 => "read-f32",
            Prim::F64 => "read-f64",
            Prim::S64 => "read-s64",
            Prim::U64 => "read-u64",
            _ => {
                let (min, max) = prim.range();
                let (min, max) = (self.int(min), self.int(max));
                let name = self.text(&prim.to_string());
                let wide = self.call("read-integer", vec![form, min, max, name]);
                let wide = self.unwrap(wide);
                let value = self.convert(prim, wide);
                return self.ok(value);
            }
        };
        self.call(name, vec![form])
    }

    fn read_cases(&mut self, ty: &Type, form: Expr) -> Expr {
        let Type::Con(con, _) = ty else { unreachable!() };
        let shown = format!("`{ty}`");
        let (form_again, expected) = (LocalId(0), self.text(&shown));
        let parts = self.call("read-call", vec![form, expected]);
        let parts = self.unwrap(parts);
        let (head, args) = (self.local(), self.local());
        let mut branches = Vec::new();
        for (case, (name, count)) in self.cases(ty).into_iter().enumerate() {
            let maker = match con {
                Con::Named(named) => Maker::Case(self.state.type_def(named.id).def, case),
                Con::Option => [Maker::None, Maker::Some][case],
                Con::Result => [Maker::Ok, Maker::Err][case],
                Con::Tuple => Maker::Tuple,
                _ => unreachable!("it has no cases"),
            };
            if let Some((_, flags)) = self.flags(ty) {
                let texts: Vec<_> = flags.iter().map(|flag| self.text(flag)).collect();
                let (args_again, names) = (self.get(args), self.expr(ExprKind::Array(texts)));
                let checked = self.call("check-flags", vec![args_again, names]);
                let checked = self.unwrap(checked);
                let has = |this: &mut Self, flag: &String| {
                    let (args, flag) = (this.get(args), this.text(flag));
                    this.call("has-flag", vec![args, flag])
                };
                let values = flags.iter().map(|flag| has(self, flag)).collect();
                let made = self.expr(ExprKind::Make(maker, name.clone(), values));
                let made = self.ok(made);
                let kind = ExprKind::Do(vec![checked], Box::new(made));
                let pattern = self.pattern(PatternKind::String(Arc::from(name)));
                branches.push((pattern, self.expr(kind)));
                continue;
            }
            let given = [form_again, args].map(|local| self.get(local));
            let count_expr = self.int(count as i128);
            let checked = self.call("check-count", given.into_iter().chain([count_expr]).collect());
            let checked = self.unwrap(checked);
            let values = (0..count)
                .map(|i| {
                    let (args, at) = (self.get(args), self.int(i as i128));
                    let part = self.call("form-at", vec![args, at]);
                    let value = self.call(READ, vec![part]);
                    self.unwrap(value)
                })
                .collect();
            let made = self.expr(ExprKind::Make(maker, name.clone(), values));
            let made = self.ok(made);
            let kind = ExprKind::Do(vec![checked], Box::new(made));
            let pattern = self.pattern(PatternKind::String(Arc::from(name)));
            branches.push((pattern, self.expr(kind)));
        }
        let (form, expected) = (self.get(form_again), self.text(&shown));
        let wrong = self.call("wrong-form", vec![form, expected]);
        let error = self.expr(ExprKind::Make(Maker::Err, "err".into(), vec![wrong]));
        branches.push((self.pattern(PatternKind::Any), error));
        let head_value = self.get(head);
        let chosen = self.expr(ExprKind::Match(Box::new(head_value), branches, false));
        let pattern = self.case("tuple", &[head, args]);
        self.expr(ExprKind::Match(Box::new(parts), vec![(pattern, chosen)], false))
    }
}
