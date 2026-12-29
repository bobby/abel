//! Finds the type of every expression and produces typed code.
//!
//! Every type is a set of possible scalar types that shrinks as uses are found. A
//! number literal starts with all number types, for example. Mutually recursive
//! definitions are inferred together.

use crate::ir;
use crate::op::Op;
use crate::resolve::{Annotation, Body, Expr, ExprKind};
use crate::state::State;
use crate::types::{Mask, Prim, Signature};
use crate::{DefId, LocalId};
use abel_syntax::{Diagnostic, Span};
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Ty(usize);

const UNKNOWN: Ty = Ty(usize::MAX);

/// Why a type is what it is.
#[derive(Clone, Debug)]
struct Reason {
    span: Span,
    text: String,
}

enum Node {
    Same(Ty),
    Root(Mask, Option<Reason>),
}

/// A definition to infer.
pub struct Input {
    pub id: Option<DefId>,
    pub name: String,
    pub body: Body,
    /// Types fixed from outside, such as those of a WIT export.
    pub expected: Option<(Signature, String)>,
}

pub struct Output {
    pub signature: Signature,
    pub code: ir::Code,
}

/// Types of one definition's parts.
struct Types {
    exprs: Vec<Ty>,
    locals: Vec<Ty>,
    returns: Vec<Ty>,
    loops: HashMap<ir::LoopId, Ty>,
}

struct Engine<'a> {
    state: &'a State,
    nodes: Vec<Node>,
    diagnostics: Vec<Diagnostic>,
    inputs: &'a [Input],
    types: Vec<Types>,
    current: usize,
}

/// Infers a group of definitions that may refer to each other.
pub fn infer(state: &State, inputs: &[Input]) -> Result<Vec<Output>, Vec<Diagnostic>> {
    let mut engine = Engine {
        state,
        nodes: Vec::new(),
        diagnostics: Vec::new(),
        inputs,
        types: Vec::new(),
        current: 0,
    };
    for input in inputs {
        let locals = (input.body.locals.iter())
            .map(|local| engine.annotated(&local.annotation))
            .collect::<Vec<_>>();
        let returns =
            input.body.functions.iter().map(|f| engine.annotated(&f.ret)).collect::<Vec<_>>();
        if let Some((signature, source)) = &input.expected {
            let main = &input.body.functions[0];
            let mut fix = |ty: Ty, prim: Prim, span: Span| {
                let reason = Reason { span, text: format!("{source} has `{prim}` here") };
                engine.narrow(ty, Mask::of(prim), reason, span);
            };
            for (param, prim) in main.params.iter().zip(&signature.params) {
                let index = param.0 as usize;
                fix(locals[index], *prim, input.body.locals[index].span);
            }
            fix(returns[0], signature.ret, main.span);
        }
        let exprs = vec![UNKNOWN; input.body.exprs];
        engine.types.push(Types { exprs, locals, returns, loops: HashMap::new() });
    }
    for (index, input) in inputs.iter().enumerate() {
        engine.current = index;
        for (i, function) in input.body.functions.iter().enumerate() {
            let ret = engine.types[index].returns[i];
            let ty = engine.expr(&function.body);
            engine.unify(ty, ret, result_span(&function.body));
        }
    }
    if engine.diagnostics.is_empty() {
        engine.settle();
    }
    let mut outputs = Vec::new();
    if engine.diagnostics.is_empty() {
        for index in 0..inputs.len() {
            engine.current = index;
            outputs.push(engine.output());
        }
    }
    match engine.diagnostics.is_empty() {
        true => Ok(outputs),
        false => Err(engine.diagnostics),
    }
}

/// The part of an expression that produces its value.
fn result_span(expr: &Expr) -> Span {
    match &expr.kind {
        ExprKind::Let(_, body) | ExprKind::Do(_, body) | ExprKind::Loop(_, _, body) => {
            result_span(body)
        }
        _ => expr.span,
    }
}

impl Engine<'_> {
    fn new_type(&mut self, mask: Mask, reason: Option<Reason>) -> Ty {
        self.nodes.push(Node::Root(mask, reason));
        Ty(self.nodes.len() - 1)
    }

    fn fixed(&mut self, prim: Prim, span: Span, text: impl Into<String>) -> Ty {
        self.new_type(Mask::of(prim), Some(Reason { span, text: text.into() }))
    }

    fn annotated(&mut self, annotation: &Option<Annotation>) -> Ty {
        match annotation {
            Some(a) => self.fixed(a.ty, a.span, format!("declared `{}` here", a.ty)),
            None => self.new_type(Mask::ANY, None),
        }
    }

    fn root(&self, mut ty: Ty) -> (Ty, Mask, &Option<Reason>) {
        loop {
            match &self.nodes[ty.0] {
                Node::Same(next) => ty = *next,
                Node::Root(mask, reason) => return (ty, *mask, reason),
            }
        }
    }

    fn mask(&self, ty: Ty) -> Mask {
        self.root(ty).1
    }

    /// Makes two types the same. `found` is the type of what is at `span`.
    fn unify(&mut self, found: Ty, expected: Ty, span: Span) {
        let (found, found_mask, found_reason) = self.root(found);
        let (expected, expected_mask, expected_reason) = self.root(expected);
        if found == expected {
            return;
        }
        let Some(mask) = found_mask.meet(expected_mask) else {
            let (a, b) = (found_reason.clone(), expected_reason.clone());
            return self.mismatch(span, (found_mask, a), (expected_mask, b));
        };
        // Keep the reason that explains the narrower type.
        let reason = match mask == expected_mask && expected_reason.is_some() {
            true => expected_reason.clone(),
            false => found_reason.clone().or(expected_reason.clone()),
        };
        self.nodes[expected.0] = Node::Root(mask, reason);
        self.nodes[found.0] = Node::Same(expected);
    }

    /// Limits a type to `allowed`, returning whether it could be.
    fn narrow(&mut self, ty: Ty, allowed: Mask, reason: Reason, span: Span) -> bool {
        let (root, mask, old) = self.root(ty);
        match mask.meet(allowed) {
            Some(met) if met == mask => {}
            Some(met) => self.nodes[root.0] = Node::Root(met, Some(reason)),
            None => {
                let old = old.clone();
                self.mismatch(span, (mask, old), (allowed, Some(reason)));
                return false;
            }
        }
        true
    }

    fn mismatch(
        &mut self,
        span: Span,
        (found, found_reason): (Mask, Option<Reason>),
        (expected, expected_reason): (Mask, Option<Reason>),
    ) {
        let message = format!("expected {expected}, found {found}");
        let mut diagnostic = Diagnostic::at(span, message, format!("this is {found}"));
        for reason in [expected_reason, found_reason].into_iter().flatten() {
            if reason.span != span && diagnostic.labels.iter().all(|l| l.span != reason.span) {
                diagnostic = diagnostic.label(reason.span, reason.text);
            } else if reason.span == span && reason.text.starts_with('`') {
                diagnostic.labels[0].text =
                    format!("{}; {}", diagnostic.labels[0].text, reason.text);
            }
        }
        if expected == Mask::of(Prim::Bool) && !found.contains(Prim::Bool) {
            diagnostic = diagnostic.note("Abel has no truthiness: compare the value explicitly");
        } else if let (true, true) =
            (found.is_within(Mask::NUMBER), expected.is_within(Mask::NUMBER))
        {
            diagnostic = match expected.single() {
                Some(to) if found.single().is_some() || found == Mask::FLOAT => diagnostic
                    .note(format!("numbers are never converted implicitly; use `({to} ...)`")),
                _ => diagnostic.note("numbers are never converted implicitly"),
            };
        }
        self.diagnostics.push(diagnostic);
    }

    fn expr(&mut self, expr: &Expr) -> Ty {
        let ty = self.expr_type(expr);
        self.types[self.current].exprs[expr.id] = ty;
        ty
    }

    fn call(&mut self, args: &[Expr], params: &[Ty]) {
        for (arg, param) in args.iter().zip(params) {
            let ty = self.expr(arg);
            self.unify(ty, *param, result_span(arg));
        }
    }

    fn expr_type(&mut self, expr: &Expr) -> Ty {
        let current = self.current;
        let inputs = self.inputs;
        match &expr.kind {
            ExprKind::Unit => self.fixed(Prim::Unit, expr.span, "this has no value"),
            ExprKind::Bool(_) => self.fixed(Prim::Bool, expr.span, "this is a boolean"),
            ExprKind::Char(_) => self.fixed(Prim::Char, expr.span, "this is a character"),
            ExprKind::Int(_) => self.new_type(Mask::NUMBER, None),
            ExprKind::Float(_) => {
                let text = "this is a decimal number".to_owned();
                self.new_type(Mask::FLOAT, Some(Reason { span: expr.span, text }))
            }
            ExprKind::Local(local) => self.types[current].locals[local.0 as usize],
            ExprKind::Value(id) => {
                if let Some(index) = inputs.iter().position(|i| i.id == Some(*id)) {
                    return self.types[index].returns[0];
                }
                let def = self.state.def(*id);
                let ty = self.state.value_type(*id);
                self.fixed(ty, def.span, format!("`{}` is `{ty}`", def.name))
            }
            ExprKind::CallDef(id, args) => {
                if let Some(index) = inputs.iter().position(|i| i.id == Some(*id)) {
                    let types = &self.types[index];
                    let params: Vec<_> = (inputs[index].body.functions[0].params.iter())
                        .map(|p| types.locals[p.0 as usize])
                        .collect();
                    let ret = types.returns[0];
                    self.call(args, &params);
                    return ret;
                }
                let def = self.state.def(*id);
                let signature = self.state.signature(*id).clone();
                let params: Vec<_> = (signature.params.iter().zip(&def.param_spans))
                    .map(|(ty, span)| {
                        self.fixed(*ty, *span, format!("`{}` takes `{ty}` here", def.name))
                    })
                    .collect();
                self.call(args, &params);
                let ret = signature.ret;
                self.fixed(ret, expr.span, format!("`{}` returns `{ret}`", def.name))
            }
            ExprKind::CallLocal(index, args) => {
                let function = &inputs[current].body.functions[*index];
                let types = &self.types[current];
                let params: Vec<_> =
                    function.params.iter().map(|p| types.locals[p.0 as usize]).collect();
                let ret = types.returns[*index];
                if params.len() != args.len() {
                    let message = format!(
                        "`{}` needs {} arguments, found {}",
                        function.name,
                        params.len(),
                        args.len()
                    );
                    self.diagnostics.push(Diagnostic::at(expr.span, message, ""));
                }
                self.call(args, &params);
                ret
            }
            ExprKind::Let(bindings, body) => {
                self.bindings(bindings);
                self.expr(body)
            }
            ExprKind::Do(first, last) => {
                for expr in first {
                    self.expr(expr);
                }
                self.expr(last)
            }
            ExprKind::If(condition, then, other, head) => {
                let ty = self.expr(condition);
                let reason = Reason { span: *head, text: "this needs a condition".into() };
                self.narrow(ty, Mask::of(Prim::Bool), reason, result_span(condition));
                let then_ty = self.expr(then);
                let other_ty = self.expr(other);
                // Without a reason of its own, the first branch explains the second.
                if let (root, mask, None) = self.root(then_ty)
                    && mask.single().is_some()
                {
                    let text = format!("this branch is {mask}");
                    let reason = Some(Reason { span: result_span(then), text });
                    self.nodes[root.0] = Node::Root(mask, reason);
                }
                self.unify(other_ty, then_ty, result_span(other));
                then_ty
            }
            ExprKind::Loop(id, bindings, body) => {
                self.bindings(bindings);
                let result = self.new_type(Mask::ANY, None);
                self.types[current].loops.insert(*id, result);
                let ty = self.expr(body);
                self.unify(ty, result, result_span(body));
                result
            }
            ExprKind::Recur(id, params, args) => {
                let params: Vec<_> =
                    params.iter().map(|p| self.types[current].locals[p.0 as usize]).collect();
                self.call(args, &params);
                // `recur` never produces a value, so it fits wherever the loop's
                // result does.
                self.types[current].loops[id]
            }
            ExprKind::Ascribe(annotation, inner) => {
                let ty = self.expr(inner);
                let expected = self.annotated(&Some(*annotation));
                self.unify(ty, expected, result_span(inner));
                expected
            }
            ExprKind::Op(op, name, head, args) => self.op(expr, *op, name, *head, args),
            ExprKind::Error => unreachable!("resolution failed"),
        }
    }

    fn bindings(&mut self, bindings: &[(LocalId, Expr)]) {
        for (local, value) in bindings {
            let ty = self.expr(value);
            let local = self.types[self.current].locals[local.0 as usize];
            self.unify(ty, local, result_span(value));
        }
    }

    fn op(&mut self, expr: &Expr, op: Op, name: &str, head: Span, args: &[Expr]) -> Ty {
        let accepts = op.accepts();
        let needs =
            |accepts: Mask| Reason { span: head, text: format!("`{name}` needs {accepts}") };
        let mut operand = None;
        for (i, arg) in args.iter().enumerate() {
            let ty = self.expr(arg);
            let span = result_span(arg);
            // A literal takes the type it is converted to, if it can.
            if let (Op::Convert(to), ExprKind::Int(_) | ExprKind::Float(_)) = (op, &arg.kind)
                && self.mask(ty).contains(to)
            {
                self.narrow(ty, Mask::of(to), needs(Mask::of(to)), span);
            }
            if !self.narrow(ty, accepts, needs(accepts), span) {
                continue;
            }
            let is_shift = matches!(op, Op::Shl | Op::Shr) && i == 1;
            match operand {
                None => operand = Some(ty),
                Some(_) if is_shift => {}
                Some(first) => {
                    // Point at the first operand if nothing better explains its type.
                    let (root, mask, reason) = self.root(first);
                    if reason.as_ref().is_none_or(|r| r.span == head) {
                        let text = format!("this is {mask}");
                        let reason = Some(Reason { span: result_span(&args[0]), text });
                        self.nodes[root.0] = Node::Root(mask, reason);
                    }
                    self.unify(ty, first, span);
                }
            }
        }
        match op.result() {
            Some(prim) => self.fixed(prim, expr.span, format!("this is `{prim}`")),
            None => operand.unwrap_or_else(|| self.new_type(Mask::ANY, None)),
        }
    }

    /// Chooses types for numbers that nothing decided, and reports what is still
    /// unknown.
    fn settle(&mut self) {
        let inputs = self.inputs;
        for (index, input) in inputs.iter().enumerate() {
            let body = &input.body;
            for i in 0..body.locals.len() {
                let local = &body.locals[i];
                let what = format!("the type of `{}`", local.name);
                self.default(self.types[index].locals[i], local.span, &what);
            }
            for (i, function) in body.functions.iter().enumerate() {
                let what = match input.id {
                    None if i == 0 => "this type".to_owned(),
                    _ => format!("the result type of `{}`", function.name),
                };
                self.default(self.types[index].returns[i], function.span, &what);
            }
            // Expressions that resolution folded into others have no type.
            for ty in self.types[index].exprs.clone().into_iter().filter(|ty| *ty != UNKNOWN) {
                self.default(ty, body.functions[0].span, "a type in this expression");
            }
        }
    }

    fn default(&mut self, ty: Ty, span: Span, what: &str) {
        let (root, mask, _) = self.root(ty);
        if mask.single().is_some() {
            return;
        }
        let choice = [Prim::S64, Prim::F64].into_iter().find(|p| mask.contains(*p));
        let mask = match choice {
            Some(prim) if mask.is_within(Mask::ORDERED) => Mask::of(prim),
            _ => {
                let diagnostic = Diagnostic::at(span, format!("can't infer {what}"), "")
                    .note("add an annotation, such as `^s64`");
                self.diagnostics.push(diagnostic);
                // Report it once.
                Mask::of(Prim::Unit)
            }
        };
        self.nodes[root.0] = Node::Root(mask, None);
    }

    fn prim(&self, ty: Ty) -> Prim {
        self.mask(ty).single().unwrap()
    }

    fn output(&mut self) -> Output {
        let input = &self.inputs[self.current];
        let body = &input.body;
        let types = &self.types[self.current];
        let locals: Vec<Prim> = types.locals.iter().map(|ty| self.prim(*ty)).collect();
        let returns: Vec<Prim> = types.returns.iter().map(|ty| self.prim(*ty)).collect();
        let main = &body.functions[0];
        let signature = Signature {
            params: main.params.iter().map(|p| locals[p.0 as usize]).collect(),
            ret: returns[0],
        };
        let mut functions = Vec::new();
        for (function, ret) in body.functions.iter().zip(returns) {
            functions.push(ir::Function {
                name: match functions.is_empty() {
                    true => input.name.clone(),
                    false => format!("{}/{}", input.name, function.name),
                },
                params: function.captures.iter().chain(&function.params).copied().collect(),
                ret,
                body: self.lower(&function.body),
            });
        }
        Output { signature, code: ir::Code { functions, locals } }
    }

    fn lower_all(&mut self, exprs: &[Expr]) -> Vec<ir::Expr> {
        exprs.iter().map(|e| self.lower(e)).collect()
    }

    fn lower_bindings(&mut self, bindings: &[(LocalId, Expr)]) -> Vec<(LocalId, ir::Expr)> {
        bindings.iter().map(|(local, value)| (*local, self.lower(value))).collect()
    }

    fn lower(&mut self, expr: &Expr) -> ir::Expr {
        let ty = self.prim(self.types[self.current].exprs[expr.id]);
        let kind = match &expr.kind {
            ExprKind::Unit => ir::ExprKind::Unit,
            ExprKind::Bool(value) => ir::ExprKind::Bool(*value),
            ExprKind::Char(c) => ir::ExprKind::Char(*c),
            ExprKind::Int(value) => self.int(*value, ty, expr.span),
            ExprKind::Float(text) => self.float(text, ty, expr.span),
            ExprKind::Local(local) => ir::ExprKind::Local(*local),
            ExprKind::Value(id) => ir::ExprKind::Value(*id),
            ExprKind::Op(op, _, _, args) => ir::ExprKind::Op(*op, self.lower_all(args)),
            ExprKind::CallDef(id, args) => {
                ir::ExprKind::Call(ir::Callee::Def(*id), self.lower_all(args))
            }
            ExprKind::CallLocal(index, args) => {
                // Captured locals are passed first.
                let captures = &self.inputs[self.current].body.functions[*index].captures;
                let locals = &self.types[self.current].locals;
                let mut all: Vec<_> = captures
                    .iter()
                    .map(|local| ir::Expr {
                        ty: self.prim(locals[local.0 as usize]),
                        span: expr.span,
                        kind: ir::ExprKind::Local(*local),
                    })
                    .collect();
                all.extend(self.lower_all(args));
                ir::ExprKind::Call(ir::Callee::Local(*index), all)
            }
            ExprKind::Let(bindings, body) => {
                ir::ExprKind::Let(self.lower_bindings(bindings), Box::new(self.lower(body)))
            }
            ExprKind::Do(first, last) => {
                ir::ExprKind::Do(self.lower_all(first), Box::new(self.lower(last)))
            }
            ExprKind::If(condition, then, other, _) => ir::ExprKind::If(
                Box::new(self.lower(condition)),
                Box::new(self.lower(then)),
                Box::new(self.lower(other)),
            ),
            ExprKind::Loop(id, bindings, body) => {
                ir::ExprKind::Loop(*id, self.lower_bindings(bindings), Box::new(self.lower(body)))
            }
            ExprKind::Recur(id, params, args) => {
                ir::ExprKind::Recur(*id, params.clone(), self.lower_all(args))
            }
            ExprKind::Ascribe(_, inner) => return self.lower(inner),
            ExprKind::Error => unreachable!(),
        };
        ir::Expr { ty, span: expr.span, kind }
    }

    fn int(&mut self, value: i128, ty: Prim, span: Span) -> ir::ExprKind {
        let exact = match ty {
            Prim::F32 => (value as f32) as i128 == value,
            Prim::F64 => (value as f64) as i128 == value,
            _ => {
                let (min, max) = ty.range();
                if !(min..=max).contains(&value) {
                    let message = format!("{value} doesn't fit in `{ty}`");
                    let range = format!("`{ty}` holds {min} to {max}");
                    self.diagnostics.push(Diagnostic::at(span, message, "").note(range));
                }
                return ir::ExprKind::Int(value);
            }
        };
        if !exact {
            let message = format!("`{ty}` can't represent {value} exactly");
            let diagnostic = Diagnostic::at(span, message, "")
                .note("write it as a decimal number to accept rounding");
            self.diagnostics.push(diagnostic);
        }
        ir::ExprKind::Float(match ty {
            Prim::F32 => (value as f32).to_bits().into(),
            _ => (value as f64).to_bits(),
        })
    }

    fn float(&mut self, text: &str, ty: Prim, span: Span) -> ir::ExprKind {
        let text = match text {
            "##Inf" => "inf",
            "##-Inf" => "-inf",
            "##NaN" => "nan",
            text => text,
        };
        if ty == Prim::F64 {
            return ir::ExprKind::Float(text.parse::<f64>().unwrap().to_bits());
        }
        let value: f32 = text.parse().unwrap();
        if value.is_infinite() && !text.ends_with("inf") {
            self.diagnostics.push(Diagnostic::at(span, format!("{text} doesn't fit in `f32`"), ""));
        }
        ir::ExprKind::Float(value.to_bits().into())
    }
}
