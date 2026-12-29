//! Finds the type of every expression and produces typed code.
//!
//! Each type starts out as anything, or as a set of possible scalar types: a number
//! literal starts with all number types, for example. Finding uses narrows it, and
//! types that must be equal are merged. Mutually recursive definitions are inferred
//! together.

use crate::ir;
use crate::op::Op;
use crate::resolve::{Annotation, Body, Expr, ExprKind};
use crate::state::State;
use crate::types::{Con, Mask, Prim, Signature, Type};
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

/// What is known about a type.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Shape {
    Any,
    Scalar(Mask),
    Con(Con, Vec<Ty>),
}

impl Shape {
    /// The scalars it could be, or `None` if it isn't limited to scalars.
    fn mask(&self) -> Option<Mask> {
        match self {
            Shape::Scalar(mask) => Some(*mask),
            _ => None,
        }
    }

    fn is_decided(&self) -> bool {
        match self {
            Shape::Any => false,
            Shape::Scalar(mask) => mask.single().is_some(),
            Shape::Con(..) => true,
        }
    }
}

#[derive(Debug)]
enum Node {
    Same(Ty),
    Root(Shape, Option<Reason>),
}

/// Why two types can't be the same.
enum Clash {
    Different,
    /// One would have to contain itself.
    Infinite,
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
    /// What the current unification replaced, to undo it if it fails.
    trail: Vec<(Ty, Node)>,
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
        trail: Vec::new(),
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
            let mut fix = |ty: Ty, expected: &Type, span: Span| {
                let expected =
                    engine.fixed(expected, span, format!("{source} has `{expected}` here"));
                engine.unify(ty, expected, span);
            };
            for (param, expected) in main.params.iter().zip(&signature.params) {
                let index = param.0 as usize;
                fix(locals[index], expected, input.body.locals[index].span);
            }
            fix(returns[0], &signature.ret, main.span);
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
    fn new_type(&mut self, shape: Shape, reason: Option<Reason>) -> Ty {
        self.nodes.push(Node::Root(shape, reason));
        Ty(self.nodes.len() - 1)
    }

    fn any(&mut self) -> Ty {
        self.new_type(Shape::Any, None)
    }

    fn fixed(&mut self, ty: &Type, span: Span, text: impl Into<String>) -> Ty {
        let shape = match ty {
            Type::Prim(prim) => Shape::Scalar(Mask::of(*prim)),
            Type::Con(con, parts) => {
                // The reason for the whole type explains its parts too.
                let text = text.into();
                let parts = parts.iter().map(|part| self.fixed(part, span, &*text)).collect();
                return self.new_type(Shape::Con(*con, parts), Some(Reason { span, text }));
            }
        };
        self.new_type(shape, Some(Reason { span, text: text.into() }))
    }

    fn scalar(&mut self, prim: Prim, span: Span, text: impl Into<String>) -> Ty {
        self.fixed(&prim.into(), span, text)
    }

    fn annotated(&mut self, annotation: &Option<Annotation>) -> Ty {
        match annotation {
            Some(a) => self.fixed(&a.ty, a.span, format!("declared `{}` here", a.ty)),
            None => self.any(),
        }
    }

    fn root(&self, mut ty: Ty) -> (Ty, &Shape, &Option<Reason>) {
        loop {
            match &self.nodes[ty.0] {
                Node::Same(next) => ty = *next,
                Node::Root(shape, reason) => return (ty, shape, reason),
            }
        }
    }

    fn shape(&self, ty: Ty) -> &Shape {
        self.root(ty).1
    }

    fn set(&mut self, ty: Ty, node: Node) {
        let old = std::mem::replace(&mut self.nodes[ty.0], node);
        self.trail.push((ty, old));
    }

    /// Describes a type in a message.
    fn describe(&self, shape: &Shape) -> String {
        match shape {
            Shape::Any => "a value".into(),
            Shape::Scalar(mask) => mask.to_string(),
            Shape::Con(..) => format!("`{}`", self.show(shape)),
        }
    }

    /// Writes a type as in source, with `_` for what isn't known.
    fn show(&self, shape: &Shape) -> String {
        match shape {
            Shape::Any => "_".into(),
            Shape::Scalar(mask) => mask.single().map_or("_".into(), |p| p.to_string()),
            Shape::Con(con, parts) => {
                con.show(&parts.iter().map(|p| self.show(self.shape(*p))).collect::<Vec<_>>())
            }
        }
    }

    /// Makes two types the same. `found` is the type of what is at `span`.
    fn unify(&mut self, found: Ty, expected: Ty, span: Span) {
        self.trail.clear();
        let Err(clash) = self.merge(found, expected) else { return };
        // Report the types as they were.
        while let Some((ty, old)) = self.trail.pop() {
            self.nodes[ty.0] = old;
        }
        let with_reason = |ty| {
            let (_, shape, reason) = self.root(ty);
            (shape.clone(), reason.clone())
        };
        let (found, expected) = (with_reason(found), with_reason(expected));
        match clash {
            Clash::Different => self.mismatch(span, found, expected),
            Clash::Infinite => {
                let label = format!("this is {}", self.describe(&found.0));
                let diagnostic = Diagnostic::at(span, "this type would contain itself", label)
                    .note(format!("it must be the same as {}", self.describe(&expected.0)));
                self.diagnostics.push(diagnostic);
            }
        }
    }

    fn merge(&mut self, found: Ty, expected: Ty) -> Result<(), Clash> {
        let (found, found_shape, found_reason) = self.root(found);
        let (expected, expected_shape, expected_reason) = self.root(expected);
        if found == expected {
            return Ok(());
        }
        let mut parts = None;
        let shape = match (found_shape, expected_shape) {
            (Shape::Any, other) | (other, Shape::Any) => {
                if self.contains(other, found) || self.contains(other, expected) {
                    return Err(Clash::Infinite);
                }
                other.clone()
            }
            (Shape::Scalar(a), Shape::Scalar(b)) => {
                Shape::Scalar(a.meet(*b).ok_or(Clash::Different)?)
            }
            (Shape::Con(a, a_parts), Shape::Con(b, b_parts))
                if a == b && a_parts.len() == b_parts.len() =>
            {
                parts = Some((a_parts.clone(), b_parts.clone()));
                expected_shape.clone()
            }
            _ => return Err(Clash::Different),
        };
        // Keep the reason that explains the narrower type.
        let reason = match shape == *expected_shape && expected_reason.is_some() {
            true => expected_reason.clone(),
            false => found_reason.clone().or(expected_reason.clone()),
        };
        self.set(expected, Node::Root(shape, reason));
        self.set(found, Node::Same(expected));
        for (a, b) in parts.iter().flat_map(|(a, b)| a.iter().zip(b)) {
            self.merge(*a, *b)?;
        }
        Ok(())
    }

    /// Whether `root` is part of a type.
    fn contains(&self, shape: &Shape, root: Ty) -> bool {
        let Shape::Con(_, parts) = shape else { return false };
        parts.iter().any(|part| {
            let (part, shape, _) = self.root(*part);
            part == root || self.contains(shape, root)
        })
    }

    /// Limits a type to some scalars, returning whether it could be.
    fn narrow(&mut self, ty: Ty, allowed: Mask, reason: Reason, span: Span) -> bool {
        let (root, shape, old) = self.root(ty);
        let met = match shape {
            Shape::Any => Some(allowed),
            Shape::Scalar(mask) => mask.meet(allowed),
            Shape::Con(..) => None,
        };
        match met {
            Some(met) if shape.mask() == Some(met) => {}
            Some(met) => self.nodes[root.0] = Node::Root(Shape::Scalar(met), Some(reason)),
            None => {
                let found = (shape.clone(), old.clone());
                self.mismatch(span, found, (Shape::Scalar(allowed), Some(reason)));
                return false;
            }
        }
        true
    }

    fn mismatch(
        &mut self,
        span: Span,
        (found_shape, found_reason): (Shape, Option<Reason>),
        (expected_shape, expected_reason): (Shape, Option<Reason>),
    ) {
        let (found, expected) = (self.describe(&found_shape), self.describe(&expected_shape));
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
        let (found, expected) = (found_shape.mask(), expected_shape.mask());
        if expected == Some(Mask::of(Prim::Bool)) {
            diagnostic = diagnostic.note("Abel has no truthiness: compare the value explicitly");
        } else if let (Some(found), Some(expected)) = (found, expected)
            && found.is_within(Mask::NUMBER)
            && expected.is_within(Mask::NUMBER)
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
            ExprKind::Unit => self.scalar(Prim::Unit, expr.span, "this has no value"),
            ExprKind::Bool(_) => self.scalar(Prim::Bool, expr.span, "this is a boolean"),
            ExprKind::Char(_) => self.scalar(Prim::Char, expr.span, "this is a character"),
            ExprKind::Int(_) => self.new_type(Shape::Scalar(Mask::NUMBER), None),
            ExprKind::Float(_) => {
                let text = "this is a decimal number".to_owned();
                self.new_type(Shape::Scalar(Mask::FLOAT), Some(Reason { span: expr.span, text }))
            }
            ExprKind::Local(local) => self.types[current].locals[local.0 as usize],
            ExprKind::Value(id) => {
                if let Some(index) = inputs.iter().position(|i| i.id == Some(*id)) {
                    return self.types[index].returns[0];
                }
                let def = self.state.def(*id);
                let ty = self.state.value_type(*id).clone();
                self.fixed(&ty, def.span, format!("`{}` is `{ty}`", def.name))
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
                        self.fixed(ty, *span, format!("`{}` takes `{ty}` here", def.name))
                    })
                    .collect();
                self.call(args, &params);
                let ret = signature.ret;
                self.fixed(&ret, expr.span, format!("`{}` returns `{ret}`", def.name))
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
                if let (root, shape, None) = self.root(then_ty)
                    && shape.is_decided()
                {
                    let text = format!("this branch is {}", self.describe(shape));
                    let reason = Some(Reason { span: result_span(then), text });
                    self.nodes[root.0] = Node::Root(shape.clone(), reason);
                }
                self.unify(other_ty, then_ty, result_span(other));
                then_ty
            }
            ExprKind::Loop(id, bindings, body) => {
                self.bindings(bindings);
                let result = self.any();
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
                let expected = self.annotated(&Some(annotation.clone()));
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
                && self.shape(ty).mask().is_some_and(|m| m.contains(to))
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
                    let (root, shape, reason) = self.root(first);
                    if reason.as_ref().is_none_or(|r| r.span == head) {
                        let text = format!("this is {}", self.describe(shape));
                        let reason = Some(Reason { span: result_span(&args[0]), text });
                        self.nodes[root.0] = Node::Root(shape.clone(), reason);
                    }
                    self.unify(ty, first, span);
                }
            }
        }
        match op.result() {
            Some(prim) => self.scalar(prim, expr.span, format!("this is `{prim}`")),
            None => operand.unwrap_or_else(|| self.any()),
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
        let (root, shape, _) = self.root(ty);
        if let Shape::Con(_, parts) = shape {
            for part in parts.clone() {
                self.default(part, span, what);
            }
            return;
        }
        if shape.is_decided() {
            return;
        }
        let mask = shape.mask().filter(|mask| mask.is_within(Mask::ORDERED));
        let choice = mask.and_then(|m| [Prim::S64, Prim::F64].into_iter().find(|p| m.contains(*p)));
        let mask = match choice {
            Some(prim) => Mask::of(prim),
            _ => {
                let diagnostic = Diagnostic::at(span, format!("can't infer {what}"), "")
                    .note("add an annotation, such as `^s64`");
                self.diagnostics.push(diagnostic);
                // Report it once.
                Mask::of(Prim::Unit)
            }
        };
        self.nodes[root.0] = Node::Root(Shape::Scalar(mask), None);
    }

    /// The final type, once everything is decided.
    fn complete(&self, ty: Ty) -> Type {
        match self.shape(ty) {
            Shape::Any => unreachable!("`settle` decides every type"),
            Shape::Scalar(mask) => mask.single().unwrap().into(),
            Shape::Con(con, parts) => {
                Type::Con(*con, parts.iter().map(|part| self.complete(*part)).collect())
            }
        }
    }

    fn output(&mut self) -> Output {
        let input = &self.inputs[self.current];
        let body = &input.body;
        let types = &self.types[self.current];
        let locals: Vec<Type> = types.locals.iter().map(|ty| self.complete(*ty)).collect();
        let returns: Vec<Type> = types.returns.iter().map(|ty| self.complete(*ty)).collect();
        let main = &body.functions[0];
        let signature = Signature {
            params: main.params.iter().map(|p| locals[p.0 as usize].clone()).collect(),
            ret: returns[0].clone(),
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
        let ty = self.complete(self.types[self.current].exprs[expr.id]);
        let kind = match &expr.kind {
            ExprKind::Unit => ir::ExprKind::Unit,
            ExprKind::Bool(value) => ir::ExprKind::Bool(*value),
            ExprKind::Char(c) => ir::ExprKind::Char(*c),
            ExprKind::Int(value) => self.int(*value, ty.prim(), expr.span),
            ExprKind::Float(text) => self.float(text, ty.prim(), expr.span),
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
                        ty: self.complete(locals[local.0 as usize]),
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

#[cfg(test)]
mod tests {
    use super::*;
    use abel_syntax::Sources;

    fn with_engine(test: impl FnOnce(&mut Engine, Span)) {
        let state = State::default();
        let mut engine = Engine {
            state: &state,
            nodes: Vec::new(),
            trail: Vec::new(),
            diagnostics: Vec::new(),
            inputs: &[],
            types: Vec::new(),
            current: 0,
        };
        let file = Sources::default().add("test", "x");
        test(&mut engine, Span { file, start: 0, end: 1 });
    }

    fn function(engine: &mut Engine, parts: &[Ty]) -> Ty {
        engine.new_type(Shape::Con(Con::Fn, parts.to_vec()), None)
    }

    fn message(engine: &mut Engine) -> String {
        let [diagnostic] = &engine.diagnostics[..] else { panic!("{:?}", engine.diagnostics) };
        diagnostic.message.clone()
    }

    #[test]
    fn parts_are_unified() {
        with_engine(|e, span| {
            let (a, b) = (e.any(), e.any());
            let number = e.new_type(Shape::Scalar(Mask::NUMBER), None);
            let byte = e.scalar(Prim::U8, span, "");
            let boolean = e.scalar(Prim::Bool, span, "");
            // (Fn [a (Fn [a] b)] number) and (Fn [u8 c] a), where c is unknown
            let inner = function(e, &[a, b]);
            let left = function(e, &[a, inner, number]);
            let c = e.any();
            let right = function(e, &[byte, c, a]);
            e.unify(left, right, span);
            e.unify(b, boolean, span);
            assert!(e.diagnostics.is_empty());
            assert_eq!(e.complete(left).to_string(), "(Fn [u8 (Fn [u8] bool)] u8)");
            assert_eq!(e.complete(left), e.complete(right));
            assert_eq!(e.complete(c).to_string(), "(Fn [u8] bool)");
        });
    }

    #[test]
    fn a_failure_reports_whole_types_and_changes_nothing() {
        with_engine(|e, span| {
            let (a, byte) = (e.any(), e.scalar(Prim::U8, span, ""));
            let (boolean, character) =
                (e.scalar(Prim::Bool, span, ""), e.scalar(Prim::Char, span, ""));
            let left = function(e, &[a, boolean]);
            let right = function(e, &[byte, character]);
            e.unify(left, right, span);
            assert_eq!(message(e), "expected `(Fn [u8] char)`, found `(Fn [_] bool)`");
            assert_eq!(*e.shape(a), Shape::Any);
        });
        with_engine(|e, span| {
            let byte = e.scalar(Prim::U8, span, "");
            let (one, two) = (function(e, &[byte, byte]), function(e, &[byte, byte, byte]));
            e.unify(one, two, span);
            assert_eq!(message(e), "expected `(Fn [u8 u8] u8)`, found `(Fn [u8] u8)`");
        });
        with_engine(|e, span| {
            let byte = e.scalar(Prim::U8, span, "");
            let one = function(e, &[byte, byte]);
            let reason = Reason { span, text: String::new() };
            assert!(!e.narrow(one, Mask::NUMBER, reason, span));
            assert_eq!(message(e), "expected a number, found `(Fn [u8] u8)`");
        });
    }

    #[test]
    fn infinite_types_are_errors() {
        with_engine(|e, span| {
            let (a, byte) = (e.any(), e.scalar(Prim::U8, span, ""));
            let inner = function(e, &[a, byte]);
            let outer = function(e, &[byte, inner]);
            e.unify(a, outer, span);
            assert_eq!(message(e), "this type would contain itself");
        });
        // The cycle can also arise between the parts of two types.
        with_engine(|e, span| {
            let (a, b) = (e.any(), e.any());
            let (fa, fb) = (function(e, &[a]), function(e, &[b]));
            let (left, right) = (function(e, &[a, b]), function(e, &[fb, fa]));
            e.unify(left, right, span);
            assert_eq!(message(e), "this type would contain itself");
        });
    }

    #[test]
    fn undecided_parts_get_defaults() {
        with_engine(|e, span| {
            let number = e.new_type(Shape::Scalar(Mask::NUMBER), None);
            let float = e.new_type(Shape::Scalar(Mask::FLOAT), None);
            let ty = function(e, &[number, float]);
            e.default(ty, span, "this");
            assert_eq!(e.complete(ty).to_string(), "(Fn [s64] f64)");
            let any = e.any();
            let ty = function(e, &[any]);
            e.default(ty, span, "the type of `x`");
            assert_eq!(message(e), "can't infer the type of `x`");
        });
    }
}
