//! Numbers of different types that meet.
//!
//! A number is converted without being asked to only if the other type holds every value of
//! its own, so this never rounds or traps. Everything else must be written.
//!
//! What an operation converts its operands to depends on all of their types, so it waits
//! until they are known. If inference comes to a halt, `decide` settles what is left. It
//! considers all remaining uses of a type together, so the order of expressions doesn't
//! matter.
//!
//! Where a protocol was written as the type of something, a value whose type implements it
//! becomes dynamic. Only a declared type does that, and it is passed on to what gives the value:
//! the branches of an `if`, or the items of a literal. So this doesn't depend on the order of
//! expressions either.

use super::{Engine, Node, Pending, Reason, Shape, Ty, result_span};
use crate::DefId;
use crate::ir;
use crate::op::Op;
use crate::resolve::{Expr, ExprKind, PatternKind};
use crate::state::{Dynamic, INSIDE};
use crate::types::{Con, Mask, Prim, ProtocolName, Type};
use abel_syntax::{Diagnostic, Span};
use std::collections::BTreeMap;
use std::sync::Arc;

#[derive(Clone, Copy)]
pub(crate) enum Literal {
    Int(i128),
    Float,
}

/// A value that may have to be converted.
#[derive(Clone, Copy)]
pub(super) struct Part {
    ty: Ty,
    expr: usize,
    span: Span,
    literal: Option<Literal>,
    /// The definition it is in.
    index: usize,
}

/// Values that are converted to one type.
#[derive(Clone)]
pub(super) struct Join<'a> {
    parts: Vec<Part>,
    /// The type they are converted to.
    to: Ty,
    rule: Rule<'a>,
}

#[derive(Clone, Copy)]
enum Rule<'a> {
    /// The type is decided elsewhere. There is one part.
    Expected,
    /// The same, for a type that was written. A value can become dynamic for it.
    Declared,
    /// The table decides it, and it must be one of these.
    Operands { accepts: Mask, name: &'a str },
    /// The arguments for a parameter that is only a type variable. The variable may be
    /// decided by the types of other arguments too.
    Shared { accepts: Option<Mask>, elsewhere: bool },
    /// The same for anything that can be compared.
    Compared { op: Op, name: &'a str, head: Span },
}

/// Whether a type holds every value of another. This decides what is converted without being
/// asked to where a type is expected.
fn converts(from: Prim, to: Prim) -> bool {
    match (from.is_float(), to) {
        (true, _) => to.is_float() && from.bits() <= to.bits(),
        (false, Prim::F32) => from.bits() <= 16,
        (false, Prim::F64) => from.bits() <= 32,
        _ => to.range().0 <= from.range().0 && from.range().1 <= to.range().1,
    }
}

/// The smallest type that holds every value of some others, if there is one. Integers only
/// become decimals if they meet some.
fn join(types: Mask) -> Option<Prim> {
    let has_float = types.meet(Mask::FLOAT).is_some();
    let all = Prim::ALL.into_iter().filter(|to| Mask::NUMBER.contains(*to));
    all.filter(|to| to.is_float() == has_float)
        .filter(|to| types.filter(|from| !converts(from, *to)).is_none())
        .min_by_key(|to| (to.bits(), to.is_signed()))
}

impl Literal {
    pub(super) fn fits(self, ty: Prim) -> bool {
        match self {
            Literal::Float => ty.is_float(),
            Literal::Int(value) => match ty {
                Prim::F32 => (value as f32) as i128 == value,
                Prim::F64 => (value as f64) as i128 == value,
                _ => (ty.range().0..=ty.range().1).contains(&value),
            },
        }
    }

    fn default(self) -> Prim {
        match self {
            Literal::Int(_) => Prim::S64,
            Literal::Float => Prim::F64,
        }
    }
}

/// The number types a shape could still be, if nothing else is possible.
fn number(shape: &Shape) -> Option<Mask> {
    shape.mask().filter(|mask| mask.is_within(Mask::NUMBER))
}

/// Whether something can't be a number.
fn is_other(shape: &Shape) -> bool {
    matches!(shape, Shape::Items(..)) || shape.is_decided() && number(shape).is_none()
}

pub(super) fn literal(expr: &Expr) -> Option<Literal> {
    match &expr.kind {
        ExprKind::Int(value) => Some(Literal::Int(*value)),
        ExprKind::Float(_) => Some(Literal::Float),
        _ => None,
    }
}

impl<'a> Engine<'a> {
    fn part(&mut self, expr: &'a Expr) -> Part {
        let ty = self.expr(expr);
        let span = result_span(expr);
        Part { ty, expr: expr.id, span, literal: literal(expr), index: self.current }
    }

    /// Infers an expression where a type is expected.
    pub(super) fn expect(&mut self, expr: &'a Expr, to: Ty) {
        let part = self.part(expr);
        self.require(Pending::Join(Join { parts: vec![part], to, rule: Rule::Expected }));
    }

    /// Infers an expression for a type that something else decides, such as the field of a
    /// record. If that was declared with a protocol, the value can become dynamic.
    pub(super) fn awaited_type(&mut self, expr: &'a Expr, to: Ty) {
        let part = self.part(expr);
        let rule = Rule::Declared;
        self.require(Pending::Join(Join { parts: vec![part], to, rule }));
    }

    /// Infers an expression where a type was declared.
    pub(super) fn declared(&mut self, expr: &'a Expr, to: Ty, declared: &Type) {
        if !self.state.has_dynamic(declared) {
            return self.expect(expr, to);
        }
        if !self.pass_on(expr, to, declared) {
            return self.awaited_type(expr, to);
        }
        self.types[self.current].exprs[expr.id] = to;
        self.types[self.current].spans[expr.id] = Some(expr.span);
    }

    /// Passes a declared type on to the expressions that give the value or its parts. Returns
    /// whether there are such expressions.
    fn pass_on(&mut self, expr: &'a Expr, to: Ty, declared: &Type) -> bool {
        match &expr.kind {
            ExprKind::If(condition, then, other, head) => {
                self.condition(condition, *head);
                self.declared(then, to, declared);
                self.declared(other, to, declared);
            }
            ExprKind::Match(value, arms, _) => {
                let ty = self.expr(value);
                for (pattern, body) in arms {
                    self.pattern(pattern, ty);
                    self.declared(body, to, declared);
                }
            }
            ExprKind::Let(bindings, body) => {
                self.bindings(bindings);
                self.declared(body, to, declared);
            }
            ExprKind::Do(first, last) => {
                for expr in first {
                    self.expr(expr);
                }
                self.declared(last, to, declared);
            }
            ExprKind::Loop(id, _, bindings, body) => {
                self.bindings(bindings);
                self.types[self.current].loops.insert(*id, to);
                self.declared(body, to, declared);
            }
            ExprKind::Array(all) | ExprKind::Vector(all) | ExprKind::Set(all) => {
                let con = match &expr.kind {
                    ExprKind::Vector(_) => self.state.core_con("Vec"),
                    ExprKind::Set(_) => self.state.core_con("Set"),
                    _ => Con::Array,
                };
                let Some([(item, declared)]) = self.parts_of(con, to, declared) else {
                    return false;
                };
                all.iter().for_each(|expr| self.declared(expr, item, &declared));
                if let ExprKind::Set(_) = &expr.kind {
                    self.compare_items(item, "#{}", all.first(), expr.span);
                }
            }
            ExprKind::Map(entries) => {
                let con = self.state.core_con("Map");
                let Some(parts) = self.parts_of::<2>(con, to, declared) else { return false };
                for (index, expr) in entries.iter().enumerate() {
                    let (ty, declared) = &parts[index % 2];
                    self.declared(expr, *ty, declared);
                }
                self.compare_items(parts[0].0, "{}", entries.first(), expr.span);
            }
            ExprKind::Op(Op::Atom, _, _, all) => {
                let Some([(item, declared)]) = self.parts_of(Con::Atom, to, declared) else {
                    return false;
                };
                all.iter().for_each(|expr| self.declared(expr, item, &declared));
            }
            ExprKind::Make(maker, name, args) => {
                let Type::Con(con, arguments) = declared else { return false };
                let (ty, fields) = self.maker(*maker, args.len(), expr.span);
                let Shape::Con(own, _) = self.shape(ty) else { unreachable!() };
                if own != con || fields.len() != args.len() {
                    return false;
                }
                self.unify(ty, to, expr.span);
                let tys = self.explain_fields(&fields, name);
                for ((arg, field), ty) in args.iter().zip(&fields).zip(tys) {
                    let declared = field.declared.substitute(arguments);
                    let is_open = matches!(field.declared, Type::Var(_));
                    if is_open && !self.state.has_dynamic(&declared) {
                        // As if nothing was declared around it.
                        let found = self.expr(arg);
                        self.unify(found, ty, result_span(arg));
                    } else {
                        self.declared(arg, ty, &declared);
                    }
                }
            }
            _ => return false,
        }
        true
    }

    /// The arguments of a type, if it is a certain one.
    fn parts_of<const N: usize>(
        &self,
        con: Con,
        ty: Ty,
        declared: &Type,
    ) -> Option<[(Ty, Type); N]> {
        let (Type::Con(known, declared), Shape::Con(_, parts)) = (declared, self.shape(ty)) else {
            return None;
        };
        let parts: Vec<_> = parts.iter().copied().zip(declared.iter().cloned()).collect();
        parts.try_into().ok().filter(|_| *known == con)
    }

    /// Infers arguments for parameters that are written with type variables.
    pub(super) fn arguments(&mut self, args: &'a [Expr], params: &[Type], vars: &[Ty], tys: &[Ty]) {
        let accepts: Vec<_> = vars.iter().map(|var| number(self.shape(*var))).collect();
        let mut shared: BTreeMap<u32, Vec<Part>> = BTreeMap::new();
        for ((arg, param), ty) in args.iter().zip(params).zip(tys) {
            match param {
                Type::Var(var) => {
                    let part = self.part(arg);
                    shared.entry(*var).or_default().push(part);
                }
                _ => self.declared(arg, *ty, param),
            }
        }
        for (var, parts) in shared {
            let is_part = |param: &&Type| !matches!(param, Type::Var(_)) && param.mentions(var);
            let elsewhere = params.iter().find(is_part).is_some();
            let (to, accepts) = (vars[var as usize], accepts[var as usize]);
            if parts.len() == 1 && !elsewhere && accepts != Some(Mask::FLOAT) {
                self.unify(parts[0].ty, to, parts[0].span);
                continue;
            }
            let rule = Rule::Shared { accepts, elsewhere };
            self.require(Pending::Join(Join { parts, to, rule }));
        }
    }

    /// Infers the operands of an operation on numbers, returning the type they are
    /// converted to.
    pub(super) fn operands(
        &mut self,
        args: &'a [Expr],
        accepts: Mask,
        name: &'a str,
        head: Span,
    ) -> Ty {
        // Integers become decimals where those are needed.
        let allowed = if accepts == Mask::FLOAT { Mask::NUMBER } else { accepts };
        let mut parts = Vec::new();
        for arg in args {
            let part = self.part(arg);
            let text = format!("`{name}` needs {allowed}");
            if self.narrow(part.ty, allowed, Reason { span: head, text }, part.span) {
                parts.push(part);
            }
        }
        let text = format!("`{name}` needs {accepts}");
        let to = self.new_type(Shape::Scalar(accepts), Some(Reason { span: head, text }));
        // Anything else was reported.
        if parts.len() == args.len() {
            self.require(Pending::Join(Join { parts, to, rule: Rule::Operands { accepts, name } }));
        }
        to
    }

    pub(super) fn compared(&mut self, args: &'a [Expr], op: Op, name: &'a str, head: Span) {
        let parts: Vec<_> = args.iter().map(|arg| self.part(arg)).collect();
        if op == Op::SameNumber {
            for part in &parts {
                let reason = Reason { span: head, text: format!("`{name}` compares numbers") };
                if !self.narrow(part.ty, Mask::NUMBER, reason, part.span) {
                    return;
                }
            }
        }
        let to = self.any();
        self.require(Pending::Join(Join { parts, to, rule: Rule::Compared { op, name, head } }));
    }

    /// Gives a name that starts as a literal a type of its own.
    pub(super) fn name_literal(&mut self, value: &'a Expr, ty: Ty) {
        if literal(value).is_some()
            && let (root, Shape::Scalar(mask), reason) = self.root(ty)
            && let Some(mask) = mask.meet(Mask::NAMED)
            && let Some(mask) = mask.filter(|prim| literal(value).unwrap().fits(prim))
        {
            let text = "this starts as a literal".to_owned();
            let reason = reason.clone().or(Some(Reason { span: value.span, text }));
            self.nodes[root.0] = Node::Root(Shape::Scalar(mask), reason);
        }
    }

    /// Makes all parts the same type, without conversion.
    fn equate(&mut self, join: &Join<'a>) {
        let first = join.parts[0];
        if let (root, shape, None) = self.root(first.ty)
            && *shape != Shape::Any
            && join.parts.len() > 1
        {
            let text = format!("this is {}", self.describe(shape));
            let reason = Some(Reason { span: first.span, text });
            self.nodes[root.0] = Node::Root(shape.clone(), reason);
        }
        match join.rule {
            // Report a type that doesn't fit where it is used.
            Rule::Expected | Rule::Declared => self.unify(first.ty, join.to, first.span),
            Rule::Shared { .. } => {
                for part in &join.parts {
                    self.unify(part.ty, join.to, part.span);
                }
            }
            _ => {
                for part in &join.parts[1..] {
                    self.unify(part.ty, first.ty, part.span);
                }
                self.unify(join.to, first.ty, first.span);
            }
        }
        if let Rule::Compared { op, name, head } = join.rule {
            self.require(Pending::Compare { ty: first.ty, op, name, head, span: first.span });
        }
    }

    /// Decides what to convert to if enough is known, returning whether it was.
    pub(super) fn try_join(&mut self, join: &Join<'a>) -> bool {
        match join.rule {
            Rule::Expected => return self.try_expected(join),
            Rule::Declared => return self.try_declared(join),
            _ => {}
        }
        if let Rule::Shared { elsewhere: true, .. } = join.rule {
            let shape = self.shape(join.to);
            let is_decided = shape.is_decided() || is_other(shape);
            for part in join.parts.iter().filter(|_| is_decided) {
                let parts = vec![*part];
                self.require(Pending::Join(Join { parts, to: join.to, rule: Rule::Declared }));
            }
            return is_decided;
        }
        let shapes: Vec<_> = join.parts.iter().map(|part| self.shape(part.ty).clone()).collect();
        if shapes.iter().any(is_other) {
            self.equate(join);
            return true;
        }
        let (mut fixed, mut literals) = (Vec::new(), Vec::new());
        for (part, shape) in join.parts.iter().zip(&shapes) {
            match part.literal {
                Some(literal) => literals.push((*part, literal)),
                None => match number(shape) {
                    // The decimal types often lead to the same result, and so do those of
                    // a name.
                    Some(mask)
                        if mask.single().is_some() || mask.is_named() || mask == Mask::FLOAT =>
                    {
                        fixed.push((*part, mask));
                    }
                    _ => return false,
                },
            }
        }
        if fixed.is_empty() {
            self.equate(join);
            return true;
        }
        let must_be_float = matches!(
            join.rule,
            Rule::Operands { accepts: Mask::FLOAT, .. }
                | Rule::Shared { accepts: Some(Mask::FLOAT), .. }
        );
        let common = |types: Mask| {
            // Only decimals keep their size in a division.
            let has_int = types.meet(Mask::INT).is_some();
            let wide = (must_be_float && has_int).then_some(Prim::F64);
            let mut common = self::join(types.with(wide))?;
            for (_, literal) in &literals {
                if !literal.fits(common) {
                    let own = if common.is_float() { Prim::F64 } else { literal.default() };
                    common = self::join(Mask::of(common).with(Some(own)))?;
                }
            }
            literals.iter().all(|(_, literal)| literal.fits(common)).then_some(common)
        };
        // Each choice has what those with the same possibilities could be.
        let mut groups: Vec<(Mask, usize)> = Vec::new();
        for (_, mask) in &fixed {
            match groups.iter_mut().find(|(other, _)| other == mask) {
                Some((_, count)) => *count += 1,
                None => groups.push((*mask, 1)),
            }
        }
        let mut choices: Vec<Vec<Mask>> = vec![Vec::new()];
        for (mask, count) in &groups {
            choices = (mask.subsets(*count))
                .flat_map(|set| choices.iter().map(move |all| [&all[..], &[set]].concat()))
                .collect();
        }
        let choices: Vec<_> = (choices.into_iter())
            .filter_map(|sets| {
                let types = sets.iter().fold(sets[0], |all, set| {
                    all.with(Prim::ALL.into_iter().filter(|prim| set.contains(*prim)))
                });
                Some((sets, common(types)?))
            })
            .collect();
        let Some((_, to)) = choices.first() else {
            self.report_unmixable(join, &shapes, must_be_float);
            return true;
        };
        // What a name that starts as a literal meets can decide its type.
        for (i, (mask, _)) in groups.iter().enumerate() {
            let left = mask.filter(|prim| choices.iter().any(|(sets, _)| sets[i].contains(prim)));
            if let Some(left) = left.filter(|left| left != mask) {
                for (part, _) in fixed.iter().filter(|(_, other)| other == mask) {
                    let text = format!("this is used as {left}");
                    self.narrow(part.ty, left, Reason { span: part.span, text }, part.span);
                }
                return self.try_join(join);
            }
        }
        if choices.iter().any(|(_, other)| other != to) {
            return false;
        }
        let (to, span) = (*to, join.parts[0].span);
        let ty = self.scalar(to, span, format!("this uses `{to}`"));
        for (part, _) in literals {
            let own = self.scalar(to, part.span, format!("this is `{to}`"));
            self.unify(part.ty, own, part.span);
        }
        self.unify(ty, join.to, span);
        self.convert_parts(join);
        true
    }

    /// Reports numbers for which there is no type that holds all of their values.
    fn report_unmixable(&mut self, join: &Join<'a>, shapes: &[Shape], must_be_float: bool) {
        let mut diagnostic = Diagnostic::at(join.parts[0].span, "", "");
        diagnostic.labels.clear();
        let mut found: Vec<String> = Vec::new();
        for (part, shape) in join.parts.iter().zip(shapes) {
            let what = match part.literal {
                Some(Literal::Int(value)) => value.to_string(),
                _ if number(shape) == Some(Mask::FLOAT) => "`f64`".to_owned(),
                _ if number(shape).is_some_and(Mask::is_named) => "`s64`".to_owned(),
                _ => self.describe(shape),
            };
            let text = format!("this is {what}");
            let reason = self.root(part.ty).2.clone();
            diagnostic = diagnostic.label(part.span, text);
            if let Some(reason) =
                reason.filter(|reason| part.literal.is_none() && reason.span != part.span)
            {
                diagnostic = diagnostic.label(reason.span, reason.text);
            }
            // In a division, only what can't become a decimal is the problem.
            let is_fine = |prim: Prim| converts(prim, Prim::F64);
            let is_fine = match part.literal {
                Some(literal) => literal.fits(Prim::F64),
                None => number(shape).and_then(Mask::single).is_some_and(is_fine),
            };
            if !found.contains(&what) && !(must_be_float && is_fine) {
                found.push(what);
            }
        }
        let has_float = must_be_float
            || shapes.iter().any(|shape| number(shape).is_some_and(|m| m.is_within(Mask::FLOAT)));
        diagnostic.message = match join.rule {
            Rule::Operands { name, .. } if must_be_float => format!(
                "`{name}` needs decimal numbers, but `f64` can't hold every {}",
                found.join(" or ")
            ),
            _ => format!(
                "{} can't be mixed, because no type holds all their values",
                found.join(" and ")
            ),
        };
        diagnostic = diagnostic.note(match has_float {
            true => "convert it with `(f64 ...)`, which rounds large integers",
            false => "convert one with `(s64 ...)` or `(u64 ...)`, which trap if it doesn't fit",
        });
        if let Rule::Operands { name: "/", .. } = join.rule {
            diagnostic = diagnostic.note("`quot` divides integers");
        }
        self.diagnostics.push(diagnostic);
        // Whatever uses the result needn't be reported too.
        let (span, to) = (join.parts[0].span, if has_float { Prim::F64 } else { Prim::S64 });
        let to = self.scalar(to, span, format!("this is taken to be `{to}`"));
        self.unify(join.to, to, span);
    }

    fn convert_parts(&mut self, join: &Join<'a>) {
        for part in &join.parts {
            self.types[part.index].targets.insert(part.expr, join.to);
        }
    }

    fn try_declared(&mut self, join: &Join<'a>) -> bool {
        let part = join.parts[0];
        let ((from, from_shape, _), (to, to_shape, _)) = (self.root(part.ty), self.root(join.to));
        let dynamic = match to_shape {
            Shape::Con(con, _) => self.state.dynamic(con),
            // It may turn out to be a protocol.
            Shape::Any if self.may_become_dynamic(from_shape) => return false,
            _ => None,
        };
        let Some((protocol, maker)) = dynamic.filter(|_| from != to) else {
            return self.try_expected(join);
        };
        match from_shape {
            Shape::Any => return false,
            Shape::Con(..) if from_shape == to_shape => self.equate(join),
            _ => {
                let name = self.state.def(protocol).name.clone();
                let why = vec![(part.span, format!("a `{name}` is expected here"))];
                let protocol = Arc::new(ProtocolName { id: protocol, name });
                self.needs.push((part.ty, protocol, why));
                self.hidden.push((part.index, maker));
                self.convert_parts(join);
            }
        }
        true
    }

    /// The protocols with dynamic values that a type implements, if its arguments do what they
    /// must, with what makes those values.
    pub(super) fn implements(&self, shape: &Shape) -> impl Iterator<Item = (DefId, DefId)> {
        let ty = match shape {
            Shape::Scalar(mask) => mask.single().map(Type::from),
            Shape::Con(con, parts) => {
                let parts = (0..parts.len() as u32).map(Type::Var);
                Some(Type::new(con.clone(), parts))
            }
            _ => None,
        };
        let head = ty.and_then(|ty| self.state.type_head(&ty));
        let mut all: Vec<_> = (self.state.dynamics.iter())
            .filter_map(|(protocol, dynamic)| match (dynamic, &head) {
                (Dynamic::Type(_, maker), Some(head)) => {
                    let key = (*protocol, head.clone());
                    self.state.implementations.contains_key(&key).then_some((*protocol, *maker))
                }
                _ => None,
            })
            .collect();
        all.sort();
        all.into_iter()
    }

    /// Whether a value could become dynamic, if that is what its place needs.
    fn may_become_dynamic(&self, shape: &Shape) -> bool {
        // Numbers wait for the type in any case.
        number(shape).is_none() && self.implements(shape).next().is_some()
    }

    fn try_expected(&mut self, join: &Join<'a>) -> bool {
        let part = join.parts[0];
        let ((from, from_shape, _), (to, to_shape, _)) = (self.root(part.ty), self.root(join.to));
        if part.literal.is_some() || from == to || is_other(from_shape) || is_other(to_shape) {
            self.equate(join);
            return true;
        }
        let (Some(from), Some(to)) = (number(from_shape), number(to_shape)) else { return false };
        if from.is_within(Mask::FLOAT) && to.is_named() {
            let reason = Reason { span: part.span, text: "this is a decimal number".into() };
            self.narrow(join.to, Mask::of(Prim::F64), reason, part.span);
            return false;
        }
        // A name that starts as a literal is what it is used as, if it can be.
        let allowed = [
            (part.ty, from, from.filter(|from| to.single().is_none_or(|to| converts(from, to)))),
            (join.to, to, to.filter(|to| from.single().is_none_or(|from| converts(from, to)))),
        ];
        for (ty, mask, left) in allowed {
            if let Some(left) = left.filter(|left| mask.is_named() && *left != mask) {
                let reason = Reason { span: part.span, text: format!("this is used as {left}") };
                self.narrow(ty, left, reason, part.span);
                return self.try_expected(join);
            }
        }
        let (Some(from), Some(to)) = (from.single(), to.single()) else { return false };
        match converts(from, to) {
            true => self.convert_parts(join),
            false => self.equate(join),
        }
        true
    }

    /// Settles the number types that nothing decides.
    pub(super) fn decide(&mut self) {
        loop {
            self.solve();
            // A place whose type only follows from the value, or the other way around. More
            // can follow from that, also for numbers.
            let is_open = |pending: &Pending| match pending {
                Pending::Join(join) if matches!(join.rule, Rule::Declared) => {
                    let (from, to) = (self.shape(join.parts[0].ty), self.shape(join.to));
                    (*from == Shape::Any) != (*to == Shape::Any)
                        && number(from).is_none()
                        && number(to).is_none()
                }
                _ => false,
            };
            if let Some(index) = self.pending.iter().position(is_open) {
                let Pending::Join(join) = self.pending.remove(index) else { unreachable!() };
                self.equate(&join);
                continue;
            }
            let is_deref = |pending: &Pending| matches!(pending, Pending::Deref { .. });
            if let Some(index) = self.pending.iter().position(is_deref) {
                let pending = self.pending.remove(index);
                self.deref(&pending);
                continue;
            }
            let is_inside = |pending: &Pending| match pending {
                Pending::Case { pattern, .. } => {
                    matches!(&pattern.kind, PatternKind::Case(name, ..) if name == INSIDE)
                }
                _ => false,
            };
            if let Some(index) = self.pending.iter().position(is_inside) {
                let Pending::Case { value, pattern } = self.pending.remove(index) else {
                    unreachable!()
                };
                // If nothing says what it is, it is an option.
                let inside = self.any();
                let option = self.new_type(Shape::Con(Con::Option, vec![inside]), None);
                self.unify(option, value, pattern.span);
                self.require(Pending::Case { value, pattern });
                continue;
            }
            let mut joins = Vec::new();
            for pending in &self.pending {
                if let Pending::Join(join) = pending {
                    joins.push(join.clone());
                }
            }
            if joins.is_empty() {
                return;
            }
            // What an operation returns follows from its operands, unless nothing is
            // known about those.
            let results: Vec<_> = (joins.iter())
                .filter(|join| !matches!(join.rule, Rule::Expected | Rule::Declared))
                .map(|join| self.root(join.to).0)
                .collect();
            if self.settle_shared(&joins)
                || self.propose(&joins, |ty| !results.contains(&ty))
                || self.propose(&joins, |ty| results.contains(&ty))
                || self.settle_names(&joins)
            {
                continue;
            }
            self.pending.retain(|pending| !matches!(pending, Pending::Join(_)));
            for join in &joins {
                self.equate(join);
            }
        }
    }

    /// Gives undecided types what their uses suggest: a type that they are converted to,
    /// or else one that holds everything they meet. Returns whether there was any.
    fn propose(&mut self, joins: &[Join<'a>], may_set: impl Fn(Ty) -> bool) -> bool {
        #[derive(Default)]
        struct Uses {
            upper: Vec<(Prim, Ty)>,
            lower: Vec<(Prim, Ty)>,
        }
        let mut uses: BTreeMap<usize, (Uses, Span)> = BTreeMap::new();
        for join in joins {
            let decided = |ty: Ty| number(self.shape(ty)).and_then(Mask::single);
            let is_open = |ty: Ty| {
                let (root, shape, _) = self.root(ty);
                !shape.is_decided() && !shape.mask().is_some_and(Mask::is_named) && may_set(root)
            };
            let mut known: Vec<_> =
                join.parts.iter().filter_map(|part| Some((decided(part.ty)?, part.ty))).collect();
            let to = decided(join.to).map(|prim| (prim, join.to));
            let mut add = |part: Ty, span: Span, is_upper: bool, types: &[(Prim, Ty)]| {
                let root = self.root(part).0;
                let (uses, _) = uses.entry(root.0).or_insert((Uses::default(), span));
                let list = if is_upper { &mut uses.upper } else { &mut uses.lower };
                list.extend(types);
            };
            if let Rule::Expected | Rule::Declared = join.rule {
                let part = join.parts[0];
                if let Some(to) = to
                    && is_open(part.ty)
                {
                    add(part.ty, part.span, true, &[to]);
                }
                if is_open(join.to) {
                    add(join.to, part.span, false, &known);
                }
                continue;
            }
            if let Rule::Shared { elsewhere: true, .. } = join.rule
                && is_open(join.to)
            {
                add(join.to, join.parts[0].span, false, &known);
            }
            if known.is_empty() {
                known.extend(to);
            }
            for part in &join.parts {
                if part.literal.is_none() && is_open(part.ty) {
                    add(part.ty, part.span, false, &known);
                }
            }
        }
        let mut changed = false;
        for (root, (Uses { upper, lower }, span)) in uses {
            let ty = Ty(root);
            // Another round can have made it the same as one before.
            if self.shape(ty).is_decided() || (upper.is_empty() && lower.is_empty()) {
                continue;
            }
            changed = true;
            let fits_all =
                |from: Prim| upper.iter().all(|(to, _)| *to == from || converts(from, *to));
            if let Some((_, to)) = upper.iter().find(|(prim, _)| fits_all(*prim)).or(upper.first())
            {
                self.unify(ty, *to, span);
                continue;
            }
            // If nothing holds them all, that is reported where they meet.
            let first = lower.iter().map(|(prim, _)| *prim).min().unwrap();
            let all = Mask::of(first).with(lower.iter().map(|(prim, _)| *prim));
            let mut to = join(all).unwrap_or(first);
            if self.shape(ty).mask() == Some(Mask::FLOAT) && !to.is_float() {
                to = Prim::F64;
            }
            let known = lower.iter().find(|(prim, _)| *prim == to).map(|(_, ty)| *ty);
            let to =
                known.unwrap_or_else(|| self.scalar(to, span, format!("this is used as `{to}`")));
            // The types stay separate, so that messages can explain each.
            let (_, shape, reason) = self.root(to);
            let to = (shape.clone(), reason.clone());
            let to = self.new_type(to.0, to.1);
            self.unify(ty, to, span);
        }
        changed
    }

    /// Literals that start something whose type follows from its uses, such as the first
    /// argument of `reduce`, are treated like names that start as literals.
    fn settle_shared(&mut self, joins: &[Join<'a>]) -> bool {
        let mut changed = false;
        for join in joins {
            if let Rule::Shared { elsewhere: true, .. } = join.rule
                && join.parts.iter().all(|part| part.literal.is_some())
                && let Shape::Any | Shape::Scalar(_) = self.shape(join.to)
                && self.shape(join.to).mask().is_none_or(|mask| !mask.is_within(Mask::NAMED))
            {
                let to = join.to;
                for part in &join.parts {
                    self.unify(part.ty, to, part.span);
                }
                if let (root, Shape::Scalar(mask), reason) = self.root(to)
                    && let Some(mask) = mask.meet(Mask::NAMED)
                    && let Some(mask) = mask.filter(|prim| {
                        join.parts.iter().all(|part| part.literal.unwrap().fits(prim))
                    })
                {
                    self.nodes[root.0] = Node::Root(Shape::Scalar(mask), reason.clone());
                    changed = true;
                }
            }
        }
        changed
    }

    fn settle_names(&mut self, joins: &[Join<'a>]) -> bool {
        let all = joins.iter().flat_map(|join| join.parts.iter().map(|p| p.ty).chain([join.to]));
        let mut changed = false;
        for ty in all {
            if let (root, Shape::Scalar(mask), reason) = self.root(ty)
                && mask.is_named()
            {
                let shape = Shape::Scalar(Mask::of(Prim::S64));
                self.nodes[root.0] = Node::Root(shape, reason.clone());
                changed = true;
            }
        }
        changed
    }

    /// Lowers an expression, converting its value if the place it is in needs that.
    pub(super) fn lower(&mut self, expr: &'a Expr) -> ir::Expr {
        let value = self.lower_value(expr);
        let Some(target) = self.types[self.current].targets.get(&expr.id) else { return value };
        let to = self.complete(*target);
        self.convert(value, to)
    }

    fn convert(&mut self, value: ir::Expr, to: Type) -> ir::Expr {
        if value.ty == to {
            return value;
        }
        if let Type::Con(con, _) = &to
            && let Some((_, maker)) = self.state.dynamic(con)
        {
            let (span, callee) = (value.span, self.instance(maker, vec![value.ty.clone()]));
            return ir::Expr::new(to, span, ir::ExprKind::Call(callee, vec![value]));
        }
        let (span, op) = (value.span, Op::Convert(to.prim()));
        ir::Expr::new(to, span, ir::ExprKind::Op(op, vec![value]))
    }

    pub(super) fn lower_comparison(&mut self, op: Op, args: &'a [Expr]) -> ir::ExprKind {
        let op = if op == Op::SameNumber { Op::Eq } else { op };
        ir::ExprKind::Op(op, args.iter().map(|arg| self.lower(arg)).collect())
    }
}
