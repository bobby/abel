//! Numbers of different types that meet.
//!
//! What an operation converts its operands to depends on all of their types, so it waits
//! until they are known. If inference comes to a halt, `decide` settles what is left. It
//! considers all remaining uses of a type together, so the order of expressions doesn't
//! matter.

use super::{Engine, Node, Pending, Reason, Shape, Ty, result_span};
use crate::ir;
use crate::op::Op;
use crate::resolve::{Expr, ExprKind};
use crate::types::{Mask, Prim, Type};
use abel_syntax::{Diagnostic, Span};
use std::collections::BTreeMap;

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
    /// The table decides it, and it must be one of these.
    Operands(Mask),
    /// The arguments for a parameter that is only a type variable. The variable may be
    /// decided by the types of other arguments too.
    Shared { accepts: Option<Mask>, elsewhere: bool },
    /// The same for anything that can be compared.
    Compared { op: Op, name: &'a str, head: Span },
}

/// The type that an operation on two numbers converts them to.
fn join(a: Prim, b: Prim) -> Prim {
    let (narrow, wide) = if a.bits() <= b.bits() { (a, b) } else { (b, a) };
    match (a.is_float(), b.is_float()) {
        (true, true) => wide,
        (true, false) | (false, true) => {
            let int = if a.is_float() { b } else { a };
            match a != Prim::F64 && b != Prim::F64 && int.bits() <= 16 {
                true => Prim::F32,
                false => Prim::F64,
            }
        }
        _ if a.is_signed() == b.is_signed() => wide,
        _ if wide.is_signed() && narrow.bits() < wide.bits() => wide,
        // The signed type isn't wider, so it takes the next size.
        _ => match wide.bits() {
            8 => Prim::S16,
            16 => Prim::S32,
            _ => Prim::S64,
        },
    }
}

/// Whether a number is converted without being asked to where another type is expected.
fn converts(from: Prim, to: Prim) -> bool {
    join(from, to) == to && (from, to) != (Prim::U64, Prim::S64)
}

/// The join of several types, which doesn't depend on their order.
fn join_all(all: impl IntoIterator<Item = Prim>) -> Option<Prim> {
    let mut all: Vec<_> = all.into_iter().collect();
    all.sort();
    all.into_iter().reduce(join)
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

/// The type of a name that starts as an integer literal, before it is decided.
const NAMED: Mask = Mask::S64_OR_F64;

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
                _ => self.expect(arg, *ty),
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
        name: &str,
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
            self.require(Pending::Join(Join { parts, to, rule: Rule::Operands(accepts) }));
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
            && let Some(mask) = mask.meet(NAMED)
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
            Rule::Expected => self.unify(first.ty, join.to, first.span),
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
        if let Rule::Expected = join.rule {
            return self.try_expected(join);
        }
        if let Rule::Shared { elsewhere: true, .. } = join.rule {
            let shape = self.shape(join.to);
            let is_decided = shape.is_decided() || is_other(shape);
            for part in join.parts.iter().filter(|_| is_decided) {
                let parts = vec![*part];
                self.require(Pending::Join(Join { parts, to: join.to, rule: Rule::Expected }));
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
                        if mask.single().is_some() || mask == NAMED || mask == Mask::FLOAT =>
                    {
                        fixed.push(mask);
                    }
                    _ => return false,
                },
            }
        }
        if fixed.is_empty() {
            self.equate(join);
            return true;
        }
        if let Rule::Compared { op: Op::Eq | Op::Ne, name, head } = join.rule {
            let is_int = |mask: &Mask| mask.is_within(Mask::INT);
            let is_float = |mask: &Mask| mask.is_within(Mask::FLOAT);
            let has_float = fixed.iter().any(is_float)
                || literals.iter().any(|(_, literal)| matches!(literal, Literal::Float));
            if fixed.iter().any(is_int) && has_float {
                let message = "an integer and a decimal number are never equal";
                let mut diagnostic =
                    Diagnostic::at(head, message, format!("`{name}` compares them"));
                for (part, shape) in join.parts.iter().zip(&shapes) {
                    let text = format!("this is {}", self.describe(shape));
                    diagnostic = diagnostic.label(part.span, text);
                }
                self.diagnostics.push(diagnostic.note("use `==` to compare them by value"));
                return true;
            }
        }
        let must_be_float = matches!(
            join.rule,
            Rule::Operands(Mask::FLOAT) | Rule::Shared { accepts: Some(Mask::FLOAT), .. }
        );
        let common = |prims: &[Prim]| {
            let mut common = join_all(prims.iter().copied()).unwrap();
            for (_, literal) in &literals {
                if !literal.fits(common) && !(must_be_float && !common.is_float()) {
                    common = self::join(common, literal.default());
                }
            }
            // Only decimals keep their size in a division.
            match must_be_float && prims.iter().any(|prim| !prim.is_float()) {
                true => Prim::F64,
                false => common,
            }
        };
        let mut choices: Vec<Vec<Prim>> = vec![Vec::new()];
        for mask in &fixed {
            let prims = Prim::ALL.into_iter().filter(|prim| mask.contains(*prim));
            choices = prims
                .flat_map(|prim| choices.iter().map(move |all| [&all[..], &[prim]].concat()))
                .collect();
        }
        let to = common(&choices[0]);
        if choices.iter().any(|prims| common(prims) != to) {
            return false;
        }
        let span = join.parts[0].span;
        let ty = self.scalar(to, span, format!("this uses `{to}`"));
        for (part, literal) in literals {
            let own = if literal.fits(to) { to } else { literal.default() };
            let own = self.scalar(own, part.span, format!("this is `{own}`"));
            self.unify(part.ty, own, part.span);
        }
        self.unify(ty, join.to, span);
        self.convert_parts(join);
        true
    }

    fn convert_parts(&mut self, join: &Join<'a>) {
        for part in &join.parts {
            self.types[part.index].targets.insert(part.expr, join.to);
        }
    }

    fn try_expected(&mut self, join: &Join<'a>) -> bool {
        let part = join.parts[0];
        let ((from, from_shape, _), (to, to_shape, _)) = (self.root(part.ty), self.root(join.to));
        if part.literal.is_some() || from == to || is_other(from_shape) || is_other(to_shape) {
            self.equate(join);
            return true;
        }
        let (Some(from), Some(to)) = (number(from_shape), number(to_shape)) else { return false };
        if from.is_within(Mask::FLOAT) && to == NAMED {
            let reason = Reason { span: part.span, text: "this is a decimal number".into() };
            self.narrow(join.to, Mask::of(Prim::F64), reason, part.span);
            return false;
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
            let is_deref = |pending: &Pending| matches!(pending, Pending::Deref { .. });
            if let Some(index) = self.pending.iter().position(is_deref) {
                let pending = self.pending.remove(index);
                self.deref(&pending);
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
                .filter(|join| !matches!(join.rule, Rule::Expected))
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
                !shape.is_decided() && shape.mask() != Some(NAMED) && may_set(root)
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
            if let Rule::Expected = join.rule {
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
            let mut to = join_all(lower.iter().map(|(prim, _)| *prim)).unwrap();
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
                && self.shape(join.to).mask().is_none_or(|mask| !mask.is_within(NAMED))
            {
                let to = join.to;
                for part in &join.parts {
                    self.unify(part.ty, to, part.span);
                }
                if let (root, Shape::Scalar(mask), reason) = self.root(to)
                    && let Some(mask) = mask.meet(NAMED)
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
            if let (root, Shape::Scalar(NAMED), reason) = self.root(ty) {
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

    fn convert(&self, value: ir::Expr, to: Type) -> ir::Expr {
        if value.ty == to {
            return value;
        }
        let (span, op) = (value.span, Op::Convert(to.prim()));
        ir::Expr::new(to, span, ir::ExprKind::Op(op, vec![value]))
    }

    pub(super) fn lower_comparison(
        &mut self,
        op: Op,
        args: &'a [Expr],
        span: Span,
    ) -> ir::ExprKind {
        let op = if op == Op::SameNumber { Op::Eq } else { op };
        let [a, b] = args else { unreachable!() };
        let (a, b) = (self.lower_value(a), self.lower_value(b));
        let is_signed =
            |ty: &Type| matches!(ty, Type::Prim(prim) if prim.is_int() && prim.is_signed());
        let is_wide = |ty: &Type| *ty == Prim::U64.into();
        let first_signed = is_signed(&a.ty) && is_wide(&b.ty);
        if !first_signed && !(is_wide(&a.ty) && is_signed(&b.ty)) {
            let to = match a.ty == b.ty {
                true => a.ty.clone(),
                false => join(a.ty.prim(), b.ty.prim()).into(),
            };
            let args = vec![self.convert(a, to.clone()), self.convert(b, to)];
            return ir::ExprKind::Op(op, args);
        }
        // No type holds both, but a negative number is less than any `u64`.
        let locals = [self.new_local(&a.ty), self.new_local(&b.ty)];
        let [mut x, mut y] = locals.map(|local| self.read(local, span));
        let signed = if first_signed { &mut x } else { &mut y };
        let zero = ir::Expr::new(signed.ty.clone(), span, ir::ExprKind::Int(0));
        let test = ir::ExprKind::Op(Op::Lt, vec![signed.clone(), zero]);
        let wrap = ir::ExprKind::Op(Op::Wrap(Prim::U64), vec![signed.clone()]);
        *signed = ir::Expr::new(Prim::U64.into(), span, wrap);
        let if_negative = match op {
            Op::Eq => false,
            Op::Ne => true,
            Op::Lt | Op::Le => first_signed,
            _ => !first_signed,
        };
        let new = |kind| ir::Expr::new(Prim::Bool.into(), span, kind);
        let choice = new(ir::ExprKind::If(
            Box::new(new(test)),
            Box::new(new(ir::ExprKind::Bool(if_negative))),
            Box::new(new(ir::ExprKind::Op(op, vec![x, y]))),
        ));
        let inner = new(ir::ExprKind::Let(locals[1], Box::new(b), Box::new(choice)));
        ir::ExprKind::Let(locals[0], Box::new(a), Box::new(inner))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const NUMBERS: [Prim; 10] = [
        Prim::S8,
        Prim::S16,
        Prim::S32,
        Prim::S64,
        Prim::U8,
        Prim::U16,
        Prim::U32,
        Prim::U64,
        Prim::F32,
        Prim::F64,
    ];

    /// The smallest type that holds every value of both, found by looking at ranges.
    #[test]
    fn the_table() {
        let holds = |to: Prim, from: Prim| {
            if from.is_float() {
                return to.is_float() && to.bits() >= from.bits();
            }
            let (min, max) = from.range();
            match to {
                Prim::F32 => from.bits() <= 16,
                // Rounding is accepted here.
                Prim::F64 => true,
                _ => to.range().0 <= min && max <= to.range().1,
            }
        };
        for a in NUMBERS {
            for b in NUMBERS {
                let all = NUMBERS.into_iter().filter(|to| holds(*to, a) && holds(*to, b));
                let has_float = a.is_float() || b.is_float();
                let best = all
                    .filter(|to| to.is_float() == has_float)
                    .min_by_key(|to| (to.bits(), to.is_signed()));
                // Only `u64` with a signed type has none.
                assert_eq!(join(a, b), best.unwrap_or(Prim::S64), "{a} {b}");
                assert_eq!(join(a, b), join(b, a));
                assert_eq!(converts(a, b), best == Some(b), "{a} {b}");
            }
        }
    }
}
