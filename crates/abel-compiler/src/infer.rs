//! Finds the type of every expression and produces typed code.
//!
//! Each type starts out as anything, or as a set of possible scalar types: a number
//! literal starts with all number types, for example. Finding uses narrows it, and
//! types that must be equal are merged. Mutually recursive definitions are inferred
//! together.

mod collections;
mod convert;
mod suspend;

use self::convert::{Literal, literal};
use self::suspend::{Bound, Chain, Target};
use crate::ir;
use crate::layout::Layouts;
use crate::modes::{Declared, Modes};
use crate::op::{Maker, Op, Scheme};
use crate::resolve::{
    Annotation, Body, Expr, ExprKind, Pattern, PatternKind, arity_error, count, unknown_field,
};
use crate::state::{DefKind, Field, State, TypeKind};
use crate::types::{
    Collection, Collections, Con, Generic, Limits, Mask, Named, Need, Prim, ProtocolName,
    Signature, Type,
};
use crate::{DefId, LocalId};
use crate::{matching, own};
use abel_syntax::{Diagnostic, Span};
use std::collections::{BTreeMap, HashMap};
use std::sync::Arc;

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
    /// One of some types of collections, whose parts have these types.
    Items(Collections, Parts),
    /// Whether a function may suspend, if that isn't known.
    Suspension,
}

/// The types of a collection's keys, values and items.
type Parts = [Ty; 3];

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
            Shape::Any | Shape::Suspension | Shape::Items(..) => false,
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

/// The type of a field in a certain value.
struct FieldTy {
    ty: Ty,
    /// The type as declared, with variables for the value's type arguments.
    declared: Type,
    span: Option<Span>,
}

/// The types that the parts of an operation's type stand for.
#[derive(Default)]
struct Vars {
    any: Option<Ty>,
    collection: Option<Ty>,
    suspension: Option<Ty>,
    parts: Option<Parts>,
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
    /// Whether it must have one type, so that it can't be generic.
    pub concrete: bool,
    /// For a method of an implementation, how many of its type variables belong to the
    /// type that implements the protocol.
    pub implementation: Option<usize>,
}

/// What inference finds out about a group of definitions.
pub struct Solved {
    pub all: Vec<Inferred>,
    pub requests: Vec<Request>,
    /// Types without variables that must implement protocols.
    pub needs: Vec<Need>,
}

/// What inference finds out about a definition.
pub enum Inferred {
    Code(Output),
    /// Its code depends on the types it is used with.
    Generic(Generic, Chain),
}

/// A specialized function that code refers to and that doesn't exist yet. The first gets
/// the next free `DefId`, and the others follow.
pub struct Request {
    pub generic: DefId,
    pub args: Arc<[Type]>,
}

pub struct Output {
    pub signature: Signature,
    pub code: ir::Code,
    pub suspension: Chain,
}

/// Types of one definition's parts.
struct Types {
    /// Types of expressions and patterns.
    exprs: Vec<Ty>,
    spans: Vec<Option<Span>>,
    locals: Vec<Ty>,
    returns: Vec<Ty>,
    /// Whether each function may suspend.
    suspensions: Vec<Ty>,
    loops: HashMap<ir::LoopId, Ty>,
    /// What the values of some expressions are converted to.
    targets: HashMap<usize, Ty>,
    /// The types that generic functions are used with, by expression.
    uses: HashMap<usize, Vec<Ty>>,
    /// Whether calls of functions by name may suspend, by expression.
    calls: HashMap<usize, Ty>,
    literals: Vec<(usize, Literal)>,
    /// The type variables in annotations.
    vars: Vec<Ty>,
    /// What a generic function's variables are, once that is known.
    params: Vec<Ty>,
}

/// A requirement that can't be checked until more is known about a type.
#[derive(Clone)]
enum Pending<'a> {
    /// The type is a record with this field, whose type is `result`.
    Field { record: Ty, record_span: Span, name: &'a str, span: Span, result: Ty, is_update: bool },
    /// Numbers may have to be converted.
    Join(convert::Join<'a>),
    /// The case names a pattern uses belong to the type of what is matched.
    Case { value: Ty, pattern: &'a Pattern },
    /// `result` is what `@` finds in the value, an atom unless it is known to be a `Shared`.
    Deref { value: Ty, span: Span, name: &'a str, head: Span, result: Ty },
    /// Values of the type can be compared.
    Compare { ty: Ty, op: Op, name: &'a str, head: Span, span: Span },
    /// `value` is an `Option` or `Result` that `?` can unwrap.
    Try { value: Ty, value_span: Span, ret: Ty, convert: Option<(Ty, Ty)>, head: Span, result: Ty },
}

struct Engine<'a> {
    state: &'a State,
    nodes: Vec<Node>,
    /// What the current unification replaced, to undo it if it fails.
    trail: Vec<(Ty, Node)>,
    diagnostics: Vec<Diagnostic>,
    /// The results of calls that can have any type, since they never return, with the inputs
    /// that have the calls.
    endless: Vec<(usize, Ty)>,
    inputs: &'a [Input],
    types: Vec<Types>,
    pending: Vec<Pending<'a>>,
    /// The definition and the function in it that are being inferred or lowered.
    current: usize,
    function: usize,
    /// Locals of the code being lowered.
    locals: Vec<Type>,
    /// What was written about who owns their values.
    declared: BTreeMap<LocalId, Declared>,
    requests: Vec<Request>,
    bounds: Vec<Bound>,
    /// What needs the calls being inferred to finish without suspending.
    steady: Option<(Span, &'static str)>,
    /// Types that must implement protocols.
    needs: Vec<(Ty, Arc<ProtocolName>, Chain)>,
    /// Whether a missing implementation is reported here. Otherwise that is done once
    /// more is known about implementations.
    is_final: bool,
}

impl Output {
    /// What stands for a function that can't be compiled.
    pub fn broken(signature: Signature) -> Self {
        let code = ir::Code {
            functions: Vec::new(),
            locals: Vec::new(),
            names: Vec::new(),
            declared: BTreeMap::new(),
        };
        Self { signature, code, suspension: Vec::new() }
    }
}

/// Infers a group of definitions that may refer to each other.
pub fn infer(state: &State, inputs: &[Input]) -> Result<Solved, Vec<Diagnostic>> {
    let (mut engine, generics) = solve(state, inputs)?;
    let needs = engine.closed_needs();
    // Mistakes that only show when code is generated must be found without waiting for a
    // use, so try one combination of types.
    for index in 0..inputs.len() {
        let params = engine.types[index].params.clone();
        params.iter().for_each(|var| engine.choose_collection(*var));
        params.iter().for_each(|var| engine.try_type(*var));
    }
    engine.solve_suspension();
    let mut all = Vec::new();
    for (index, generic) in generics.into_iter().enumerate() {
        engine.current = index;
        let requests = engine.requests.len();
        let output = engine.output();
        all.push(match generic {
            Some(generic) => {
                engine.requests.truncate(requests);
                Inferred::Generic(generic, output.suspension)
            }
            None => Inferred::Code(output),
        });
    }
    match engine.diagnostics.is_empty() {
        true => Ok(Solved { all, requests: engine.requests, needs }),
        false => Err(engine.diagnostics),
    }
}

/// Compiles a generic function for some types. Its definitions are inferred again in the
/// same way, so that everything has the type it was generalized from.
pub fn specialize(
    state: &State,
    inputs: &[Input],
    index: usize,
    args: &[Type],
) -> Result<(Output, Vec<Request>), Vec<Diagnostic>> {
    let (mut engine, _) = solve(state, inputs)?;
    let span = inputs[index].body.functions[0].span;
    for (var, arg) in engine.types[index].params.clone().into_iter().zip(args) {
        let arg = engine.fixed(arg, span, format!("this is used as `{arg}`"));
        engine.unify(arg, var, span);
    }
    engine.solve_suspension();
    engine.current = index;
    engine.is_final = true;
    if engine.diagnostics.is_empty() {
        let output = engine.output();
        if engine.diagnostics.is_empty() {
            return Ok((output, engine.requests));
        }
    }
    Err(engine.diagnostics)
}

/// Infers every type, returning the types of those definitions that are generic.
fn solve<'a>(
    state: &'a State,
    inputs: &'a [Input],
) -> Result<(Engine<'a>, Vec<Option<Generic>>), Vec<Diagnostic>> {
    let mut engine = Engine {
        state,
        nodes: Vec::new(),
        trail: Vec::new(),
        diagnostics: Vec::new(),
        endless: Vec::new(),
        inputs,
        types: Vec::new(),
        pending: Vec::new(),
        current: 0,
        function: 0,
        locals: Vec::new(),
        declared: BTreeMap::new(),
        requests: Vec::new(),
        bounds: Vec::new(),
        steady: None,
        needs: Vec::new(),
        is_final: false,
    };
    for input in inputs {
        let vars: Vec<_> = input.body.vars.iter().map(|_| engine.any()).collect();
        let locals = (input.body.locals.iter())
            .map(|local| engine.annotated(&local.annotation, &vars))
            .collect::<Vec<_>>();
        let mut returns: Vec<Ty> = Vec::new();
        for function in &input.body.functions {
            let ret = engine.annotated(&function.ret, &vars);
            returns.push(match function.leaves {
                Some(around) => {
                    let parts = vec![ret, returns[around]];
                    engine.new_type(Shape::Con(Con::Result, parts), None)
                }
                None => ret,
            });
        }
        if let Some((signature, source)) = &input.expected {
            let main = &input.body.functions[0];
            let mut fix = |ty: Ty, expected: &Type, span: Span| {
                let text = format!("{source} has `{expected}` here");
                let expected = engine.applied(expected, &vars, span, &*text);
                let before = engine.diagnostics.len();
                engine.unify(ty, expected, span);
                if let Some(diagnostic) = engine.diagnostics.get_mut(before) {
                    diagnostic.notes.push(text);
                }
            };
            for (param, expected) in main.params.iter().zip(&signature.params) {
                let index = param.0 as usize;
                fix(locals[index], expected, input.body.locals[index].span);
            }
            fix(returns[0], &signature.ret, main.span);
        }
        let suspensions = engine.declared_suspensions(input);
        let exprs = vec![UNKNOWN; input.body.exprs];
        let spans = vec![None; input.body.exprs];
        engine.types.push(Types {
            exprs,
            spans,
            locals,
            returns,
            suspensions,
            loops: HashMap::new(),
            targets: HashMap::new(),
            uses: HashMap::new(),
            calls: HashMap::new(),
            literals: Vec::new(),
            vars,
            params: Vec::new(),
        });
    }
    for (index, input) in inputs.iter().enumerate() {
        engine.current = index;
        for (i, function) in input.body.functions.iter().enumerate() {
            engine.function = i;
            let mut ret = engine.types[index].returns[i];
            if let (Some(_), Shape::Con(_, parts)) = (function.leaves, engine.shape(ret)) {
                ret = parts[0];
            }
            let known = function.ret.is_some() || (i == 0 && input.expected.is_some());
            engine.produce(&function.body, ret, known);
            engine.solve();
        }
    }
    engine.solve();
    let mut generics = Vec::new();
    if engine.diagnostics.is_empty() {
        engine.decide();
        engine.settle();
        engine.solve_suspension();
        engine.check_suspension();
        if engine.diagnostics.is_empty() {
            generics = engine.generalize();
        }
    }
    match engine.diagnostics.is_empty() {
        true => Ok((engine, generics)),
        false => Err(engine.diagnostics),
    }
}

/// Why a definition whose type is fixed from outside can't suspend.
fn never_suspends(input: &Input) -> String {
    let source = input.expected.as_ref().map_or("", |(_, source)| source);
    match input.implementation {
        Some(_) => format!("{source} declares this without `~>`"),
        None => format!("{source} isn't async"),
    }
}

/// The part of an expression that produces its value.
fn result_span(expr: &Expr) -> Span {
    match &expr.kind {
        ExprKind::Let(_, body) | ExprKind::Do(_, body) | ExprKind::Loop(.., body) => {
            result_span(body)
        }
        ExprKind::Steady(body, ..) => result_span(body),
        _ => expr.span,
    }
}

impl<'a> Engine<'a> {
    fn new_type(&mut self, shape: Shape, reason: Option<Reason>) -> Ty {
        self.nodes.push(Node::Root(shape, reason));
        Ty(self.nodes.len() - 1)
    }

    fn any(&mut self) -> Ty {
        self.new_type(Shape::Any, None)
    }

    fn fixed(&mut self, ty: &Type, span: Span, text: impl Into<String>) -> Ty {
        self.applied(ty, &[], span, text)
    }

    /// The same for a type with variables, which `vars` stands for.
    fn applied(&mut self, ty: &Type, vars: &[Ty], span: Span, text: impl Into<String>) -> Ty {
        let shape = match ty {
            Type::Var(index) => return vars[*index as usize],
            Type::Prim(prim) => Shape::Scalar(Mask::of(*prim)),
            Type::Con(con, parts) => {
                // The reason for the whole type explains its parts too.
                let text = text.into();
                let parts = parts.iter().map(|part| self.applied(part, vars, span, &*text));
                let parts = parts.collect();
                return self.new_type(Shape::Con(con.clone(), parts), Some(Reason { span, text }));
            }
        };
        self.new_type(shape, Some(Reason { span, text: text.into() }))
    }

    fn scalar(&mut self, prim: Prim, span: Span, text: impl Into<String>) -> Ty {
        self.fixed(&prim.into(), span, text)
    }

    /// Whether each function may suspend, as far as annotations and exports say.
    fn declared_suspensions(&mut self, input: &Input) -> Vec<Ty> {
        let mut all = Vec::new();
        for (i, function) in input.body.functions.iter().enumerate() {
            all.push(match (&function.ret, &input.expected) {
                (Some(ret), Some((signature, _)))
                    if i == 0
                        && ret.suspends
                        && signature.suspension == Type::suspension(false) =>
                {
                    let message = format!("`{}` can't suspend", function.name);
                    let label = "declared to suspend here";
                    self.diagnostics.push(
                        Diagnostic::at(ret.span, message, label)
                            .label(function.span, never_suspends(input)),
                    );
                    self.unknown_suspension()
                }
                (Some(ret), _) => {
                    let text = match ret.suspends {
                        true => "declared to suspend here".into(),
                        false => format!("declared `{}` here, without `~>`", ret.ty),
                    };
                    self.known_suspension(ret.suspends, ret.span, text)
                }
                (None, Some((signature, _)))
                    if i == 0 && signature.suspension == Type::suspension(false) =>
                {
                    self.known_suspension(false, function.span, never_suspends(input))
                }
                _ => self.unknown_suspension(),
            });
        }
        all
    }

    fn annotated(&mut self, annotation: &Option<Annotation>, vars: &[Ty]) -> Ty {
        match annotation {
            Some(a) => self.applied(&a.ty, vars, a.span, format!("declared `{}` here", a.ty)),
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
            Shape::Any | Shape::Suspension => "a value".into(),
            Shape::Scalar(mask) => mask.to_string(),
            Shape::Con(..) => format!("`{}`", self.show(shape)),
            Shape::Items(kinds, [.., item]) => match &self.show(self.shape(*item))[..] {
                "_" => kinds.to_string(),
                item => format!("{kinds} of `{item}`"),
            },
        }
    }

    /// Writes a type as in source, with `_` or a kind of number for what isn't known.
    fn show(&self, shape: &Shape) -> String {
        match shape {
            Shape::Any | Shape::Suspension | Shape::Items(..) => "_".into(),
            Shape::Scalar(mask) => match (*mask, mask.single()) {
                (_, Some(prim)) => prim.to_string(),
                (Mask::FLOAT, _) => "decimal".into(),
                (Mask::INT | Mask::SIGNED_INT, _) => "integer".into(),
                (mask, _) if mask.is_within(Mask::NUMBER) => "number".into(),
                _ => "_".into(),
            },
            Shape::Con(con, parts) => {
                let shown =
                    con.show(&parts.iter().map(|p| self.show(self.shape(*p))).collect::<Vec<_>>());
                match con {
                    // Its name now means another type.
                    Con::Named(named) if !self.state.is_current(named.id) => format!("old {shown}"),
                    _ => shown,
                }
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
        let (found, found_shape, _) = self.root(found);
        let (expected, expected_shape, _) = self.root(expected);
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
            (Shape::Items(..), _) | (_, Shape::Items(..)) => {
                let (a, b) = (found_shape.clone(), expected_shape.clone());
                if self.contains(&a, expected) || self.contains(&b, found) {
                    return Err(Clash::Infinite);
                }
                let (shape, pairs) = self.merge_items(&a, &b).ok_or(Clash::Different)?;
                parts = Some(pairs.into_iter().unzip());
                shape
            }
            (
                Shape::Suspension,
                other @ (Shape::Suspension | Shape::Con(Con::Suspension(_), _)),
            )
            | (other @ Shape::Con(Con::Suspension(_), _), Shape::Suspension) => other.clone(),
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
        let (_, _, found_reason) = self.root(found);
        let (_, expected_shape, expected_reason) = self.root(expected);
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
        let parts = match shape {
            Shape::Con(_, parts) => &parts[..],
            Shape::Items(_, parts) => parts,
            _ => return false,
        };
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
            Shape::Con(..) | Shape::Items(..) | Shape::Suspension => None,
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
                Some(to) if found.single().is_some() || found == Mask::FLOAT => diagnostic.note(
                    format!("numbers are converted only to types that hold all their values; use `({to} ...)`"),
                ),
                _ => diagnostic,
            };
        }
        self.diagnostics.push(diagnostic);
    }

    fn expr(&mut self, expr: &'a Expr) -> Ty {
        let ty = self.expr_type(expr);
        if let Some(literal) = literal(expr) {
            self.types[self.current].literals.push((expr.id, literal));
        }
        self.types[self.current].exprs[expr.id] = ty;
        self.types[self.current].spans[expr.id] = Some(expr.span);
        ty
    }

    fn call(&mut self, args: &'a [Expr], params: &[Ty]) {
        for (arg, param) in args.iter().zip(params) {
            self.expect(arg, *param);
        }
    }

    /// Infers what a function returns or a name is bound to. It is converted only to a type
    /// that is `declared`, since others may depend on what was visited first.
    fn produce(&mut self, expr: &'a Expr, ty: Ty, declared: bool) {
        if declared {
            return self.expect(expr, ty);
        }
        let found = self.expr(expr);
        self.unify(found, ty, result_span(expr));
    }

    fn expr_type(&mut self, expr: &'a Expr) -> Ty {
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
            ExprKind::String(_) => self.fixed(&Type::string(), expr.span, "this is a string"),
            ExprKind::Local(local) => self.types[current].locals[local.0 as usize],
            ExprKind::LocalFunction(index) => {
                let function = &inputs[current].body.functions[*index];
                let types = &self.types[current];
                let params = function.params.iter().map(|p| types.locals[p.0 as usize]);
                let mut parts: Vec<_> = params.chain([types.returns[*index]]).collect();
                let (target, used) = (Target::Function(current, *index), types.suspensions[*index]);
                parts.push(self.mentioned(target, &function.name, used, expr.span));
                self.new_type(Shape::Con(Con::Fn, parts), None)
            }
            ExprKind::Function(id) => {
                if let Some(index) = inputs.iter().position(|i| i.id == Some(*id)) {
                    let types = &self.types[index];
                    let params = &inputs[index].body.functions[0].params;
                    let params = params.iter().map(|p| types.locals[p.0 as usize]);
                    let mut parts: Vec<_> = params.chain([types.returns[0]]).collect();
                    let (target, used) = (Target::Function(index, 0), types.suspensions[0]);
                    parts.push(self.mentioned(target, &inputs[index].name, used, expr.span));
                    return self.new_type(Shape::Con(Con::Fn, parts), None);
                }
                let def = self.state.def(*id);
                let (vars, text) = match self.state.generic(*id) {
                    Some(generic) => {
                        let vars = self.instantiate_vars(expr, *id, generic);
                        (vars, format!("`{}` is `{}`", def.name, generic.signature))
                    }
                    None => {
                        (Vec::new(), format!("`{}` is `{}`", def.name, self.state.signature(*id)))
                    }
                };
                let signature = self.state.signature(*id);
                let mut parts: Vec<_> = (signature.params.iter().chain([&signature.ret]))
                    .map(|ty| self.applied(ty, &vars, def.span, &*text))
                    .collect();
                let used = self.applied(&signature.suspension, &vars, def.span, &*text);
                parts.push(self.mentioned(Target::Def(*id), &def.name, used, expr.span));
                let reason = Some(Reason { span: def.span, text });
                self.new_type(Shape::Con(Con::Fn, parts), reason)
            }
            ExprKind::Value(id) => {
                if let Some(index) = inputs.iter().position(|i| i.id == Some(*id)) {
                    return self.types[index].returns[0];
                }
                let def = self.state.def(*id);
                let ty = self.state.value_type(*id).clone();
                let text = match def.value_type() {
                    Some(value) if def.is_lazy() => {
                        format!("`{}` is `{value}`, computed when it is first used", def.name)
                    }
                    _ => format!("`{}` is `{ty}`", def.name),
                };
                self.fixed(&ty, def.span, text)
            }
            ExprKind::CallDef(id, args) => {
                if let Some(index) = inputs.iter().position(|i| i.id == Some(*id)) {
                    let types = &self.types[index];
                    let params: Vec<_> = (inputs[index].body.functions[0].params.iter())
                        .map(|p| types.locals[p.0 as usize])
                        .collect();
                    let (ret, used) = (types.returns[0], types.suspensions[0]);
                    let target = Target::Function(index, 0);
                    self.called(target, &inputs[index].name, used, expr.span);
                    self.types[current].calls.insert(expr.id, used);
                    self.call(args, &params);
                    return ret;
                }
                let def = self.state.def(*id);
                let vars = match self.state.generic(*id) {
                    Some(generic) => self.instantiate_vars(expr, *id, generic),
                    None => Vec::new(),
                };
                let signature = self.state.signature(*id);
                let params: Vec<_> = (signature.params.iter().zip(&def.param_spans))
                    .map(|(ty, span)| {
                        let text = format!("`{}` takes `{ty}` here", def.name);
                        self.applied(ty, &vars, *span, text)
                    })
                    .collect();
                // The source only mentions the name of a lazy value.
                let (target, name) = match args.first().map(|arg| &arg.kind) {
                    Some(ExprKind::Field(lazy, ..))
                        if let ExprKind::Value(lazy) = lazy.kind
                            && self.state.def(lazy).is_lazy() =>
                    {
                        (Target::Value, &self.state.def(lazy).name)
                    }
                    _ => (Target::Def(*id), &def.name),
                };
                let text = format!("`{name}` may suspend");
                let used = self.applied(&signature.suspension, &vars, expr.span, text);
                self.called(target, name, used, expr.span);
                self.types[current].calls.insert(expr.id, used);
                self.arguments(args, &signature.params, &vars, &params);
                let ret = &signature.ret;
                let text = format!("`{}` returns `{ret}`", def.name);
                let ty = self.applied(ret, &vars, expr.span, text);
                if let Type::Var(var) = ret
                    && !signature.params.iter().any(|param| param.mentions(*var))
                {
                    self.endless.push((current, ty));
                }
                ty
            }
            ExprKind::CallLocal(index, args) => {
                let function = &inputs[current].body.functions[*index];
                let types = &self.types[current];
                let params: Vec<_> =
                    function.params.iter().map(|p| types.locals[p.0 as usize]).collect();
                let (ret, used) = (types.returns[*index], types.suspensions[*index]);
                let target = Target::Function(current, *index);
                self.called(target, &function.name, used, expr.span);
                self.types[current].calls.insert(expr.id, used);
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
            ExprKind::CallValue(callee, args) => self.call_value(expr.span, callee, args),
            ExprKind::Make(maker, name, args) => {
                let (ty, fields) = self.maker(*maker, args.len(), expr.span);
                let tys = self.explain_fields(&fields, name);
                let Shape::Con(_, vars) = self.shape(ty).clone() else { unreachable!() };
                let declared: Vec<_> = fields.into_iter().map(|field| field.declared).collect();
                self.arguments(args, &declared, &vars, &tys);
                ty
            }
            ExprKind::Array(items) | ExprKind::Vector(items) | ExprKind::Set(items) => {
                let item = self.any();
                self.items(items.iter(), item, "element");
                let con = match &expr.kind {
                    ExprKind::Vector(_) => self.state.core_con("Vec"),
                    ExprKind::Set(_) => self.state.core_con("Set"),
                    _ => Con::Array,
                };
                if let ExprKind::Set(_) = &expr.kind {
                    let (op, name, head) = (Op::Eq, "#{}", expr.span);
                    let span = items.first().map_or(expr.span, result_span);
                    self.require(Pending::Compare { ty: item, op, name, head, span });
                }
                self.new_type(Shape::Con(con, vec![item]), None)
            }
            ExprKind::Map(entries) => {
                let (key, value) = (self.any(), self.any());
                self.items(entries.iter().step_by(2), key, "key");
                let known = self.diagnostics.len();
                self.items(entries.iter().skip(1).step_by(2), value, "value");
                if let Some(diagnostic) = self.diagnostics.get_mut(known) {
                    let note = "all values of a map have one type; \
                                use a record for fields of different types";
                    *diagnostic = diagnostic.clone().note(note);
                }
                let (op, name, head) = (Op::Eq, "{}", expr.span);
                let span = entries.first().map_or(expr.span, result_span);
                self.require(Pending::Compare { ty: key, op, name, head, span });
                self.new_type(Shape::Con(self.state.core_con("Map"), vec![key, value]), None)
            }
            ExprKind::Keyword(_) => {
                let con = self.state.core_con("Keyword");
                self.new_type(Shape::Con(con, Vec::new()), None)
            }
            ExprKind::Field(record, name, span) => {
                let ty = self.expr(record);
                let result = self.any();
                let record_span = result_span(record);
                self.require(Pending::Field {
                    record: ty,
                    record_span,
                    name,
                    span: *span,
                    result,
                    is_update: false,
                });
                result
            }
            ExprKind::Update(record, fields) => {
                let ty = self.expr(record);
                let record_span = result_span(record);
                for (name, span, value) in fields {
                    let result = self.any();
                    let field = Pending::Field {
                        record: ty,
                        record_span,
                        name,
                        span: *span,
                        result,
                        is_update: true,
                    };
                    self.require(field);
                    self.expect(value, result);
                }
                ty
            }
            ExprKind::Match(value, arms) => {
                let ty = self.expr(value);
                let result = self.any();
                for (i, (pattern, body)) in arms.iter().enumerate() {
                    self.pattern(pattern, ty);
                    let body_ty = self.expr(body);
                    if i == 1 {
                        self.explain(result, result_span(&arms[0].1), "this branch is");
                    }
                    self.unify(body_ty, result, result_span(body));
                }
                result
            }
            ExprKind::Try(value, convert, head) => {
                let ty = self.expr(value);
                let convert = convert.as_ref().map(|(local, converted)| {
                    let error = self.types[current].locals[local.0 as usize];
                    (error, self.expr(converted))
                });
                let ret = self.types[current].returns[self.around(self.function)];
                let (result, value_span) = (self.any(), result_span(value));
                self.require(Pending::Try {
                    value: ty,
                    value_span,
                    ret,
                    convert,
                    head: *head,
                    result,
                });
                result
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
                self.explain(then_ty, result_span(then), "this branch is");
                self.unify(other_ty, then_ty, result_span(other));
                then_ty
            }
            ExprKind::Loop(id, _, bindings, body) => {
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
                let expected =
                    self.annotated(&Some(annotation.clone()), &self.types[current].vars.clone());
                self.produce(inner, expected, true);
                expected
            }
            ExprKind::Op(op, name, head, args) => self.op(expr, *op, name, *head, args),
            ExprKind::Left(inner) => {
                let ty = self.expr(inner);
                let (result, ret) = (self.any(), self.types[current].returns[self.function]);
                let expected = self.new_type(Shape::Con(Con::Result, vec![result, ret]), None);
                self.unify(ty, expected, expr.span);
                result
            }
            ExprKind::Replace(held, value) => {
                let state = self.state;
                let text = "this replaces an import";
                let ty = self.fixed(state.value_type(*held), value.span, text);
                self.expect(value, ty);
                ty
            }
            ExprKind::Steady(inner, head, why) => {
                let outer = self.steady.replace((*head, *why));
                let ty = self.expr(inner);
                self.steady = outer;
                ty
            }
            ExprKind::Error => unreachable!("resolution failed"),
        }
    }

    /// The function that `?` returns from in one, which may be the body of a form.
    fn around(&self, mut function: usize) -> usize {
        while let Some(around) = self.inputs[self.current].body.functions[function].leaves {
            function = around;
        }
        function
    }

    fn bindings(&mut self, bindings: &'a [(LocalId, Expr)]) {
        for (local, value) in bindings {
            let ty = self.types[self.current].locals[local.0 as usize];
            let local = &self.inputs[self.current].body.locals[local.0 as usize];
            self.produce(value, ty, local.annotation.is_some());
            // Locals without a name come from the compiler.
            if local.annotation.is_none() && !local.name.is_empty() {
                self.name_literal(value, ty);
            }
        }
    }

    /// Points at `span` as the reason for a type that is known but has none.
    fn explain(&mut self, ty: Ty, span: Span, what: &str) {
        if let (root, shape, None) = self.root(ty)
            && shape.is_decided()
        {
            let text = format!("{what} {}", self.describe(shape));
            self.nodes[root.0] = Node::Root(shape.clone(), Some(Reason { span, text }));
        }
    }

    fn call_value(&mut self, span: Span, callee: &'a Expr, args: &'a [Expr]) -> Ty {
        let ty = self.expr(callee);
        let name = match &callee.kind {
            ExprKind::Local(local) => {
                self.inputs[self.current].body.locals[local.0 as usize].name.clone()
            }
            _ => suspend::THIS.into(),
        };
        match self.shape(ty).clone() {
            Shape::Con(Con::Fn, parts) => {
                let (params, rest) = parts.split_at(parts.len() - 2);
                if params.len() != args.len() {
                    self.diagnostics.push(arity_error(span, &name, params.len(), args.len()));
                }
                self.called(Target::Value, &name, rest[1], span);
                self.call(args, params);
                rest[0]
            }
            Shape::Any => {
                let (ret, suspension) = (self.any(), self.unknown_suspension());
                let mut parts: Vec<_> = args.iter().map(|arg| self.expr(arg)).collect();
                parts.extend([ret, suspension]);
                let text = "it is called here".to_owned();
                let reason = Some(Reason { span: callee.span, text });
                let function = self.new_type(Shape::Con(Con::Fn, parts), reason);
                self.unify(function, ty, callee.span);
                self.called(Target::Value, &name, suspension, span);
                ret
            }
            shape => {
                let found = self.describe(&shape);
                let message = format!("expected a function, found {found}");
                let mut diagnostic = Diagnostic::at(callee.span, message, "this is called");
                if let Some(reason) = self.root(ty).2.clone().filter(|r| r.span != callee.span) {
                    diagnostic = diagnostic.label(reason.span, reason.text);
                }
                self.diagnostics.push(diagnostic);
                for arg in args {
                    self.expr(arg);
                }
                self.any()
            }
        }
    }

    /// The type that a constructor makes, and the types of its fields with where they
    /// were declared.
    fn maker(&mut self, maker: Maker, count: usize, span: Span) -> (Ty, Vec<FieldTy>) {
        let (con, case) = match maker {
            Maker::Case(id, case) => {
                let ty = self.state.type_of_def(id);
                let Type::Con(_, params) = &ty else { unreachable!() };
                let vars: Vec<_> = params.iter().map(|_| self.any()).collect();
                let ty = self.applied(&ty, &vars, span, format!("this is `{ty}`"));
                return (ty, self.case_fields(ty, case));
            }
            Maker::None => (Con::Option, 0),
            Maker::Some => (Con::Option, 1),
            Maker::Ok => (Con::Result, 0),
            Maker::Err => (Con::Result, 1),
            Maker::Tuple => (Con::Tuple, 0),
        };
        let parts = match con {
            Con::Option => 1,
            Con::Result => 2,
            _ => count,
        };
        let parts = (0..parts).map(|_| self.any()).collect();
        let ty = self.new_type(Shape::Con(con, parts), None);
        (ty, self.case_fields(ty, case))
    }

    /// The types of the fields of a case, for a type that is known to have cases.
    fn case_fields(&mut self, ty: Ty, case: usize) -> Vec<FieldTy> {
        let Shape::Con(con, parts) = self.shape(ty).clone() else { unreachable!() };
        let part = |index: usize| FieldTy {
            ty: parts[index],
            declared: Type::Var(index as u32),
            span: None,
        };
        match (con, case) {
            (Con::Named(named), _) => {
                let fields = match &self.state.type_def(named.id).kind {
                    TypeKind::Record(fields) => fields,
                    TypeKind::Variant(cases) => &cases[case].fields,
                };
                let field = |Field { ty: declared, span, .. }: &Field| {
                    let ty = self.applied(declared, &parts, *span, format!("this is `{declared}`"));
                    FieldTy { ty, declared: declared.clone(), span: Some(*span) }
                };
                fields.iter().map(field).collect()
            }
            (Con::Option, 0) => Vec::new(),
            (Con::Result, case) => vec![part(case)],
            (_, _) => (0..parts.len()).map(part).collect(),
        }
    }

    /// Makes messages about a constructor's fields name the constructor.
    fn explain_fields(&mut self, fields: &[FieldTy], name: &str) -> Vec<Ty> {
        for field in fields {
            if let Some(span) = field.span
                && !matches!(field.declared, Type::Var(_))
            {
                let (root, shape, _) = self.root(field.ty);
                let text = format!("`{name}` takes {} here", self.describe(shape));
                let reason = Some(Reason { span, text });
                self.nodes[root.0] = Node::Root(shape.clone(), reason);
            }
        }
        fields.iter().map(|field| field.ty).collect()
    }

    fn pattern(&mut self, pattern: &'a Pattern, ty: Ty) {
        self.types[self.current].exprs[pattern.id] = ty;
        self.types[self.current].spans[pattern.id] = Some(pattern.span);
        let span = pattern.span;
        let literal = match &pattern.kind {
            PatternKind::Any => return,
            PatternKind::Bind(local) => {
                let local = self.types[self.current].locals[local.0 as usize];
                return self.unify(ty, local, span);
            }
            PatternKind::Bool(_) => self.scalar(Prim::Bool, span, "this is a boolean"),
            PatternKind::Char(_) => self.scalar(Prim::Char, span, "this is a character"),
            PatternKind::Int(value) => {
                let literal = (pattern.id, Literal::Int(*value));
                self.types[self.current].literals.push(literal);
                self.new_type(Shape::Scalar(Mask::INT), None)
            }
            PatternKind::String(_) => self.fixed(&Type::string(), span, "this is a string"),
            PatternKind::Keyword(_) => {
                let keyword = Type::new(self.state.core_con("Keyword"), []);
                self.fixed(&keyword, span, "this is a keyword")
            }
            PatternKind::Case(..) => {
                return self.require(Pending::Case { value: ty, pattern });
            }
            PatternKind::Fields(fields) => {
                for (name, span, inner) in fields {
                    let result = self.any();
                    self.require(Pending::Field {
                        record: ty,
                        record_span: pattern.span,
                        name,
                        span: *span,
                        result,
                        is_update: false,
                    });
                    self.pattern(inner, result);
                }
                return;
            }
        };
        self.unify(literal, ty, span);
    }

    /// Requires that all parts of a literal have one type.
    fn items(&mut self, items: impl Iterator<Item = &'a Expr>, ty: Ty, what: &str) {
        let mut first = None;
        for (i, expr) in items.enumerate() {
            let found = self.expr(expr);
            let first = *first.get_or_insert(result_span(expr));
            if i == 1 {
                self.explain(ty, first, &format!("the first {what} is"));
            }
            self.unify(found, ty, result_span(expr));
        }
    }

    /// Checks a requirement now if possible, and otherwise later.
    fn require(&mut self, pending: Pending<'a>) {
        if !self.try_solve(&pending) {
            self.pending.push(pending);
        }
    }

    /// Checks what it can of the requirements that are still open.
    fn solve(&mut self) {
        loop {
            let pending = std::mem::take(&mut self.pending);
            let before = pending.len();
            for item in pending {
                self.require(item);
            }
            if self.pending.len() == before || self.pending.is_empty() {
                return;
            }
        }
    }

    /// Checks a requirement, returning whether enough was known to do so.
    fn try_solve(&mut self, pending: &Pending<'a>) -> bool {
        match *pending {
            Pending::Join(ref join) => self.try_join(join),
            Pending::Field { record, record_span, name, span, result, is_update } => {
                let shape = self.shape(record).clone();
                if shape == Shape::Any {
                    return false;
                }
                if let (true, Shape::Items(kinds, _)) = (is_update, &shape)
                    && kinds.contains(Collection::Map)
                {
                    // Of the collections, only a map has keywords as keys.
                    let parts = vec![self.any(), self.any()];
                    let map = Shape::Con(self.state.collection_con(Collection::Map), parts);
                    let map = self.new_type(map, None);
                    self.unify(record, map, record_span);
                    return self.try_solve(pending);
                }
                if let (true, Shape::Con(con, parts)) = (is_update, &shape)
                    && self.state.collection(con) == Some(Collection::Map)
                {
                    let keyword = Shape::Con(self.state.core_con("Keyword"), Vec::new());
                    let keyword = self.new_type(keyword, None);
                    let (key, value) = (parts[0], parts[1]);
                    self.unify(keyword, key, span);
                    self.unify(value, result, span);
                    return true;
                }
                let found = match &shape {
                    // Only code that the compiler wrote has names of such fields.
                    Shape::Con(Con::Named(named), args)
                        if name.starts_with('(') || !self.is_hidden(named) =>
                    {
                        let def = self.state.type_def(named.id);
                        match &def.kind {
                            TypeKind::Record(fields) => Some((named.clone(), fields, args.clone())),
                            TypeKind::Variant(_) => None,
                        }
                    }
                    _ => None,
                };
                let Some((named, fields, args)) = found else {
                    let found = self.describe(&shape);
                    let message = format!("expected a record, found {found}");
                    let mut diagnostic =
                        Diagnostic::at(record_span, message, format!("this is {found}"));
                    if let Shape::Con(con, _) = &shape
                        && self.state.collection(con) == Some(Collection::Map)
                    {
                        let note = format!("find the value of a key with `(get map :{name})`");
                        diagnostic = diagnostic.note(note);
                    }
                    if span != record_span {
                        diagnostic = diagnostic.label(span, "this names a field of a record");
                    }
                    self.diagnostics.push(diagnostic);
                    return true;
                };
                match fields.iter().find(|f| f.name == name) {
                    Some(field) => {
                        let text = format!("`:{name}` is `{}`", field.ty);
                        let field = self.applied(&field.ty, &args, field.span, text);
                        self.unify(field, result, span);
                    }
                    None => self.diagnostics.push(unknown_field(&named.name, fields, name, span)),
                }
                true
            }
            Pending::Case { value, pattern } => self.case_pattern(value, pattern),
            Pending::Deref { value, .. } => {
                let is_known = *self.shape(value) != Shape::Any;
                if is_known {
                    self.deref(pending);
                }
                is_known
            }
            Pending::Compare { ty, op, name, head, span } => match self.comparable(ty, op) {
                Some(true) => true,
                None => false,
                Some(false) => {
                    let found = self.describe(self.shape(ty));
                    let message = match op {
                        Op::Readable => format!(
                            "{found} can't be made from text, because it contains a function, an \
                             atom or a task"
                        ),
                        _ if op.is_equality() => {
                            let is_dynamic = matches!(self.shape(ty), Shape::Con(Con::Named(n), _)
                                if self.state.is_dynamic(n.id));
                            let why = match is_dynamic {
                                true => "it can have a value of any type",
                                false => "it contains a function",
                            };
                            format!("{found} can't be compared, because {why}")
                        }
                        _ => format!("expected a number, character or string, found {found}"),
                    };
                    let mut diagnostic = Diagnostic::at(span, message, "");
                    if op != Op::Readable {
                        diagnostic =
                            Diagnostic::at(span, diagnostic.message, format!("this is {found}"))
                                .label(head, format!("`{name}` compares its arguments"));
                    }
                    self.diagnostics.push(diagnostic);
                    true
                }
            },
            Pending::Try { value, value_span, ret, convert, head, result } => {
                let (failure, error, reported) = match self.shape(value).clone() {
                    Shape::Any => return false,
                    Shape::Con(Con::Option, parts) => {
                        self.unify(parts[0], result, value_span);
                        if convert.is_some() {
                            let message = "`none` has no error to convert";
                            let diagnostic = Diagnostic::at(head, message, "")
                                .label(value_span, "this is an `Option`");
                            self.diagnostics.push(diagnostic);
                        }
                        (Con::Option, None, None)
                    }
                    Shape::Con(Con::Result, parts) => {
                        self.unify(parts[0], result, value_span);
                        let error = match convert {
                            Some((from, to)) => {
                                self.unify(parts[1], from, value_span);
                                to
                            }
                            None => parts[1],
                        };
                        (Con::Result, Some(error), Some(parts[1]))
                    }
                    shape => {
                        let found = self.describe(&shape);
                        let message = format!("expected an `Option` or `Result`, found {found}");
                        let label = format!("this is {found}");
                        let diagnostic = Diagnostic::at(value_span, message, label)
                            .label(head, "`?` unwraps it");
                        self.diagnostics.push(diagnostic);
                        return true;
                    }
                };
                let success = self.any();
                let expected = self.new_type(
                    Shape::Con(failure, [success].into_iter().chain(error).collect()),
                    Some(Reason { span: head, text: "`?` returns the failure from here".into() }),
                );
                let before = self.diagnostics.len();
                // If only the errors differ, say so about them.
                if let (Some(error), Shape::Con(Con::Result, parts)) =
                    (error, self.shape(ret).clone())
                {
                    self.unify(error, parts[1], value_span);
                    if self.diagnostics.len() > before {
                        let from = self.describe(self.shape(reported.unwrap()));
                        let to = self.describe(self.shape(parts[1]));
                        let last = self.diagnostics.last_mut().unwrap();
                        last.message =
                            format!("this error is {from}, but the function returns {to}");
                        last.notes = match convert {
                            Some(_) => Vec::new(),
                            None => vec!["convert it with a function, as in `(? expr f)`".into()],
                        };
                        return true;
                    }
                }
                self.unify(expected, ret, head);
                true
            }
        }
    }

    /// Whether values of a type can be compared, or `None` if that isn't known yet.
    fn comparable(&self, ty: Ty, op: Op) -> Option<bool> {
        let is_any = op.is_equality() || op == Op::Readable;
        match self.shape(ty) {
            Shape::Any | Shape::Suspension => None,
            Shape::Scalar(mask) => Some(is_any || mask.meet(Mask::ORDERED).is_some()),
            Shape::Con(Con::String, _) => Some(true),
            Shape::Con(con, parts) if is_any => match con {
                Con::Fn => Some(false),
                Con::Atom => Some(op != Op::Readable),
                Con::Named(named) if self.lacks(named, op) => Some(false),
                Con::Named(_)
                | Con::Option
                | Con::Result
                | Con::Tuple
                | Con::Array
                | Con::String
                | Con::Suspension(_) => {
                    let parts: Vec<_> = parts.iter().map(|p| self.comparable(*p, op)).collect();
                    match parts.contains(&Some(false)) {
                        true => Some(false),
                        false => (!parts.contains(&None)).then_some(true),
                    }
                }
            },
            Shape::Items(_, parts) if is_any => {
                let parts = parts.map(|part| self.comparable(part, op));
                match parts.contains(&Some(false)) {
                    true => Some(false),
                    false => (!parts.contains(&None)).then_some(true),
                }
            }
            Shape::Con(..) | Shape::Items(..) => Some(false),
        }
    }

    /// Whether a type can never do what an operation needs, whatever its arguments are.
    fn lacks(&self, named: &Arc<Named>, op: Op) -> bool {
        let params = (0..self.state.type_def(named.id).params as u32).map(Type::Var);
        let ty = Type::new(Con::Named(named.clone()), params);
        match op {
            Op::Readable => Layouts::new(self.state).is_unreadable(&ty),
            _ => Layouts::new(self.state).has_function(&ty),
        }
    }

    fn case_pattern(&mut self, value: Ty, pattern: &'a Pattern) -> bool {
        let PatternKind::Case(name, name_span, maker, args) = &pattern.kind else { unreachable!() };
        if *self.shape(value) == Shape::Any {
            let Some(maker) = maker else { return false };
            let (ty, _) = self.maker(*maker, args.len(), pattern.span);
            self.unify(ty, value, pattern.span);
        }
        let shape = self.shape(value).clone();
        let case = match &shape {
            Shape::Con(con, _) => self.state.case_index(con, name).map(|case| (con.clone(), case)),
            _ => None,
        };
        let Some((con, case)) = case else {
            let found = self.describe(&shape);
            let mut diagnostic =
                Diagnostic::at(*name_span, format!("{found} has no case `{name}`"), "");
            if let Shape::Con(con, _) = &shape
                && self.state.case_count(con) > 0
            {
                let names: Vec<_> = (0..self.state.case_count(con))
                    .map(|case| format!("`{}`", self.state.case_name(con, case)))
                    .collect();
                diagnostic = diagnostic.note(format!("its cases are {}", names.join(", ")));
            }
            self.diagnostics.push(diagnostic);
            // The names it binds would only cause more errors.
            for arg in args {
                let any = self.scalar(Prim::Unit, arg.span, "");
                self.types[self.current].exprs[arg.id] = any;
            }
            return true;
        };
        let fields = self.case_fields(value, case);
        if fields.len() != args.len() {
            let what = if con == Con::Tuple { "value" } else { "field" };
            let message =
                format!("`{name}` has {}, found {}", count(fields.len(), what), args.len());
            let mut diagnostic = Diagnostic::at(pattern.span, message, "");
            if let Con::Named(named) = &con {
                diagnostic = diagnostic.note(self.state.case_example(named.id, case, name));
            }
            self.diagnostics.push(diagnostic);
        }
        for (arg, field) in args.iter().zip(fields) {
            self.pattern(arg, field.ty);
        }
        true
    }

    /// Decides what the value is that `@` is applied to.
    fn deref(&mut self, pending: &Pending<'a>) {
        let Pending::Deref { value, span, name, head, result } = *pending else { unreachable!() };
        let shared = self.state.core_con("Shared");
        let expected = match self.shape(value) {
            Shape::Con(con, _) if *con == shared => {
                self.new_type(Shape::Con(shared, vec![result]), None)
            }
            _ => {
                let mut vars = Vars { any: Some(result), ..Vars::default() };
                self.instantiate(&Scheme::Atom(&Scheme::Any), &mut vars, name, head)
            }
        };
        self.unify(value, expected, span);
    }

    /// An operation whose operands or result have parts.
    fn heap_op(&mut self, op: Op, name: &'a str, head: Span, args: &'a [Expr]) -> Ty {
        let (params, result) = op.scheme().unwrap();
        let mut var = Vars::default();
        if op == Op::Str {
            for arg in args {
                let any = self.any();
                self.expect(arg, any);
            }
        } else if let Some(Scheme::Integer) = params.first() {
            var.any = Some(self.operands(args, Mask::INT, name, head));
        } else {
            for (i, arg) in args.iter().enumerate() {
                let param = &params[i.min(params.len() - 1)];
                let param = self.instantiate(param, &mut var, name, head);
                self.expect(arg, param);
            }
        }
        let compared = match op {
            Op::Hash | Op::SameKey => var.any,
            _ if op.finds() => var.parts.map(|[key, ..]| key),
            _ => None,
        };
        if let Some(ty) = compared {
            let span = result_span(args.get(1).unwrap_or(&args[0]));
            self.require(Pending::Compare { ty, op: Op::Eq, name, head, span });
        }
        if op.waits() {
            let known = |this: &mut Self| this.known_suspension(true, head, "this waits".into());
            let used = var.suspension.unwrap_or_else(|| known(self));
            self.called(suspend::Target::Value, name, used, head);
        }
        self.instantiate(&result, &mut var, name, head)
    }

    /// The text that `str` uses for a value.
    fn text_of(&mut self, value: ir::Expr) -> ir::Expr {
        let name = match &value.ty {
            Type::Con(Con::String, _) => return value,
            Type::Prim(Prim::Char) => "char-text",
            _ => "pr-str",
        };
        let span = value.span;
        self.library_call(name, vec![value], Type::string(), span)
    }

    fn instantiate(&mut self, scheme: &Scheme, var: &mut Vars, name: &str, head: Span) -> Ty {
        let (con, inner) = match scheme {
            Scheme::Any => return *var.any.get_or_insert_with(|| self.any()),
            Scheme::Collection(kinds) => {
                let parts = *var.parts.get_or_insert_with(|| [(); 3].map(|()| self.any()));
                return *var.collection.get_or_insert_with(|| {
                    let reason = Reason { span: head, text: format!("`{name}` needs {kinds}") };
                    let shape = self.any_collection(*kinds, parts, reason.clone());
                    self.new_type(shape, Some(reason))
                });
            }
            Scheme::Key | Scheme::Value | Scheme::Item => {
                let index = match scheme {
                    Scheme::Key => 0,
                    Scheme::Value => 1,
                    _ => 2,
                };
                return var.parts.expect("the collection comes first")[index];
            }
            Scheme::Library(con, inner) => (self.state.core_con(con), inner),
            Scheme::Pair(first, second) => {
                let parts = [first, second].map(|part| self.instantiate(part, var, name, head));
                return self.new_type(Shape::Con(Con::Tuple, parts.into()), None);
            }
            Scheme::Thunk(ret, suspends) => {
                let ret = self.instantiate(ret, var, name, head);
                let suspension = match suspends {
                    Some(suspends) => {
                        let text = format!("`{name}` needs a function that can't suspend");
                        self.known_suspension(*suspends, head, text)
                    }
                    None => {
                        let new = self.unknown_suspension();
                        *var.suspension.get_or_insert(new)
                    }
                };
                return self.new_type(Shape::Con(Con::Fn, vec![ret, suspension]), None);
            }
            Scheme::Integer => {
                return *var.any.get_or_insert_with(|| {
                    let text = format!("`{name}` needs an integer");
                    let reason = Some(Reason { span: head, text });
                    self.new_type(Shape::Scalar(Mask::INT), reason)
                });
            }
            Scheme::Prim(prim) => {
                return self.scalar(*prim, head, format!("`{name}` uses `{prim}` here"));
            }
            Scheme::String => {
                return self.fixed(&Type::string(), head, format!("`{name}` needs a string"));
            }
            Scheme::Array(inner) => (Con::Array, inner),
            Scheme::Option(inner) => (Con::Option, inner),
            Scheme::Atom(inner) => (Con::Atom, inner),
        };
        let inner = self.instantiate(inner, var, name, head);
        let text = match con {
            Con::Array => format!("`{name}` needs an array"),
            Con::Atom => format!("`{name}` needs an atom"),
            _ => format!("`{name}` returns an `Option`"),
        };
        self.new_type(Shape::Con(con, vec![inner]), Some(Reason { span: head, text }))
    }

    fn op(&mut self, expr: &'a Expr, op: Op, name: &'a str, head: Span, args: &'a [Expr]) -> Ty {
        if op == Op::AtomGet {
            let (value, result) = (self.expr(&args[0]), self.any());
            let span = result_span(&args[0]);
            self.require(Pending::Deref { value, span, name, head, result });
            return result;
        }
        if op.scheme().is_some() {
            return self.heap_op(op, name, head, args);
        }
        if op.is_comparison() {
            self.compared(args, op, name, head);
            return self.scalar(Prim::Bool, expr.span, "this is `bool`");
        }
        let accepts = op.accepts();
        let needs =
            |accepts: Mask| Reason { span: head, text: format!("`{name}` needs {accepts}") };
        let operand = match op {
            Op::Convert(to) => {
                let ty = self.expr(&args[0]);
                let span = result_span(&args[0]);
                // A literal takes the type it is converted to, if it can.
                if let ExprKind::Int(_) | ExprKind::Float(_) = args[0].kind
                    && self.shape(ty).mask().is_some_and(|m| m.contains(to))
                {
                    self.narrow(ty, Mask::of(to), needs(Mask::of(to)), span);
                }
                self.narrow(ty, accepts, needs(accepts), span);
                ty
            }
            Op::Shl | Op::Shr => {
                // The amount can have any type.
                let amount = self.expr(&args[1]);
                self.narrow(amount, accepts, needs(accepts), result_span(&args[1]));
                self.operands(&args[..1], accepts, name, head)
            }
            _ => self.operands(args, accepts, name, head),
        };
        match op.result() {
            Some(prim) => self.scalar(prim, expr.span, format!("this is `{prim}`")),
            None => operand,
        }
    }

    /// Chooses types for numbers that nothing decided, and reports what is still
    /// unknown.
    fn settle(&mut self) {
        let inputs = self.inputs;
        // These say more about an unknown type than that it is unknown.
        for pending in self.pending.clone() {
            self.unsolved(pending);
        }
        if !self.diagnostics.is_empty() {
            return;
        }
        for (index, input) in inputs.iter().enumerate() {
            let body = &input.body;
            if let Some((_, span)) = body.vars.first().filter(|_| input.concrete) {
                let what = match input.id {
                    _ if input.implementation.is_some() => "this implementation",
                    Some(id) if self.state.is_function(id) => "an exported function",
                    _ => "a value",
                };
                let message = format!("{what} can't have type variables");
                self.diagnostics.push(Diagnostic::at(*span, message, ""));
                return;
            }
            let kept = &self.free(index)[..];
            for (_, ty) in self.endless.clone().into_iter().filter(|(user, _)| *user == index) {
                let (root, shape, _) = self.root(ty);
                if *shape == Shape::Any && !kept.contains(&root) {
                    self.nodes[root.0] = Node::Root(Shape::Scalar(Mask::of(Prim::Unit)), None);
                }
            }
            for i in 0..body.locals.len() {
                let local = &body.locals[i];
                let what = format!("the type of `{}`", local.name);
                self.default(self.types[index].locals[i], kept, local.span, &what);
            }
            for (i, function) in body.functions.iter().enumerate() {
                let what = match input.id {
                    None if i == 0 => "this type".to_owned(),
                    _ => format!("the result type of `{}`", function.name),
                };
                self.default(self.types[index].returns[i], kept, function.span, &what);
            }
        }
        self.solve();
        if !self.diagnostics.is_empty() {
            return;
        }
        for (index, input) in inputs.iter().enumerate() {
            // Expressions that resolution folded into others have no type.
            let kept = &self.free(index)[..];
            let types = &self.types[index];
            let all: Vec<_> = types.exprs.iter().copied().zip(types.spans.clone()).collect();
            for (ty, span) in all {
                if let Some(span) = span.filter(|_| ty != UNKNOWN) {
                    self.default(ty, kept, span, "the type of this");
                }
            }
            for uses in self.types[index].uses.clone().into_values() {
                for ty in uses {
                    // What is left is part of nothing, such as the error of a function
                    // that never fails.
                    let span = input.body.functions[0].span;
                    self.default(ty, kept, span, "a type that this uses");
                }
            }
        }
    }

    /// The undecided types in a definition's signature, if it can be generic.
    fn free(&self, index: usize) -> Vec<Ty> {
        let (input, types) = (&self.inputs[index], &self.types[index]);
        let mut all = Vec::new();
        if !input.concrete {
            let params = input.body.functions[0].params.iter();
            params.for_each(|p| self.collect(types.locals[p.0 as usize], &mut all));
            self.collect(types.returns[0], &mut all);
            self.collect(types.suspensions[0], &mut all);
        }
        // Those of functions come last, so that the names of the others are in order.
        all.sort_by_key(|ty| *self.shape(*ty) == Shape::Suspension);
        if input.implementation.is_some() {
            // Those of the implementing type come first, so that calls know which they are.
            let is = |ty: &Ty, var: &Ty| self.root(*var).0 == *ty;
            all.sort_by_key(|ty| types.vars.iter().position(|var| is(ty, var)));
        }
        all
    }

    fn collect(&self, ty: Ty, all: &mut Vec<Ty>) {
        match self.root(ty) {
            (root, Shape::Items(_, parts), _) => {
                if !all.contains(&root) {
                    all.push(root);
                    parts.iter().for_each(|part| self.collect(*part, all));
                }
            }
            (_, Shape::Con(_, parts), _) => {
                parts.iter().for_each(|part| self.collect(*part, all));
            }
            (root, shape, _) if !shape.is_decided() && !all.contains(&root) => all.push(root),
            _ => {}
        }
    }

    /// Finds out which definitions are generic, and what limits their types.
    fn generalize(&mut self) -> Vec<Option<Generic>> {
        self.simplify_suspension();
        // Every literal must fit in each type that it can get.
        for index in 0..self.inputs.len() {
            let free = self.free(index);
            for (expr, literal) in self.types[index].literals.clone() {
                let (root, shape, reason) = self.root(self.types[index].exprs[expr]);
                let Some(mask) = shape.mask().filter(|_| free.contains(&root)) else { continue };
                if let Some(mask) = mask.filter(|prim| literal.fits(prim)) {
                    self.nodes[root.0] = Node::Root(Shape::Scalar(mask), reason.clone());
                }
            }
        }
        let mut limits: HashMap<usize, Limits> = HashMap::new();
        for pending in std::mem::take(&mut self.pending) {
            let Pending::Compare { ty, op, .. } = pending else {
                unreachable!("`settle` reports others")
            };
            let mut free = Vec::new();
            self.collect(ty, &mut free);
            for ty in free {
                for (needed, other) in limits.entry(ty.0).or_default().abilities() {
                    let is_same = match op {
                        Op::Readable => other == op,
                        _ => other == if op.is_equality() { Op::Eq } else { Op::Lt },
                    };
                    *needed |= is_same;
                }
            }
        }
        let mut all = Vec::new();
        for (index, input) in self.inputs.iter().enumerate() {
            let free = self.free(index);
            self.check_vars(index);
            let vars = (free.iter())
                .map(|ty| {
                    let position = |ty| free.iter().position(|other| *other == ty).unwrap() as u32;
                    let is_suspension = *self.shape(*ty) == Shape::Suspension;
                    Limits {
                        mask: self.shape(*ty).mask(),
                        suspension: is_suspension.then(|| {
                            self.lower_bounds(*ty, &free).into_iter().map(position).collect()
                        }),
                        items: self.general_items(*ty, &free),
                        ..limits.get(&ty.0).cloned().unwrap_or_default()
                    }
                })
                .collect();
            let types = &self.types[index];
            let params = input.body.functions[0].params.iter();
            let signature = Signature {
                params: params.map(|p| self.general(types.locals[p.0 as usize], &free)).collect(),
                ret: self.general(types.returns[0], &free),
                suspension: self.general(types.suspensions[0], &free),
            };
            let needs = self.needs_of(&free);
            all.push((!free.is_empty()).then_some(Generic { vars, signature, needs }));
            self.types[index].params = free;
        }
        all
    }

    /// The undecided types in a type that make a difference to protocols. Whether a
    /// function may suspend makes none.
    fn undecided(&self, ty: Ty) -> Vec<Ty> {
        let mut all = Vec::new();
        self.collect(ty, &mut all);
        all.retain(|ty| *self.shape(*ty) != Shape::Suspension);
        all
    }

    /// The requirements on types that some variables are part of.
    fn needs_of(&self, vars: &[Ty]) -> Vec<Need> {
        let mut all: Vec<Need> = Vec::new();
        for (ty, protocol, why) in &self.needs {
            let free = self.undecided(*ty);
            if free.is_empty() || !free.iter().all(|ty| vars.contains(ty)) {
                continue;
            }
            let (protocol, ty) = (protocol.clone(), self.general(*ty, vars));
            let need = Need { protocol, ty, why: why.clone() };
            if !all.contains(&need) {
                all.push(need);
            }
        }
        all
    }

    /// The requirements on types without variables.
    fn closed_needs(&self) -> Vec<Need> {
        let closed = self.needs.iter().filter(|(ty, ..)| self.undecided(*ty).is_empty());
        let need = |(ty, protocol, why): &(Ty, Arc<ProtocolName>, Chain)| Need {
            protocol: protocol.clone(),
            ty: self.complete(*ty),
            why: why.clone(),
        };
        closed.map(need).collect()
    }

    /// Checks that the variables in annotations stand for any type, as they say.
    fn check_vars(&mut self, index: usize) {
        let vars = &self.inputs[index].body.vars;
        for (i, (name, span)) in vars.iter().enumerate() {
            let (root, shape, reason) = self.root(self.types[index].vars[i]);
            let same = (0..i).find(|j| self.root(self.types[index].vars[*j]).0 == root);
            let message = match same {
                _ if shape.is_decided() => {
                    format!("`{name}` can't be any type, because it is {}", self.describe(shape))
                }
                // Whether a type implements a protocol can't depend on it being a number.
                None if self.inputs[index].implementation.is_some() && shape.mask().is_some() => {
                    format!("`{name}` can't be any type, because it is {}", self.describe(shape))
                }
                Some(other) => format!("`{name}` is always the same type as `{}`", vars[other].0),
                None => continue,
            };
            let mut diagnostic = Diagnostic::at(*span, message, "");
            if let Some(reason) = reason.clone().filter(|reason| reason.span != *span) {
                diagnostic = diagnostic.label(reason.span, reason.text);
            }
            self.diagnostics.push(diagnostic);
        }
    }

    /// A type in which variables stand for some undecided types.
    fn general(&self, ty: Ty, vars: &[Ty]) -> Type {
        match self.root(ty) {
            (_, Shape::Con(con, parts), _) => {
                Type::new(con.clone(), parts.iter().map(|part| self.general(*part, vars)))
            }
            (root, shape, _) => match vars.iter().position(|var| *var == root) {
                Some(index) => Type::Var(index as u32),
                None if *shape == Shape::Suspension => Type::suspension(false),
                None => shape.mask().and_then(Mask::single).unwrap().into(),
            },
        }
    }

    /// Decides an undecided type in one of the ways that its limits allow.
    fn try_type(&mut self, ty: Ty) {
        if let (root, shape, _) = self.root(ty)
            && !shape.is_decided()
            && *shape != Shape::Suspension
        {
            let mask = shape.mask().unwrap_or(Mask::NUMBER);
            let all = [Prim::S64, Prim::F64].into_iter().chain(Prim::ALL);
            let prim = all.into_iter().find(|prim| mask.contains(*prim)).unwrap();
            self.nodes[root.0] = Node::Root(Shape::Scalar(Mask::of(prim)), None);
        }
    }

    /// Starts a use of a generic function, returning new types for its variables.
    fn instantiate_vars(&mut self, expr: &'a Expr, id: DefId, generic: &Generic) -> Vec<Ty> {
        let name = &self.state.def(id).name[..];
        let span = expr.span;
        let vars: Vec<_> = (generic.vars.iter())
            .map(|limits| {
                if limits.suspension.is_some() {
                    return self.unknown_suspension();
                }
                let Some(mask) = limits.mask else { return self.any() };
                let reason = Some(Reason { span, text: format!("`{name}` needs {mask}") });
                self.new_type(Shape::Scalar(mask), reason)
            })
            .collect();
        self.instantiate_items(generic, &vars, span, name);
        for (ty, limits) in vars.iter().zip(&generic.vars) {
            for (needed, op) in limits.clone().abilities() {
                if *needed {
                    self.require(Pending::Compare { ty: *ty, op, name, head: span, span });
                }
            }
        }
        for need in &generic.needs {
            let protocol = &need.protocol.name;
            let text = match &self.state.def(id).kind {
                Some(DefKind::Method { .. }) => format!("`{name}` is a method of `{protocol}`"),
                _ => format!("`{name}` needs `{protocol}`"),
            };
            let ty = self.applied(&need.ty, &vars, span, &*text);
            let mut why = vec![(span, text)];
            why.extend(need.why.iter().take(suspend::MAX_STEPS).cloned());
            self.needs.push((ty, need.protocol.clone(), why));
        }
        self.bound_vars(id, generic, &vars, span);
        self.types[self.current].uses.insert(expr.id, vars.clone());
        vars
    }

    /// The function that a use of a definition calls: itself, or a specialized version.
    fn callee(&mut self, expr: &Expr, id: DefId) -> ir::Callee {
        let types = &self.types[self.current];
        let vars = match self.inputs.iter().position(|input| input.id == Some(id)) {
            Some(index) => &self.types[index].params,
            None => match types.uses.get(&expr.id) {
                Some(vars) => vars,
                None => return ir::Callee::Def(id),
            },
        };
        if vars.is_empty() {
            return ir::Callee::Def(id);
        }
        let mut args: Vec<Type> = vars.iter().map(|ty| self.complete(*ty)).collect();
        let (mut id, method) = (id, self.state.def(id));
        if let Some(DefKind::Method { generic, protocol, .. }) = &method.kind {
            let own = args.remove(0);
            let Some(found) = self.state.implementation(*protocol, &own) else {
                if self.is_final {
                    let text = format!("`{}` is called here", method.name);
                    let (protocol, why) =
                        (generic.needs[0].protocol.clone(), vec![(expr.span, text)]);
                    let need = Need { protocol, ty: own, why };
                    self.diagnostics.push(self.state.missing(&need, &[]));
                }
                return ir::Callee::Def(id);
            };
            id = found.methods[&method.name];
            if let Type::Con(_, parts) = own
                && found.exact.is_none()
            {
                args.splice(0..0, parts.iter().cloned());
            }
            if args.is_empty() {
                return ir::Callee::Def(id);
            }
        }
        self.instance(id, args)
    }

    /// A version of a generic function.
    fn instance(&mut self, id: DefId, args: Vec<Type>) -> ir::Callee {
        let args: Arc<[Type]> = args.into();
        if let Some(id) = self.state.instances.get(&(id, args.clone())) {
            return ir::Callee::Def(*id);
        }
        let same = |request: &Request| request.generic == id && request.args == args;
        let index = self.requests.iter().position(same).unwrap_or_else(|| {
            self.requests.push(Request { generic: id, args });
            self.requests.len() - 1
        });
        ir::Callee::Def(DefId((self.state.defs.len() + index) as u32))
    }

    /// Reports a requirement on a type that nothing decided.
    fn unsolved(&mut self, pending: Pending) {
        let diagnostic = match pending {
            Pending::Field { record_span, name, .. } => {
                let has_field = |kind: &TypeKind| match kind {
                    TypeKind::Record(fields) => fields.iter().any(|f| f.name == name),
                    TypeKind::Variant(_) => false,
                };
                let mut ids = (0..self.state.types.len() as u32).map(crate::TypeId);
                let example = ids.find(|id| {
                    let ty = self.state.type_def(*id);
                    let is_private = self.state.def(ty.def).is_private;
                    self.state.is_current(*id) && !is_private && has_field(&ty.kind)
                });
                let diagnostic =
                    Diagnostic::at(record_span, "can't infer which record this is", "");
                match example {
                    Some(id) => {
                        let name = &self.state.type_def(id).name;
                        diagnostic.note(format!("add an annotation, such as `^{name}`"))
                    }
                    None => diagnostic.note(format!("no record has a field `:{name}`")),
                }
            }
            Pending::Case { pattern, .. } => {
                let PatternKind::Case(name, span, ..) = &pattern.kind else { unreachable!() };
                Diagnostic::at(*span, format!("unknown case `{name}`"), "")
            }
            Pending::Try { value_span, .. } => Diagnostic::at(
                value_span,
                "can't infer whether this is an `Option` or `Result`",
                "",
            )
            .note("add an annotation, such as `^(Option s64)`"),
            // A type that is still unknown is reported as such.
            Pending::Compare { .. } => return,
            Pending::Join(_) | Pending::Deref { .. } => unreachable!("`decide` leaves none"),
        };
        self.diagnostics.push(diagnostic);
    }

    fn default(&mut self, ty: Ty, kept: &[Ty], span: Span, what: &str) {
        if !kept.contains(&self.root(ty).0) {
            self.choose_collection(ty);
        }
        let (root, shape, _) = self.root(ty);
        if let Shape::Con(_, parts) = shape {
            for part in parts.clone() {
                self.default(part, kept, span, what);
            }
            return;
        }
        if shape.is_decided() || kept.contains(&root) || *shape == Shape::Suspension {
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
            Shape::Any | Shape::Items(..) => unreachable!("`settle` decides every type"),
            Shape::Suspension => Type::suspension(false),
            Shape::Scalar(mask) => mask.single().unwrap().into(),
            Shape::Con(con, parts) => {
                Type::Con(con.clone(), parts.iter().map(|part| self.complete(*part)).collect())
            }
        }
    }

    fn output(&mut self) -> Output {
        let input = &self.inputs[self.current];
        let body = &input.body;
        let types = &self.types[self.current];
        self.locals = types.locals.iter().map(|ty| self.complete(*ty)).collect();
        let returns: Vec<Type> = types.returns.iter().map(|ty| self.complete(*ty)).collect();
        let main = &body.functions[0];
        let signature = Signature {
            params: main.params.iter().map(|p| self.locals[p.0 as usize].clone()).collect(),
            ret: returns[0].clone(),
            suspension: self.complete(types.suspensions[0]),
        };
        let suspensions: Vec<Type> = types.suspensions.iter().map(|t| self.complete(*t)).collect();
        let mut functions = Vec::new();
        let locals = (0..).map(LocalId).zip(&body.locals);
        self.declared = locals.filter_map(|(id, l)| Some((id, l.declared()?))).collect();
        if let Some((params, _)) = &body.method {
            self.declared.extend(main.params.iter().copied().zip(params.iter().cloned()));
        }
        for (index, (function, ret)) in body.functions.iter().zip(returns).enumerate() {
            self.function = index;
            functions.push(ir::Function {
                name: match index {
                    0 => input.name.clone(),
                    _ => format!("{}/{}", input.name, function.name),
                },
                captures: function.captures.len(),
                params: function.captures.iter().chain(&function.params).copied().collect(),
                suspends: suspensions[index] == Type::suspension(true),
                ret_modes: match &body.method {
                    Some((_, ret)) if index == 0 => Some(ret.clone()),
                    _ => function.ret.as_ref().map(|annotation| annotation.modes.clone()),
                },
                body: match function.leaves {
                    Some(_) => {
                        let (value, ty) = (self.lower(&function.body), ret.clone());
                        ir::Expr::new(ty, value.span, ir::ExprKind::Make(0, vec![value]))
                    }
                    None => self.lower(&function.body),
                },
                ret,
            });
        }
        let mut code = ir::Code {
            functions,
            locals: std::mem::take(&mut self.locals),
            names: body.locals.iter().map(|local| local.name.clone()).collect(),
            declared: std::mem::take(&mut self.declared),
        };
        if self.diagnostics.is_empty() {
            own::own(Layouts::new(self.state), &mut code);
            crate::suspend::plan(&mut code);
        }
        let suspension = self.why(self.current, 0, &mut Vec::new());
        Output { signature, code, suspension }
    }

    /// Reports a task whose failure nobody could see.
    fn check_ignored(&mut self, expr: &ir::Expr) {
        if let Type::Con(_, parts) = &expr.ty
            && self.state.is_task(&expr.ty)
            && let Type::Con(Con::Result, _) = &parts[0]
            && !self.is_final
        {
            let message = "this ignores a task that can fail";
            let label = format!("its result is `{}`", parts[0]);
            self.diagnostics.push(Diagnostic::at(expr.span, message, label).note(
                "`join` it, handle the error in it, or bind it to `_` if that doesn't matter",
            ));
        }
    }

    fn lower_all(&mut self, exprs: &'a [Expr]) -> Vec<ir::Expr> {
        exprs.iter().map(|e| self.lower(e)).collect()
    }

    fn new_local(&mut self, ty: &Type) -> LocalId {
        self.locals.push(ty.clone());
        LocalId(self.locals.len() as u32 - 1)
    }

    fn read(&self, local: LocalId, span: Span) -> ir::Expr {
        let ty = self.locals[local.0 as usize].clone();
        ir::Expr::new(ty, span, ir::ExprKind::Local(local, ir::Use::Copy))
    }

    /// Puts a value in a local, unless it is one already, for `body` to look into.
    fn with_local(
        &mut self,
        value: &'a Expr,
        body: impl FnOnce(&mut Self, LocalId) -> ir::Expr,
    ) -> ir::ExprKind {
        let value = self.lower(value);
        if let ir::ExprKind::Local(local, _) = value.kind {
            return body(self, local).kind;
        }
        let local = self.new_local(&value.ty);
        let body = body(self, local);
        ir::ExprKind::Let(local, Box::new(value), Box::new(body))
    }

    /// Reads the captures of a local function, to pass them on.
    fn captures(&self, index: usize, span: Span) -> Vec<ir::Expr> {
        let captures = &self.inputs[self.current].body.functions[index].captures;
        captures.iter().map(|local| self.read(*local, span)).collect()
    }

    /// Marks a call of a function by name if it may suspend.
    fn awaited(&self, expr: &Expr, call: ir::ExprKind, ty: &Type) -> ir::ExprKind {
        let used = self.types[self.current].calls[&expr.id];
        let suspends = self.complete(used) == Type::suspension(true);
        suspend::await_if(suspends, call, ty, expr.span)
    }

    /// Lowers an expression without converting its value.
    fn lower_value(&mut self, expr: &'a Expr) -> ir::Expr {
        let ty = self.complete(self.types[self.current].exprs[expr.id]);
        let span = expr.span;
        let kind = match &expr.kind {
            ExprKind::Unit => ir::ExprKind::Unit,
            ExprKind::Bool(value) => ir::ExprKind::Bool(*value),
            ExprKind::Char(c) => ir::ExprKind::Char(*c),
            ExprKind::Int(value) => self.int(*value, ty.prim(), span),
            ExprKind::Float(text) => self.float(text, ty.prim(), span),
            ExprKind::String(text) => ir::ExprKind::String(text.clone()),
            ExprKind::Local(local) => ir::ExprKind::Local(*local, ir::Use::Copy),
            ExprKind::Value(id) => ir::ExprKind::Value(*id),
            ExprKind::Function(id) => ir::ExprKind::Closure(self.callee(expr, *id), Vec::new()),
            ExprKind::LocalFunction(index) => {
                ir::ExprKind::Closure(ir::Callee::Local(*index), self.captures(*index, span))
            }
            ExprKind::Op(op, _, _, args) if op.is_comparison() => self.lower_comparison(*op, args),
            ExprKind::Op(Op::Atom, _, _, args) => {
                let value = self.lower_all(args);
                let inner = Type::new(Con::Option, [value[0].ty.clone()]);
                let inner = ir::Expr::new(inner, span, ir::ExprKind::Make(1, value));
                ir::ExprKind::Make(0, vec![inner])
            }
            ExprKind::Op(op, _, _, args) if op.collection().is_some() => {
                return self.lower_collection(*op, args, ty, span);
            }
            ExprKind::Op(Op::Str, _, _, args) => {
                let args = self.lower_all(args);
                let args = args.into_iter().map(|arg| self.text_of(arg)).collect();
                ir::ExprKind::Op(Op::Str, args)
            }
            ExprKind::Op(op, name, _, args) if op.waits() => {
                let mut args = self.lower_all(args);
                let suspends = args.first().is_none_or(|function| function.ty.suspends());
                match (op, suspends) {
                    (Op::MayWait, _) => {
                        let value = ir::Expr::new(ty.clone(), span, ir::ExprKind::Bool(suspends));
                        ir::ExprKind::Do(args, Box::new(value))
                    }
                    (Op::TaskWaitFor, true) => {
                        let wait = ir::ExprKind::Op(*op, Vec::new());
                        let wait = suspend::await_if(true, wait, &ty, span);
                        let wait = ir::Expr::new(ty.clone(), span, wait);
                        ir::ExprKind::Do(args, Box::new(wait))
                    }
                    (Op::TaskWaitFor, false) => {
                        ir::ExprKind::Op(Op::Fail(crate::op::Unable::NeedsItself), Vec::new())
                    }
                    (Op::Finally, false) => {
                        // Nothing can cancel it.
                        let [last, first] = [args.pop(), args.pop()].map(Option::unwrap);
                        let call = |function: ir::Expr, ty: Type| {
                            let call = match function.kind {
                                ir::ExprKind::Closure(callee, held) if name == "defer" => {
                                    ir::ExprKind::Call(callee, held)
                                }
                                _ => ir::ExprKind::CallValue(vec![function]),
                            };
                            ir::Expr::new(ty, span, call)
                        };
                        if name == "defer" {
                            // Called directly, they can use values with one owner.
                            let result = self.new_local(&ty);
                            let then = vec![call(last, Type::UNIT)];
                            let value = Box::new(self.read(result, span));
                            let end =
                                ir::Expr::new(ty.clone(), span, ir::ExprKind::Do(then, value));
                            let bindings = vec![(result, call(first, ty))];
                            return let_all(bindings, end);
                        }
                        let locals = [&first, &last].map(|value| self.new_local(&value.ty));
                        let result = self.new_local(&ty);
                        let then = vec![call(self.read(locals[1], span), Type::UNIT)];
                        let value = Box::new(self.read(result, span));
                        let end = ir::Expr::new(ty.clone(), span, ir::ExprKind::Do(then, value));
                        let called = call(self.read(locals[0], span), ty);
                        let bindings =
                            vec![(locals[0], first), (locals[1], last), (result, called)];
                        return let_all(bindings, end);
                    }
                    _ => suspend::await_if(true, ir::ExprKind::Op(*op, args), &ty, span),
                }
            }
            ExprKind::Op(Op::AtomGet, _, _, args) => {
                let args = self.lower_all(args);
                if self.state.is_shared(&args[0].ty) {
                    return self.library_call(crate::owned::SHARED_VALUE, args, ty, span);
                }
                ir::ExprKind::Op(Op::AtomGet, args)
            }
            ExprKind::Op(op, _, _, args) => ir::ExprKind::Op(*op, self.lower_all(args)),
            ExprKind::Vector(items) => {
                let Type::Con(_, parts) = &ty else { unreachable!() };
                let array_ty = Type::new(Con::Array, parts.iter().cloned());
                let array = ir::ExprKind::Array(self.lower_all(items));
                let array = ir::Expr::new(array_ty, span, array);
                return self.library_call("vec-of", vec![array], ty, span);
            }
            ExprKind::CallDef(id, args) => {
                let callee = self.callee(expr, *id);
                let args = self.lower_all(args);
                self.awaited(expr, ir::ExprKind::Call(callee, args), &ty)
            }
            ExprKind::CallLocal(index, args) => {
                // Captured locals are passed first.
                let mut all = self.captures(*index, span);
                all.extend(self.lower_all(args));
                self.awaited(expr, ir::ExprKind::Call(ir::Callee::Local(*index), all), &ty)
            }
            ExprKind::CallValue(callee, args) => {
                let mut all = vec![self.lower(callee)];
                all.extend(self.lower_all(args));
                let suspends = all[0].ty.suspends();
                suspend::await_if(suspends, ir::ExprKind::CallValue(all), &ty, span)
            }
            ExprKind::Make(maker, _, args) => {
                let case = match maker {
                    Maker::Case(_, case) => *case,
                    Maker::None | Maker::Ok | Maker::Tuple => 0,
                    Maker::Some | Maker::Err => 1,
                };
                if let Some(bits) = self.state.flags(&ty) {
                    let values = self.lower_all(args);
                    return make_flags(&ty, bits, values, span);
                }
                ir::ExprKind::Make(case, self.lower_all(args))
            }
            ExprKind::Array(items) => ir::ExprKind::Array(self.lower_all(items)),
            ExprKind::Set(items) => {
                let Type::Con(_, parts) = &ty else { unreachable!() };
                let array_ty = Type::new(Con::Array, parts.iter().cloned());
                let array = ir::ExprKind::Array(self.lower_all(items));
                let array = ir::Expr::new(array_ty, span, array);
                return self.library_call("set-of", vec![array], ty, span);
            }
            ExprKind::Map(entries) => {
                let Type::Con(_, parts) = &ty else { unreachable!() };
                let entry = Type::new(Con::Tuple, parts.iter().cloned());
                let entries = (entries.chunks(2))
                    .map(|pair| {
                        let pair = self.lower_all(pair);
                        ir::Expr::new(entry.clone(), span, ir::ExprKind::Make(0, pair))
                    })
                    .collect();
                let array_ty = Type::new(Con::Array, [entry]);
                let array = ir::Expr::new(array_ty, span, ir::ExprKind::Array(entries));
                return self.library_call("map-of", vec![array], ty, span);
            }
            ExprKind::Keyword(name) => {
                let name = ir::ExprKind::String(name.as_str().into());
                let name = ir::Expr::new(Type::new(Con::String, []), span, name);
                ir::ExprKind::Make(0, vec![name])
            }
            ExprKind::Field(record, name, _) => self.with_local(record, |this, local| {
                let record = &this.locals[local.0 as usize];
                let fields = this.state.record(record).unwrap();
                let index = fields.iter().position(|f| f.name == *name).unwrap();
                if let Some(bits) = this.state.flags(record) {
                    return flag(local, bits, index, span);
                }
                let place =
                    ir::Place { local, path: vec![(0, index)], last: false, borrowed: false };
                ir::Expr::new(ty.clone(), span, ir::ExprKind::Project(place))
            }),
            ExprKind::Update(map, updates) if self.is_map(&ty) => {
                let mut map = self.lower(map);
                for (name, key_span, value) in updates {
                    let key = ir::ExprKind::String(name.as_str().into());
                    let key = ir::Expr::new(Type::new(Con::String, []), *key_span, key);
                    let keyword = Type::new(self.state.core_con("Keyword"), []);
                    let key = ir::Expr::new(keyword, *key_span, ir::ExprKind::Make(0, vec![key]));
                    let args = vec![map, key, self.lower(value)];
                    map = self.library_call("map-assoc", args, ty.clone(), span);
                }
                return map;
            }
            ExprKind::Update(record, updates) => self.with_local(record, |this, local| {
                let state = this.state;
                let fields = state.record(&ty).unwrap();
                let mut values = vec![None; fields.len()];
                let mut bindings = Vec::new();
                for (name, _, value) in updates {
                    let index = fields.iter().position(|f| f.name == *name).unwrap();
                    let value = this.lower(value);
                    let new = this.new_local(&value.ty);
                    values[index] = Some(this.read(new, value.span));
                    bindings.push((new, value));
                }
                let values = (values.into_iter().enumerate())
                    .map(|(i, value)| {
                        value.unwrap_or_else(|| {
                            if let Some(bits) = state.flags(&ty) {
                                return flag(local, bits, i, span);
                            }
                            let place = ir::Place {
                                local,
                                path: vec![(0, i)],
                                last: false,
                                borrowed: false,
                            };
                            let kind = ir::ExprKind::Project(place);
                            ir::Expr::new(fields[i].ty.clone(), span, kind)
                        })
                    })
                    .collect();
                let make = match state.flags(&ty) {
                    Some(bits) => make_flags(&ty, bits, values, span),
                    None => ir::Expr::new(ty.clone(), span, ir::ExprKind::Make(0, values)),
                };
                let_all(bindings, make)
            }),
            ExprKind::Match(value, arms) => {
                self.with_local(value, |this, local| this.lower_match(local, arms, &ty, span))
            }
            ExprKind::Try(value, convert, _) => self.with_local(value, |this, local| {
                let (value_ty, span) = (this.locals[local.0 as usize].clone(), value.span);
                let Type::Con(con, parts) = &value_ty else { unreachable!() };
                let is_option = *con == Con::Option;
                let project = |case: usize, part: &Type| {
                    let place =
                        ir::Place { local, path: vec![(case, 0)], last: false, borrowed: false };
                    ir::Expr::new(part.clone(), span, ir::ExprKind::Project(place))
                };
                let failure = match convert {
                    _ if is_option => Vec::new(),
                    None => vec![project(1, &parts[1])],
                    Some((error, converted)) => {
                        let converted = this.lower(converted);
                        vec![let_all(vec![(*error, project(1, &parts[1]))], converted)]
                    }
                };
                let failure = ir::ExprKind::Make(!is_option as usize, failure);
                let failure = this.leave(this.function, span, failure);
                let success = is_option as usize;
                let place = ir::Place { local, path: Vec::new(), last: false, borrowed: false };
                let test = ir::ExprKind::Matches(place, ir::Pattern::Case(success, Vec::new()));
                let kind = ir::ExprKind::If(
                    Box::new(ir::Expr::new(Prim::Bool.into(), span, test)),
                    Box::new(project(success, &parts[0])),
                    Box::new(ir::Expr::new(
                        ty.clone(),
                        span,
                        ir::ExprKind::Return(Box::new(failure)),
                    )),
                );
                ir::Expr::new(ty.clone(), span, kind)
            }),
            ExprKind::Left(value) => self.with_local(value, |this, local| {
                let Type::Con(_, parts) = this.locals[local.0 as usize].clone() else {
                    unreachable!()
                };
                let place = |path| ir::Place { local, path, last: false, borrowed: false };
                let project = |case: usize| {
                    let kind = ir::ExprKind::Project(place(vec![(case, 0)]));
                    ir::Expr::new(parts[case].clone(), span, kind)
                };
                let stayed = ir::Pattern::Case(0, Vec::new());
                let test = ir::ExprKind::Matches(place(Vec::new()), stayed);
                let leave = ir::ExprKind::Return(Box::new(project(1)));
                let kind = ir::ExprKind::If(
                    Box::new(ir::Expr::new(Prim::Bool.into(), span, test)),
                    Box::new(project(0)),
                    Box::new(ir::Expr::new(ty.clone(), span, leave)),
                );
                ir::Expr::new(ty.clone(), span, kind)
            }),
            ExprKind::Let(bindings, body) => {
                let bindings = self.lower_bindings(bindings);
                return let_all(bindings, self.lower(body));
            }
            ExprKind::Do(first, last) => {
                let first = self.lower_all(first);
                first.iter().for_each(|expr| self.check_ignored(expr));
                ir::ExprKind::Do(first, Box::new(self.lower(last)))
            }
            ExprKind::If(condition, then, other, _) => ir::ExprKind::If(
                Box::new(self.lower(condition)),
                Box::new(self.lower(then)),
                Box::new(self.lower(other)),
            ),
            ExprKind::Loop(id, params, bindings, body) => ir::ExprKind::Loop(ir::Loop {
                id: *id,
                params: params.clone(),
                values: self.lower_bindings(bindings).into_iter().map(|(_, value)| value).collect(),
                body: Box::new(self.lower(body)),
            }),
            ExprKind::Recur(id, params, args) => {
                ir::ExprKind::Recur(*id, params.clone(), self.lower_all(args))
            }
            ExprKind::Replace(held, value) => {
                ir::ExprKind::Op(Op::Replace(*held), vec![self.lower(value)])
            }
            // What it promises about functions is checked when they get to the local.
            ExprKind::Ascribe(Annotation { modes, .. }, inner) if *modes != Modes::Plain => {
                let value = self.lower(inner);
                let local = self.new_local(&value.ty);
                let declared = Declared { mark: None, modes: Some(modes.clone()) };
                self.declared.insert(local, declared);
                let read = self.read(local, span);
                ir::ExprKind::Let(local, Box::new(value), Box::new(read))
            }
            ExprKind::Ascribe(_, inner) | ExprKind::Steady(inner, ..) => return self.lower(inner),
            ExprKind::Error => unreachable!(),
        };
        ir::Expr { ty, span, kind }
    }

    /// What a function returns so that the one around the forms that it is in returns `value`.
    fn leave(&self, function: usize, span: Span, value: ir::ExprKind) -> ir::Expr {
        let ret = self.complete(self.types[self.current].returns[function]);
        let value = match self.inputs[self.current].body.functions[function].leaves {
            Some(around) => ir::ExprKind::Make(1, vec![self.leave(around, span, value)]),
            None => value,
        };
        ir::Expr::new(ret, span, value)
    }

    fn lower_bindings(&mut self, bindings: &'a [(LocalId, Expr)]) -> Vec<(LocalId, ir::Expr)> {
        bindings.iter().map(|(local, value)| (*local, self.lower(value))).collect()
    }

    /// Turns arms into a chain of tests, after checking that they cover every value.
    fn lower_match(
        &mut self,
        local: LocalId,
        arms: &'a [(Pattern, Expr)],
        ty: &Type,
        span: Span,
    ) -> ir::Expr {
        let value_ty = self.locals[local.0 as usize].clone();
        let mut lowered = Vec::new();
        for (pattern, body) in arms {
            let mut bindings = Vec::new();
            let test =
                self.lower_pattern(pattern, &value_ty, local, &mut Vec::new(), &mut bindings);
            let body = self.lower(body);
            lowered.push((test, pattern.span, let_all(bindings, body)));
        }
        let patterns: Vec<_> =
            lowered.iter().map(|(test, span, _)| (test.clone(), *span)).collect();
        let layouts = Layouts::new(self.state);
        self.diagnostics.extend(matching::check(layouts, &value_ty, &patterns, span));
        let mut result = lowered.pop().unwrap().2;
        while let Some((pattern, pattern_span, body)) = lowered.pop() {
            let place = ir::Place { local, path: Vec::new(), last: false, borrowed: false };
            let test = ir::ExprKind::Matches(place, pattern);
            let test = ir::Expr::new(Prim::Bool.into(), pattern_span, test);
            let kind = ir::ExprKind::If(Box::new(test), Box::new(body), Box::new(result));
            result = ir::Expr::new(ty.clone(), span, kind);
        }
        result
    }

    /// Lowers a pattern for the part of `local` at `path`, collecting what it binds.
    fn lower_pattern(
        &mut self,
        pattern: &Pattern,
        ty: &Type,
        local: LocalId,
        path: &mut Vec<(usize, usize)>,
        bindings: &mut Vec<(LocalId, ir::Expr)>,
    ) -> ir::Pattern {
        let mut fields: Vec<(usize, &Pattern)> = Vec::new();
        let case = match &pattern.kind {
            PatternKind::Any => return ir::Pattern::Any,
            PatternKind::Bind(name) => {
                let value = match path.is_empty() {
                    true => self.read(local, pattern.span),
                    false => {
                        let place =
                            ir::Place { local, path: path.clone(), last: false, borrowed: false };
                        ir::Expr::new(ty.clone(), pattern.span, ir::ExprKind::Project(place))
                    }
                };
                bindings.push((*name, value));
                return ir::Pattern::Any;
            }
            PatternKind::Bool(value) => return ir::Pattern::Bool(*value),
            PatternKind::Char(c) => return ir::Pattern::Char(*c),
            PatternKind::Int(value) => {
                self.int(*value, ty.prim(), pattern.span);
                return ir::Pattern::Int(*value);
            }
            PatternKind::String(text) => return ir::Pattern::String(text.clone()),
            // It is a record of its name.
            PatternKind::Keyword(name) => {
                return ir::Pattern::Case(0, vec![(0, ir::Pattern::String(name.clone()))]);
            }
            PatternKind::Case(name, _, _, args) => {
                let Type::Con(con, _) = ty else { unreachable!() };
                fields.extend(args.iter().enumerate());
                self.state.case_index(con, name).unwrap()
            }
            PatternKind::Fields(_) if self.state.flags(ty).is_some() => {
                self.diagnostics.push(crate::resolve::flags_pattern(pattern.span));
                return ir::Pattern::Any;
            }
            PatternKind::Fields(named) => {
                let record = self.state.record(ty).unwrap();
                for (name, _, pattern) in named {
                    fields.push((record.iter().position(|f| f.name == *name).unwrap(), pattern));
                }
                0
            }
        };
        let slots = Layouts::new(self.state).cases(ty).unwrap().cases.swap_remove(case);
        let mut tests = Vec::new();
        for (index, pattern) in fields {
            path.push((case, index));
            let test = self.lower_pattern(pattern, &slots[index].ty, local, path, bindings);
            path.pop();
            if !matches!(test, ir::Pattern::Any) {
                tests.push((index, test));
            }
        }
        ir::Pattern::Case(case, tests)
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

/// Binds locals one after another around `body`.
fn let_all(bindings: Vec<(LocalId, ir::Expr)>, body: ir::Expr) -> ir::Expr {
    bindings.into_iter().rev().fold(body, |body, (local, value)| {
        let (ty, span) = (body.ty.clone(), body.span);
        ir::Expr::new(ty, span, ir::ExprKind::Let(local, Box::new(value), Box::new(body)))
    })
}

/// Whether a flag is there, in a local with a value of flags.
fn flag(local: LocalId, bits: Prim, index: usize, span: Span) -> ir::Expr {
    let ty = Type::from(bits);
    let place = ir::Place { local, path: vec![(0, 0)], last: false, borrowed: false };
    let all = ir::Expr::new(ty.clone(), span, ir::ExprKind::Project(place));
    let mask = ir::Expr::new(ty.clone(), span, ir::ExprKind::Int(1 << index));
    let bit = ir::Expr::new(ty.clone(), span, ir::ExprKind::Op(Op::BitAnd, vec![all, mask]));
    let zero = ir::Expr::new(ty, span, ir::ExprKind::Int(0));
    ir::Expr::new(Prim::Bool.into(), span, ir::ExprKind::Op(Op::Ne, vec![bit, zero]))
}

/// A value of flags, given whether each is there.
fn make_flags(ty: &Type, bits: Prim, values: Vec<ir::Expr>, span: Span) -> ir::Expr {
    let number = |value: i128| ir::Expr::new(bits.into(), span, ir::ExprKind::Int(value));
    let (mut known, mut others) = (0, Vec::new());
    for (index, value) in values.into_iter().enumerate() {
        let mask = 1 << index;
        match value.kind {
            ir::ExprKind::Bool(is_set) => known |= if is_set { mask } else { 0 },
            _ => {
                let parts = [value, number(mask), number(0)].map(Box::new);
                let [condition, then, other] = parts;
                let kind = ir::ExprKind::If(condition, then, other);
                others.push(ir::Expr::new(bits.into(), span, kind));
            }
        }
    }
    let all = others.into_iter().fold(number(known), |all, part| {
        ir::Expr::new(bits.into(), span, ir::ExprKind::Op(Op::BitOr, vec![all, part]))
    });
    ir::Expr::new(ty.clone(), span, ir::ExprKind::Make(0, vec![all]))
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
            endless: Vec::new(),
            inputs: &[],
            types: Vec::new(),
            pending: Vec::new(),
            current: 0,
            function: 0,
            locals: Vec::new(),
            declared: BTreeMap::new(),
            requests: Vec::new(),
            bounds: Vec::new(),
            steady: None,
            needs: Vec::new(),
            is_final: false,
        };
        let file = Sources::default().add("test", "x");
        test(&mut engine, Span { file, start: 0, end: 1 });
    }

    fn function(engine: &mut Engine, parts: &[Ty]) -> Ty {
        let mut parts = parts.to_vec();
        parts.push(engine.unknown_suspension());
        engine.new_type(Shape::Con(Con::Fn, parts), None)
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
            e.default(ty, &[], span, "this");
            assert_eq!(e.complete(ty).to_string(), "(Fn [s64] f64)");
            let any = e.any();
            let ty = function(e, &[any]);
            e.default(ty, &[], span, "the type of `x`");
            assert_eq!(message(e), "can't infer the type of `x`");
        });
    }
}
