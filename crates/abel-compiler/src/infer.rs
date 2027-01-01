//! Finds the type of every expression and produces typed code.
//!
//! Each type starts out as anything, or as a set of possible scalar types: a number
//! literal starts with all number types, for example. Finding uses narrows it, and
//! types that must be equal are merged. Mutually recursive definitions are inferred
//! together.

mod collections;
mod convert;
mod expr;
mod lower;
mod solve;
mod suspend;

use self::convert::{Literal, literal};
use self::suspend::{Bound, Chain, Target};
use crate::ir;
use crate::layout::Layouts;
use crate::matching;
use crate::modes::{Declared, Modes};
use crate::op::{Maker, Op, Scheme};
use crate::resolve::{
    Annotation, Body, Expr, ExprKind, Pattern, PatternKind, Steady, arity_error, count,
    unknown_field,
};
use crate::state::{DefKind, Field, State, TypeKind};
use crate::types::{
    Collection, Collections, Con, Generic, Limits, Mask, Named, Need, Prim, ProtocolName,
    Signature, Type,
};
use crate::{DefId, LocalId};
use abel_syntax::{Diagnostic, Span};
use serde::{Deserialize, Serialize};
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
#[derive(Serialize, Deserialize)]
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
    /// Functions that the definitions use without naming them, by the definition's index.
    pub hidden: Vec<(usize, DefId)>,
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
    Try {
        value: Ty,
        value_span: Span,
        ret: Ty,
        convert: Option<(Ty, Ty)>,
        head: Span,
        result: Ty,
        stops: Option<usize>,
    },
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
    steady: Option<(Span, Steady)>,
    /// Types that must implement protocols.
    needs: Vec<(Ty, Arc<ProtocolName>, Chain)>,
    /// What makes dynamic values where they are expected, with the inputs that do.
    hidden: Vec<(usize, DefId)>,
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
        true => Ok(Solved { all, requests: engine.requests, needs, hidden: engine.hidden }),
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
        hidden: Vec::new(),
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
            let fixed = input.expected.as_ref().filter(|_| i == 0).map(|(all, _)| &all.ret);
            let declared = function.ret.as_ref().map(|annotation| &annotation.ty).or(fixed);
            engine.produce(&function.body, ret, declared);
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
    if state.watch.is_on() {
        engine.note_locals();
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

    /// Notes the types of local names.
    fn note_locals(&self) {
        for (input, types) in self.inputs.iter().zip(&self.types) {
            for (local, ty) in input.body.locals.iter().zip(&types.locals) {
                let show = || self.show(self.shape(*ty));
                self.state.watch.local_type(local.span, show);
            }
            for (index, span) in &input.body.named {
                let function = &input.body.functions[*index];
                let params = function.params.iter().map(|param| types.locals[param.0 as usize]);
                let show = |ty: Ty| self.show(self.shape(ty));
                let text = || {
                    let params: Vec<_> = params.map(show).collect();
                    format!("(Fn [{}] {})", params.join(" "), show(types.returns[*index]))
                };
                self.state.watch.local_type(*span, text);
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
        if let Some(note) = self.dynamic_note(&found_shape, &expected_shape) {
            diagnostic = diagnostic.note(note);
        }
        self.diagnostics.push(diagnostic);
    }

    /// What a dynamic value would do about two types that differ.
    fn dynamic_note(&self, found: &Shape, expected: &Shape) -> Option<String> {
        let (a, a_parts, b, b_parts) = match (found, expected) {
            (Shape::Con(a, a_parts), Shape::Con(b, b_parts)) => (a, &a_parts[..], b, &b_parts[..]),
            // A collection of any kind, whose items are the last argument.
            (Shape::Con(a, a_parts), Shape::Items(_, b_parts)) => {
                let last = a_parts.len().saturating_sub(1);
                (a, &a_parts[last..], a, &b_parts[b_parts.len() - 1..])
            }
            _ => return None,
        };
        if a == b {
            return a_parts.iter().zip(b_parts).find_map(|(a_part, b_part)| {
                let (found, expected) = (self.shape(*a_part), self.shape(*b_part));
                let becomes = |from: &Shape, to: &Shape| {
                    let Shape::Con(con, _) = to else { return None };
                    let (protocol, _) = self.state.dynamic(con).filter(|_| from != to)?;
                    (self.implements(from).any(|(known, _)| known == protocol))
                        .then(|| (self.show(from), self.state.def(protocol).name.clone()))
                };
                if *a == Con::Fn {
                    return becomes(expected, found).map(|(_, protocol)| {
                        format!("`(fn [x] (f x))` makes a `{protocol}` of each value for `f`")
                    });
                }
                becomes(found, expected).map(|(ty, protocol)| {
                    format!(
                        "`{ty}` implements `{protocol}`, but what exists already isn't \
                         converted; `(dyn {protocol} x)` makes each value dynamic"
                    )
                })
            });
        }
        if let Some((protocol, _)) = self.state.dynamic(b) {
            let name = &self.state.def(protocol).name;
            return (self.implements(found).any(|(known, _)| known == protocol))
                .then(|| format!("`(dyn {name} x)` makes a `{name}` of it"));
        }
        if self.state.dynamic(a).is_some() {
            return None;
        }
        let others: Vec<_> = self.implements(expected).collect();
        let (shared, _) = self.implements(found).find(|one| others.contains(one))?;
        if self.state.is_library(shared) {
            return None;
        }
        let name = &self.state.def(shared).name;
        Some(format!(
            "both implement `{name}`, so they can be together where the type is given, as in \
             `^{name}` or `^(Vec {name})`"
        ))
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
            hidden: Vec::new(),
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
