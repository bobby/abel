//! Protocols and their implementations.
//!
//! A protocol's method is a generic function whose first type variable is the type that
//! implements the protocol. Each method of an implementation is a function that no
//! namespace holds, and a call is compiled to the one for the type it is used with.
//!
//! Which implementation a call needs isn't known before types are inferred, so what the
//! implementation needs in turn isn't either. Inference therefore only collects that a
//! type must implement a protocol, which affects no other type. `solve_needs` then finds
//! out what that means for type variables, or that an implementation is missing.

use crate::DefId;
use crate::compiler::{Compiler, Result, def_name, export_mark, head, implementations, one};
use crate::infer::{Input, Output};
use crate::layout::Layouts;
use crate::library::CORE;
use crate::modes::{Declared, Mark, Modes, mark, no_mark};
use crate::op::Op;
use crate::resolve::{
    Body, Resolver, SPECIAL, annotation_form, fn_syntax, parse_type, reserved, suspending_result,
    type_variables,
};
use crate::state::{Class, Def, DefKind, Dynamic, Field, Scope, State, TypeDef, TypeKind};
use crate::types::{Con, Generic, Limits, Mask, Need, Prim, ProtocolName, Signature, Type, TypeId};
use abel_syntax::{Diagnostic, Form, Kind, Span, Symbol};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::Arc;

/// What a hidden definition or a method is for.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub(crate) enum Part {
    /// A protocol's method.
    Method(DefId),
    /// The type of a protocol's dynamic values.
    Dynamic(DefId),
    /// The function that makes a protocol's dynamic values where they are expected.
    Maker(DefId),
    /// The protocol, and the type that implements it as it was written.
    Implementation(DefId, Arc<Form>),
}

impl Part {
    pub fn is_method(&self) -> bool {
        matches!(self, Part::Method(_))
    }
}

/// A type without its arguments. Each has at most one implementation of a protocol.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub(crate) enum Head {
    Prim(Prim),
    /// A record or variant, by name, so that redefining it keeps its implementations.
    Named(DefId),
    Tuple(usize),
    Other(Con),
}

#[derive(Clone, Serialize, Deserialize)]
pub(crate) struct Implementation {
    pub namespace: String,
    pub span: Span,
    /// How many arguments the type has. They are the first type variables of each method.
    pub params: usize,
    /// The only type that it is for, instead of all with other arguments. Only the library
    /// has such implementations.
    pub exact: Option<Type>,
    pub methods: BTreeMap<String, DefId>,
}

/// What a set of requirements means for type variables.
#[derive(Default)]
struct Reduced {
    needs: Vec<Need>,
    /// Variables whose values must have each of the abilities.
    compared: [BTreeSet<u32>; 3],
    seen: HashSet<(DefId, Type)>,
}

impl State {
    pub(crate) fn type_head(&self, ty: &Type) -> Option<Head> {
        Some(match ty {
            Type::Prim(prim) => Head::Prim(*prim),
            Type::Con(Con::Named(named), _) if self.is_current(named.id) => {
                Head::Named(self.type_def(named.id).def)
            }
            Type::Con(Con::Tuple, parts) => Head::Tuple(parts.len()),
            Type::Con(
                con
                @ (Con::Option | Con::Result | Con::Array | Con::String | Con::Atom | Con::Weak),
                _,
            ) => Head::Other(con.clone()),
            Type::Var(_) | Type::Con(..) => return None,
        })
    }

    fn protocol_methods(&self, id: DefId) -> Option<&BTreeMap<String, DefId>> {
        match &self.def(id).kind {
            Some(DefKind::Protocol { methods }) => Some(methods),
            _ => None,
        }
    }

    /// The implementation of a protocol for a type, unless it lacks something.
    pub(crate) fn implementation(&self, protocol: DefId, ty: &Type) -> Option<&Implementation> {
        let found = self.implementations.get(&(protocol, self.type_head(ty)?))?;
        let params = if let Type::Con(_, parts) = ty { parts.len() } else { 0 };
        let methods = self.protocol_methods(protocol)?;
        let is_complete = methods.keys().all(|name| found.methods.contains_key(name));
        let is_for = match &found.exact {
            Some(exact) => ty == exact,
            None => found.params == params,
        };
        (is_for && is_complete).then_some(found)
    }

    /// Finds out what a requirement means for the variables in its type.
    fn reduce(
        &self,
        need: &Need,
        because: &[String],
        all: &mut Reduced,
    ) -> std::result::Result<(), Diagnostic> {
        if !all.seen.insert((need.protocol.id, need.ty.clone())) {
            return Ok(());
        }
        let parts = match &need.ty {
            Type::Var(_) => {
                all.needs.push(need.clone());
                return Ok(());
            }
            Type::Prim(_) => &[][..],
            Type::Con(_, parts) => parts,
        };
        let protocol = &need.protocol.name;
        let Some(found) = self.implementation(need.protocol.id, &need.ty) else {
            return Err(self.missing(need, because));
        };
        let shown = self.show_type(&need.ty);
        for generic in found.methods.values().filter_map(|method| self.generic(*method)) {
            for (limits, part) in generic.vars.iter().zip(parts) {
                for (i, (needed, op)) in limits.clone().abilities().into_iter().enumerate() {
                    if !*needed || self.compare(part, op, &mut all.compared[i]) {
                        continue;
                    }
                    let part = self.show_type(part);
                    let what = if op == Op::Readable { "made from text" } else { "compared" };
                    let message = format!("values of `{part}` can't be {what}");
                    let note = format!("`{shown}` implements `{protocol}` only if they can");
                    return Err(explain(message, need, because).note(note));
                }
            }
            for inner in &generic.needs {
                let Type::Var(index) = inner.ty else { continue };
                let Some(part) = parts.get(index as usize) else { continue };
                let mut because = because.to_vec();
                because.push(format!(
                    "`{shown}` implements `{protocol}` only if `{}` implements `{}`",
                    self.show_type(part),
                    inner.protocol.name
                ));
                let (protocol, ty) = (inner.protocol.clone(), part.clone());
                self.reduce(&Need { protocol, ty, why: need.why.clone() }, &because, all)?;
            }
        }
        Ok(())
    }

    /// Whether types can stand for the variables of a compiled function.
    pub(crate) fn fits(&self, generic: &Generic, args: &[Type]) -> bool {
        let none = &mut BTreeSet::new();
        generic.vars.iter().zip(args).all(|(limits, arg)| {
            let abilities = limits.clone().abilities().map(|(needed, op)| (*needed, op));
            abilities.into_iter().all(|(needed, op)| !needed || self.compare(arg, op, none))
        }) && generic.needs.iter().all(|need| {
            let Type::Var(index) = need.ty else { return true };
            let need = Need { ty: args[index as usize].clone(), ..need.clone() };
            self.reduce(&need, &[], &mut Reduced::default()).is_ok()
        })
    }

    /// Whether values of a type can be compared, or made from text, given that those of the
    /// variables that are collected can be.
    fn compare(&self, ty: &Type, op: Op, vars: &mut BTreeSet<u32>) -> bool {
        let is_order = op.is_comparison() && !op.is_equality();
        match ty {
            Type::Var(index) => {
                vars.insert(*index);
                true
            }
            Type::Prim(prim) => !is_order || Mask::ORDERED.contains(*prim),
            Type::Con(Con::String, _) => true,
            Type::Con(Con::Fn, _) => false,
            Type::Con(..) if is_order => false,
            Type::Con(_, parts) => {
                let layouts = Layouts::new(self);
                let lacks = match op {
                    Op::Readable => layouts.is_unreadable(ty),
                    _ => layouts.has_function(ty),
                };
                !lacks && parts.iter().all(|part| self.compare(part, op, vars))
            }
        }
    }

    /// Says that a type doesn't implement a protocol, and why it must.
    pub(crate) fn missing(&self, need: &Need, because: &[String]) -> Diagnostic {
        let (shown, protocol) = (self.show_type(&need.ty), &need.protocol.name);
        let message = format!("`{shown}` doesn't implement `{protocol}`");
        let diagnostic = explain(message, need, because);
        let Some(head) = self.type_head(&need.ty) else {
            return match &need.ty {
                Type::Con(Con::Fn, _) => diagnostic.note("functions can't implement protocols"),
                _ => diagnostic.note("the type was redefined after this value was made"),
            };
        };
        let Some(found) = self.implementations.get(&(need.protocol.id, head)) else {
            return diagnostic;
        };
        let methods = self.protocol_methods(need.protocol.id).into_iter().flatten();
        let lacking: Vec<_> = (methods.map(|(name, _)| name))
            .filter(|name| !found.methods.contains_key(*name))
            .map(|name| format!("`{name}`"))
            .collect();
        let label = match lacking.is_empty() {
            true if let Some(exact) = &found.exact => {
                return diagnostic.note(format!("`{}` does", self.show_type(exact)));
            }
            true => "this implementation is for the type's previous definition".to_owned(),
            false => format!("this implementation lacks {}", lacking.join(", ")),
        };
        diagnostic.label(found.span, label)
    }
}

fn is_concrete(ty: &Type) -> bool {
    match ty {
        Type::Prim(_) => true,
        Type::Var(_) => false,
        Type::Con(_, parts) => parts.iter().all(is_concrete),
    }
}

/// A message about a requirement, with the calls that lead to it.
fn explain(message: String, need: &Need, because: &[String]) -> Diagnostic {
    let mut steps = need.why.iter();
    let mut diagnostic = match steps.next() {
        Some((span, text)) => Diagnostic::at(*span, message, text.clone()),
        None => Diagnostic::new(message),
    };
    for (span, text) in steps {
        if diagnostic.labels.iter().all(|label| label.span != *span) {
            diagnostic = diagnostic.label(*span, text.clone());
        }
    }
    because.iter().fold(diagnostic, |diagnostic, text| diagnostic.note(text))
}

/// A parsed `(show ^string [self])`.
struct MethodSyntax<'f> {
    name: &'f str,
    span: Span,
    params: &'f Form,
}

fn method_syntax(form: &Form) -> std::result::Result<MethodSyntax<'_>, Diagnostic> {
    let example = "such as `(show ^string [self])`";
    let error = |span| Diagnostic::at(span, "expected a method", example);
    let (name, params) = match form.list() {
        Some([name, params]) => (name, params),
        Some([name, params, Form { kind: Kind::String(_), .. }]) => (name, params),
        Some([_, _, extra, ..]) => {
            return Err(Diagnostic::at(
                extra.span,
                "a protocol's method has no body",
                "unexpected",
            )
            .note("`extend` implements it for a type"));
        }
        _ => return Err(error(form.span)),
    };
    if !matches!(params.kind, Kind::Vector(_)) {
        return Err(error(form.span));
    }
    let span = name.span;
    no_mark(name)?;
    if let Some(export) = export_mark(name)? {
        return Err(Diagnostic::at(export.span, "a protocol's method can't be exported", ""));
    }
    if let Some(ty) = annotation_form(name)? {
        return Err(Diagnostic::at(
            ty.span,
            "the result type goes on the parameter vector",
            "move this",
        )
        .note(example));
    }
    Ok(MethodSyntax { name: def_name(name)?, span, params })
}

/// Reads the methods of a protocol, given the forms after its name.
pub(crate) fn check_methods(name: &Form, forms: &[Form]) -> std::result::Result<(), Diagnostic> {
    let mut known: Vec<MethodSyntax> = Vec::new();
    for form in forms {
        let method = method_syntax(form)?;
        if let Some(first) = known.iter().find(|other| other.name == method.name) {
            let message = format!("duplicate method `{}`", method.name);
            return Err(
                Diagnostic::at(method.span, message, "").label(first.span, "first declared here")
            );
        }
        known.push(method);
    }
    match known.is_empty() {
        true => Err(Diagnostic::at(name.span, format!("`{name}` has no methods"), "")
            .note("such as `(show ^string [self])`")),
        false => Ok(()),
    }
}

/// The names that a definition would add besides its own.
pub(crate) fn method_names(form: &Form) -> impl Iterator<Item = &str> {
    let items = form.list().unwrap_or(&[]);
    let is_protocol = head(form) == Some("defprotocol");
    items.iter().skip(2).filter(move |_| is_protocol).filter_map(head)
}

/// What evaluating `extend` did.
pub(crate) struct Extended {
    pub methods: Vec<DefId>,
    /// Whether the type didn't implement the protocol before.
    pub is_new: bool,
    pub protocol: DefId,
}

impl Compiler {
    /// Records the methods of a protocol, so that others can refer to them.
    pub(crate) fn declare_methods(
        &mut self,
        protocol: DefId,
        forms: &[Form],
    ) -> std::result::Result<(), Diagnostic> {
        let ns = self.state.def(protocol).namespace.clone();
        let old = self.state.protocol_methods(protocol).cloned().unwrap_or_default();
        let mut methods = BTreeMap::new();
        for form in forms {
            let MethodSyntax { name, span, params } = method_syntax(form)?;
            let namespace = &self.state.namespaces[&ns];
            if namespace.refers.contains_key(name) {
                let message = format!("`{name}` is already referred from another namespace");
                return Err(Diagnostic::at(span, message, ""));
            }
            if let Some((owner, case)) = namespace.cases.get(name) {
                return Err(self.case_conflict(name, span, *owner, *case));
            }
            let reused = old.get(name).copied();
            if let Some(other) = namespace.defs.get(name).filter(|id| Some(**id) != reused) {
                return Err(self.already_defined(name, span, *other));
            }
            let id = reused.unwrap_or(DefId(self.state.defs.len() as u32));
            let Kind::Vector(params) = &params.kind else { unreachable!() };
            let docs = match form.list().and_then(|items| items.get(2)).map(|docs| &docs.kind) {
                Some(Kind::String(text)) => Some((&**text).into()),
                _ => None,
            };
            let def = Def {
                docs,
                param_spans: params.iter().map(|param| param.span).collect(),
                deps: [protocol].into(),
                kind: reused.and_then(|id| self.state.def(id).kind.clone()),
                part: Some(Part::Method(protocol)),
                ..Def::new(&ns, name, span, form.clone(), Class::Function)
            };
            match reused {
                Some(id) => *self.state.def_mut(id) = def,
                None => self.state.defs.push(def.into()),
            }
            self.state.namespaces.get_mut(&ns).unwrap().defs.insert(name.to_owned(), id);
            methods.insert(name.to_owned(), id);
        }
        for id in old.values().filter(|id| !methods.values().any(|new| new == *id)) {
            for namespace in self.state.namespaces.values_mut() {
                namespace.defs.retain(|_, known| known != id);
                namespace.refers.retain(|_, known| known != id);
            }
            self.state.def_mut(*id).deps.clear();
        }
        self.state.def_mut(protocol).kind = Some(DefKind::Protocol { methods });
        self.declare_dynamic(protocol, forms);
        Ok(())
    }

    /// Makes the type of a protocol's dynamic values, or remembers why there is none.
    fn declare_dynamic(&mut self, protocol: DefId, forms: &[Form]) {
        let old = self.state.dynamics.get(&protocol).cloned();
        if let Some((span, reason)) = forms.iter().find_map(not_dynamic) {
            if let Some(Dynamic::Type(_, maker)) = old {
                // Nothing new can call it.
                self.state.def_mut(maker).deps.clear();
            }
            self.state.dynamics.insert(protocol, Dynamic::Unable(span, reason));
            return;
        }
        let (id, maker) = match old {
            Some(Dynamic::Type(id, maker)) => (id, maker),
            _ => {
                let def = self.state.def(protocol);
                let (name, form) = (def.name.clone(), (*def.form).clone());
                let def = Def {
                    deps: [protocol].into(),
                    part: Some(Part::Dynamic(protocol)),
                    ..Def::new(&def.namespace, &name, def.span, form, Class::Type)
                };
                self.state.defs.push(def.into());
                let id = DefId(self.state.defs.len() as u32 - 1);
                let maker = self.maker(protocol);
                self.state.defs.push(maker.into());
                (id, DefId(id.0 + 1))
            }
        };
        self.state.dynamics.insert(protocol, Dynamic::Type(id, maker));
        self.renew_dynamic(id);
    }

    /// `(defn f [x] (dyn Protocol x))`, with names that can't be written in source.
    fn maker(&self, protocol: DefId) -> Def {
        let def = self.state.def(protocol);
        let make = |kind| Form::new(kind, def.span);
        let symbol = |name: &str| make(Kind::Symbol(Symbol::plain(name)));
        let core = |name: &str| {
            make(Kind::Symbol(Symbol { namespace: Some(CORE.into()), name: name.into() }))
        };
        let (name, value) = (format!("(dyn {})", def.name), symbol("(value)"));
        let body = vec![core("dyn"), symbol(&def.name), value.clone()];
        let params = make(Kind::Vector(vec![value]));
        let form = vec![symbol("defn"), symbol(&name), params, make(Kind::List(body))];
        Def {
            param_spans: vec![def.span],
            part: Some(Part::Maker(protocol)),
            ..Def::new(&def.namespace, &name, def.span, make(Kind::List(form)), Class::Function)
        }
    }

    /// Gives dynamic values a new type, whose functions `define_protocols` adds.
    pub(crate) fn renew_dynamic(&mut self, id: DefId) {
        let new = TypeDef {
            name: self.state.def(id).name.clone(),
            def: id,
            params: 0,
            is_owned: false,
            resource: None,
            exported: None,
            is_flags: false,
            kind: TypeKind::Record(Vec::new()),
        };
        self.state.def_mut(id).kind = Some(DefKind::Type(TypeId(self.state.types.len() as u32)));
        self.state.types.push(Arc::new(new));
    }

    /// Implements protocols for their own dynamic values. Returns the methods and what makes
    /// such values, which must then be compiled.
    pub(crate) fn implement_dynamics(&mut self, protocols: &[DefId]) -> Result<Vec<DefId>> {
        let mut all = Vec::new();
        for protocol in protocols {
            let Some(Dynamic::Type(_, maker)) = self.state.dynamics.get(protocol) else {
                continue;
            };
            all.push(*maker);
            let def = self.state.def(*protocol);
            let (ns, name, span) = (def.namespace.clone(), def.name.clone(), def.span);
            let make = |kind| Form::new(kind, span);
            let symbol = |name: &str| make(Kind::Symbol(Symbol::plain(name)));
            let mut form = vec![symbol("extend"), symbol(&name), symbol(&name)];
            for (method, id) in self.state.protocol_methods(*protocol).unwrap() {
                // These names can't be written in source.
                let params: Vec<_> =
                    (0..self.state.arity(*id)).map(|i| symbol(&format!("({i})"))).collect();
                let field = make(Kind::Keyword(Symbol::plain(&field_name(method))));
                let mut call = vec![make(Kind::List(vec![field, params[0].clone()]))];
                call.extend(params[1..].iter().cloned());
                let params = make(Kind::Vector(params));
                form.push(make(Kind::List(vec![symbol(method), params, make(Kind::List(call))])));
            }
            let scope = Scope { ns: &ns, expanded: false };
            all.extend(self.extend(scope, &make(Kind::List(form)), true).map_err(one)?.methods);
            self.unit.extended = None;
        }
        Ok(all)
    }

    /// Reads the types of the methods of declared protocols. Returns whether any changed. If
    /// nothing else was compiled since a protocol was declared again, `may_keep` lets the type
    /// of its dynamic values stay the same.
    pub(crate) fn define_protocols(&mut self, ids: &[DefId], may_keep: bool) -> Result<bool> {
        let (mut diagnostics, mut changed) = (Vec::new(), false);
        for protocol in ids {
            let methods = self.state.protocol_methods(*protocol).unwrap().clone();
            let mut all_deps = BTreeSet::new();
            let mut read = |this: &Self| {
                let all =
                    methods.values().map(|id| this.method_type(*protocol, *id, &mut all_deps));
                let mut found = Vec::new();
                for method in all {
                    match method {
                        Ok(method) => found.push(method),
                        Err(diagnostic) => diagnostics.push(diagnostic),
                    }
                }
                found
            };
            let mut found = read(self);
            if found.len() < methods.len() {
                continue;
            }
            if let Some(Dynamic::Type(id, _)) = self.state.dynamics.get(protocol) {
                let id = *id;
                let fields = methods.keys().zip(&found).map(|(name, (generic, declared, ret))| {
                    let Signature { params, ret: result, suspension } = &generic.signature;
                    let parts = params[1..].iter().chain([result, suspension]).cloned();
                    let params = declared[1..].iter().map(Declared::param).collect();
                    let modes = Modes::function(params, ret.clone());
                    let ty = Type::new(Con::Fn, parts);
                    Field {
                        name: field_name(name),
                        ty,
                        modes,
                        span: self.state.def(*protocol).span,
                    }
                });
                let kind = TypeKind::Record(fields.collect());
                let ty = self.state.type_of_def(id).named().unwrap().id;
                Arc::make_mut(&mut self.state.types[ty.0 as usize]).kind = kind;
                if may_keep && self.keep_same_type(id) {
                    // They can mention this type.
                    found = read(self);
                } else {
                    changed = true;
                }
            }
            for (id, (generic, declared, ret_modes)) in methods.values().zip(found) {
                let what = |all: &[Declared]| {
                    let mark = |one: &Declared| one.mark.map(|(mark, _)| mark);
                    all.iter().map(|one| (mark(one), one.modes.clone())).collect::<Vec<_>>()
                };
                let kind = &mut self.state.def_mut(*id).kind;
                changed |= match kind {
                    Some(DefKind::Method {
                        generic: old, declared: was, ret_modes: ret, ..
                    }) => *old != generic || what(was) != what(&declared) || *ret != ret_modes,
                    _ => true,
                };
                let (declared, protocol) = (declared.into(), *protocol);
                *kind = Some(DefKind::Method { generic, declared, ret_modes, protocol });
            }
            self.state.def_mut(*protocol).deps = all_deps;
        }
        if diagnostics.is_empty() { Ok(changed) } else { Err(diagnostics) }
    }

    fn method_type(
        &self,
        protocol: DefId,
        id: DefId,
        deps: &mut BTreeSet<DefId>,
    ) -> std::result::Result<(Generic, Vec<Declared>, Modes), Diagnostic> {
        let def = self.state.def(id);
        let MethodSyntax { name, span, params } = method_syntax(&def.form)?;
        let mut vars = method_vars(span);
        let mut parse = |form: &Form| parse_type(&self.state, def.scope(), form, deps, &mut vars);
        let Kind::Vector(forms) = &params.kind else { unreachable!() };
        let (mut types, mut declared) = (Vec::new(), Vec::new());
        for (index, form) in forms.iter().enumerate() {
            let Some(name) = form.name().filter(|name| *name != "&") else {
                return Err(Diagnostic::at(form.span, "expected a parameter's name", ""));
            };
            if SPECIAL.contains(&name) {
                return Err(reserved(name, form.span));
            }
            let mark = mark(form)?.filter(|(mark, _)| *mark != Mark::TakeOwned);
            let modes = annotation_form(form)?.map(Modes::read).unwrap_or_default();
            declared.push(Declared { mark, modes: Some(modes) });
            types.push(match (index, annotation_form(form)?) {
                (0, None) => Type::Var(0),
                (0, Some(ty)) => {
                    let message = "the first parameter has the type that implements the protocol";
                    return Err(Diagnostic::at(ty.span, message, "remove this"));
                }
                (_, Some(ty)) => parse(ty)?,
                (_, None) => {
                    let message = format!("the parameter `{name}` needs a type");
                    return Err(Diagnostic::at(form.span, message, "").note(format!(
                        "such as `^s64 {name}`, or `^Self {name}` for the implementing type"
                    )));
                }
            });
        }
        if types.is_empty() {
            let message = format!("`{name}` needs a parameter for the implementing type");
            return Err(Diagnostic::at(params.span, message, "such as `[self]`"));
        }
        let Some(result) = annotation_form(params)? else {
            return Err(Diagnostic::at(params.span, format!("`{name}` needs a result type"), "")
                .note(format!("such as `({name} ^string {params})`")));
        };
        no_mark(params)?;
        no_mark(result)?;
        let suspends = suspending_result(result);
        let ret = parse(suspends.unwrap_or(result))?;
        let ret_modes = Modes::read(suspends.unwrap_or(result));
        let signature = Signature::new(types, ret, suspends.is_some());
        let name = ProtocolName { id: protocol, name: self.state.def(protocol).name.clone() };
        let need = Need { protocol: Arc::new(name), ty: Type::Var(0), why: Vec::new() };
        let vars = vec![Limits::default(); vars.len()];
        Ok((Generic { vars, signature, needs: vec![need] }, declared, ret_modes))
    }

    /// Records an implementation, whose methods must then be compiled.
    pub(crate) fn extend(
        &mut self,
        scope: Scope,
        form: &Form,
        redefine: bool,
    ) -> std::result::Result<Extended, Diagnostic> {
        let ns = scope.ns;
        let [_, protocol_form, type_form, method_forms @ ..] = form.list().unwrap() else {
            let example = "such as `(extend Show Item (show [self] ...))`";
            let message = "`extend` needs a protocol, a type and methods";
            return Err(Diagnostic::at(form.span, message, example));
        };
        let Some(symbol) = protocol_form.symbol() else {
            let label = format!("this is {}", protocol_form.describe());
            return Err(Diagnostic::at(protocol_form.span, "expected a protocol", label));
        };
        let Some(protocol) = self.state.lookup(scope, symbol, protocol_form.span)? else {
            let message = format!("unknown protocol `{symbol}`");
            return Err(Diagnostic::at(protocol_form.span, message, ""));
        };
        let def = self.state.def(protocol);
        let Some(declared) = self.state.protocol_methods(protocol).cloned() else {
            return Err(Diagnostic::at(
                protocol_form.span,
                format!("`{symbol}` isn't a protocol"),
                "",
            )
            .label(def.span, "defined here"));
        };
        let protocol_name = def.name.clone();
        let mut vars = Vec::new();
        let ty = parse_type(&self.state, scope, type_form, &mut BTreeSet::new(), &mut vars)?;
        let head = self.implementing(&ty, type_form)?;
        let home = &def.namespace;
        let type_home = match &head {
            Head::Named(id) => Some(&self.state.def(*id).namespace),
            _ => None,
        };
        if home != ns && type_home.is_none_or(|home| home != ns) {
            let message = format!("`{protocol_name}` can't be implemented for `{ty}` here");
            let mut places = format!("`{home}`, where `{protocol_name}` is");
            // Nothing can be added to the namespace of a WIT interface.
            if let Some(home) = type_home.filter(|home| !home.contains(':')) {
                places += &format!(", or in `{home}`, where the type is");
            }
            return Err(Diagnostic::at(type_form.span, message, "")
                .note(format!("write this in {places}"))
                .note("this way, there is at most one implementation"));
        }
        let old = self.state.implementations.get(&(protocol, head.clone()));
        if let Some(old) = old.filter(|old| !redefine || old.namespace != ns) {
            let message = format!("`{ty}` already implements `{protocol_name}`");
            return Err(
                Diagnostic::at(type_form.span, message, "").label(old.span, "implemented here")
            );
        }
        let is_new = self.state.implementation(protocol, &ty).is_none();
        let old = old.map(|old| old.methods.clone()).unwrap_or_default();
        let shown = ty.to_string();
        let mut methods = BTreeMap::new();
        for form in method_forms {
            let plain = self.plain_method(scope, form, &declared);
            let form = plain.as_ref().unwrap_or(form);
            let items = form.list().unwrap_or(&[]);
            let Some((name_form, rest)) = items.split_first() else {
                let example = "such as `(show [self] ...)`";
                return Err(Diagnostic::at(form.span, "expected a method", example));
            };
            let name = match name_form.name() {
                Some(name) if declared.contains_key(name) => name,
                _ => {
                    let message = format!("`{protocol_name}` has no method `{name_form}`");
                    let names: Vec<_> = declared.keys().map(|name| format!("`{name}`")).collect();
                    return Err(Diagnostic::at(name_form.span, message, "")
                        .label(self.state.def(protocol).span, "defined here")
                        .note(format!("its methods are {}", names.join(", "))));
                }
            };
            if methods.contains_key(name) {
                let message = format!("duplicate method `{name}`");
                return Err(Diagnostic::at(name_form.span, message, ""));
            }
            self.state.note_def(name_form.span, name, declared[name]);
            let syntax = fn_syntax(form.span, rest)?;
            let Kind::Vector(params) = &syntax.params.kind else { unreachable!() };
            let expected = self.state.arity(declared[name]);
            if params.len() != expected {
                let message = format!(
                    "`{name}` has {expected} {} in `{protocol_name}`, found {}",
                    if expected == 1 { "parameter" } else { "parameters" },
                    params.len()
                );
                return Err(Diagnostic::at(syntax.params.span, message, "")
                    .label(self.state.def(declared[name]).span, "declared here"));
            }
            let reused = old.get(name).copied();
            let id = reused.unwrap_or(DefId(self.state.defs.len() as u32));
            let title = format!("{name} for {shown}");
            let def = Def {
                param_spans: params.iter().map(|param| param.span).collect(),
                kind: reused.and_then(|id| self.state.def(id).kind.clone()),
                part: Some(Part::Implementation(protocol, Arc::new(type_form.clone()))),
                expanded: scope.expanded,
                ..Def::new(ns, &title, name_form.span, form.clone(), Class::Function)
            };
            match reused {
                Some(id) => *self.state.def_mut(id) = def,
                None => self.state.defs.push(def.into()),
            }
            methods.insert(name.to_owned(), id);
        }
        let lacking: Vec<_> = (declared.keys().filter(|name| !methods.contains_key(*name)))
            .map(|name| format!("`{name}`"))
            .collect();
        if !lacking.is_empty() {
            let message = format!("this implementation lacks {}", lacking.join(", "));
            return Err(Diagnostic::at(form.span, message, "")
                .label(self.state.def(protocol).span, "declared here"));
        }
        for id in old.values().filter(|id| !methods.values().any(|new| new == *id)) {
            // Nothing can call it anymore.
            self.state.def_mut(*id).deps.clear();
        }
        let ids = methods.values().copied().collect();
        let params = vars.len();
        let span = type_form.span;
        let exact = (is_concrete(&ty) && matches!(&ty, Type::Con(_, parts) if !parts.is_empty()))
            .then_some(ty);
        let new = Implementation { namespace: ns.to_owned(), span, params, exact, methods };
        self.state.implementations.insert((protocol, head), new);
        self.unit.extended = Some(format!("{protocol_name} for {shown}"));
        Ok(Extended { methods: ids, is_new, protocol })
    }

    /// Removes the implementations that were in the definition of a type and aren't in the new
    /// one. Gives the methods of their protocols, whose uses may be for this type.
    pub(crate) fn leave_out(&mut self, scope: Scope, form: &Form) -> Vec<DefId> {
        let name = form.list().and_then(|items| items.get(1)?.name());
        let namespace = self.state.namespaces.get(scope.ns);
        let Some(id) = name.and_then(|name| namespace?.defs.get(name).copied()) else {
            return Vec::new();
        };
        let old = self.state.def(id).form.clone();
        if self.state.def(id).class != Class::Type || implementations(&old).next().is_none() {
            return Vec::new();
        }
        let find = |parts: &[Form]| {
            let protocol = &parts[0];
            self.state.lookup(scope, protocol.symbol()?, protocol.span).ok()?
        };
        let kept: Vec<_> = implementations(form).filter_map(find).collect();
        // One that `extend` has replaced since isn't from the definition.
        let is_own = |span: Span| {
            let all = old.span;
            span.file == all.file && all.start <= span.start && span.end <= all.end
        };
        let gone = self.state.implementations.iter().filter(|((protocol, head), found)| {
            *head == Head::Named(id) && is_own(found.span) && !kept.contains(protocol)
        });
        let gone: Vec<_> = gone.map(|(key, _)| key.clone()).collect();
        let mut changed = Vec::new();
        for key in gone {
            let old = self.state.implementations.remove(&key).expect("it was found");
            for method in old.methods.into_values() {
                // Nothing new can call it.
                self.state.def_mut(method).deps.clear();
            }
            changed.extend(self.methods(key.0).into_values());
        }
        changed
    }

    /// Names a method of an implementation without its namespace, if it has one. Syntax
    /// quote adds it.
    fn plain_method(
        &self,
        scope: Scope,
        form: &Form,
        declared: &BTreeMap<String, DefId>,
    ) -> Option<Form> {
        let name = form.list()?.first()?;
        let symbol = name.symbol().filter(|symbol| symbol.namespace.is_some())?;
        let found = self.state.lookup(scope, symbol, name.span).ok()??;
        if declared.get(&*symbol.name) != Some(&found) {
            return None;
        }
        let mut form = form.clone();
        let Kind::List(items) = &mut form.kind else { unreachable!() };
        items[0].kind = Kind::Symbol(Symbol::plain(&symbol.name));
        Some(form)
    }

    /// Checks that a protocol can be implemented for a type.
    fn implementing(&self, ty: &Type, form: &Form) -> std::result::Result<Head, Diagnostic> {
        let error = |message: &str| Diagnostic::at(form.span, message, "");
        let parts = match ty {
            Type::Var(_) => {
                return Err(error("a protocol can't be implemented for every type at once"));
            }
            Type::Con(Con::Fn, _) => {
                return Err(error("a protocol can't be implemented for functions"));
            }
            Type::Prim(_) => &[][..],
            Type::Con(_, parts) => parts,
        };
        let is_plain = (parts.iter().enumerate()).all(|(i, part)| *part == Type::Var(i as u32));
        if !is_plain && !(self.state.is_library_file(form.span) && is_concrete(ty)) {
            let vars = (0..parts.len() as u32).map(Type::Var);
            let Type::Con(con, _) = ty else { unreachable!() };
            let general = Type::new(con.clone(), vars);
            return Err(error("an implementation is for all arguments of a type")
                .note(format!("write `{general}`")));
        }
        Ok(self.state.type_head(ty).expect("a type that is named is current"))
    }

    /// The type of a method of an implementation, which the protocol decides, unless one
    /// of them no longer fits the other.
    fn implementation_type(&self, id: DefId) -> Option<Generic> {
        let def = self.state.def(id);
        let Some(Part::Implementation(protocol, type_form)) = &def.part else { return None };
        let (mut deps, mut vars) = (BTreeSet::new(), Vec::new());
        let any = &mut vars;
        let ty = parse_type(&self.state, def.scope(), type_form, &mut deps, any).ok()?;
        self.implementing(&ty, type_form).ok()?;
        let name = def.form.list()?.first()?.name()?;
        let method = self.state.generic(*self.state.protocol_methods(*protocol)?.get(name)?)?;
        let total = vars.len() + method.vars.len() - 1;
        let own = (vars.len()..total).map(|index| Type::Var(index as u32));
        let args: Vec<_> = [ty].into_iter().chain(own).collect();
        let vars = vec![Limits::default(); total];
        Some(Generic { vars, signature: method.specialize(&args), needs: Vec::new() })
    }

    /// Gives a method of an implementation the type that its callers expect, though its
    /// code doesn't fit that.
    pub(crate) fn retype_broken(&mut self, id: DefId) {
        let Some(generic) = self.implementation_type(id) else { return };
        if self.state.def(id).kind.is_some() && *self.state.signature(id) == generic.signature {
            return;
        }
        if generic.vars.is_empty() {
            self.install(id, Output::broken(generic.signature));
        } else {
            self.install_generic(id, generic, Arc::new(Vec::new()), 0);
        }
    }

    /// Resolves a method of an implementation, whose type the protocol decides.
    pub(crate) fn resolve_implementation(
        &self,
        id: DefId,
        protocol: DefId,
        type_form: &Form,
    ) -> Result<Input> {
        let def = self.state.def(id);
        let protocol_def = self.state.def(protocol);
        let mut deps = BTreeSet::from([protocol]);
        let mut vars = Vec::new();
        let any = &mut vars;
        let ty = parse_type(&self.state, def.scope(), type_form, &mut deps, any).map_err(one)?;
        self.implementing(&ty, type_form).map_err(one)?;
        let params = vars.len();
        let [name_form, rest @ ..] = def.form.list().unwrap() else { unreachable!() };
        let name = name_form.name().unwrap();
        let methods = self.state.protocol_methods(protocol);
        let Some(method) = methods.and_then(|methods| methods.get(name)) else {
            let message = format!("`{}` has no method `{name}`", protocol_def.name);
            return Err(one(Diagnostic::at(name_form.span, message, "")));
        };
        let syntax = fn_syntax(def.form.span, rest).map_err(one)?;
        let generic = self.state.generic(*method).expect("protocols are defined first");
        if generic.signature.params.len() != def.param_spans.len() {
            let message = format!("`{name}` has other parameters in `{}`", protocol_def.name);
            return Err(one(Diagnostic::at(syntax.params.span, message, "")
                .label(self.state.def(*method).span, "declared here")));
        }
        // The method's own variables follow those of the type.
        let mut args = vec![ty];
        for (known, _) in self.method_var_names(*method) {
            let mut known = known;
            while vars.iter().any(|(other, _)| *other == known) {
                // This can't be written, so it hides nothing.
                known.push('\'');
            }
            args.push(Type::Var(vars.len() as u32));
            vars.push((known, name_form.span));
        }
        let total = vars.len();
        let expected = generic.specialize(&args);
        let resolver = Resolver::new(&self.state, def.scope(), self.expander());
        let mut body = resolver.implementation(&def.name, &syntax, vars)?;
        body.deps.extend(deps);
        self.apply_method(*method, &mut body).map_err(one)?;
        Ok(Input {
            id: Some(id),
            name: def.name.clone(),
            body,
            expected: Some((expected, format!("the protocol `{}`", protocol_def.name))),
            concrete: total == 0,
            implementation: Some(params),
        })
    }

    /// Gives an implementation what the protocol's method says about its parameters.
    fn apply_method(&self, method: DefId, body: &mut Body) -> std::result::Result<(), Diagnostic> {
        let Some(DefKind::Method { declared, ret_modes, .. }) = &self.state.def(method).kind else {
            unreachable!("protocols are defined first")
        };
        for (param, declared) in body.functions[0].params.iter().zip(&**declared) {
            let local = &body.locals[param.0 as usize];
            if let (Some((Mark::Borrow, borrowed)), Some((Mark::Take, taken))) =
                (declared.mark, local.mark)
            {
                let message = format!("the protocol says that `{}` is only borrowed", local.name);
                return Err(
                    Diagnostic::at(taken, message, "remove this").label(borrowed, "declared here")
                );
            }
        }
        body.method = Some((declared.clone(), ret_modes.clone()));
        Ok(())
    }

    /// The type variables of a method besides the implementing type.
    fn method_var_names(&self, method: DefId) -> Vec<(String, Span)> {
        let def = self.state.def(method);
        let MethodSyntax { span, params, .. } = method_syntax(&def.form).expect("checked before");
        let mut vars = method_vars(span);
        let Kind::Vector(forms) = &params.kind else { unreachable!() };
        for form in forms.iter().chain([params]) {
            if let Ok(Some(ty)) = annotation_form(form) {
                let ty = suspending_result(ty).unwrap_or(ty);
                let any = &mut vars;
                let _ = parse_type(&self.state, def.scope(), ty, &mut BTreeSet::new(), any);
            }
        }
        vars.split_off(1)
    }

    /// Finds out what the types of new generic functions must implement, and whether all
    /// other types that must implement something do. `closed` has the requirements on
    /// types without variables. Returns the definitions with errors.
    pub(crate) fn solve_needs(
        &mut self,
        ids: &[DefId],
        closed: &[(Vec<DefId>, Vec<Need>)],
    ) -> Vec<(Vec<DefId>, Diagnostic)> {
        let mut open: HashMap<DefId, Vec<Need>> = HashMap::new();
        for id in ids {
            if let Some(DefKind::Generic { generic, .. }) = &mut self.state.def_mut(*id).kind {
                open.insert(*id, std::mem::take(&mut generic.needs));
            }
        }
        let mut order: Vec<_> = open.keys().copied().collect();
        order.sort();
        // What implementations need can depend on each other. Start from nothing, and add
        // what follows until that is all.
        let mut errors: BTreeMap<DefId, Diagnostic> = BTreeMap::new();
        loop {
            let mut changed = false;
            errors.clear();
            for id in &order {
                let mut reduced = Reduced::default();
                for need in &open[id] {
                    if let Err(diagnostic) = self.state.reduce(need, &[], &mut reduced) {
                        errors.entry(*id).or_insert(diagnostic);
                    }
                }
                let var = |need: &Need| match need.ty {
                    Type::Var(index) => (index, need.protocol.id),
                    _ => unreachable!("only variables are left"),
                };
                reduced.needs.sort_by_key(var);
                let Some(DefKind::Generic { generic, .. }) = &mut self.state.def_mut(*id).kind
                else {
                    unreachable!()
                };
                for (index, vars) in reduced.compared.iter().enumerate() {
                    for var in vars {
                        let limits = &mut generic.vars[*var as usize];
                        let (known, _) = limits.abilities().into_iter().nth(index).unwrap();
                        changed |= !std::mem::replace(known, true);
                    }
                }
                changed |= generic.needs != reduced.needs;
                generic.needs = reduced.needs;
            }
            if !changed {
                break;
            }
        }
        for id in &order {
            if let Some(diagnostic) = self.limited_method(*id) {
                errors.entry(*id).or_insert(diagnostic);
            }
        }
        let mut all: Vec<_> = errors.into_iter().map(|(id, error)| (vec![id], error)).collect();
        for (group, needs) in closed {
            all.extend(self.check_needs(needs).into_iter().map(|error| (group.clone(), error)));
        }
        all
    }

    /// Checks requirements on types without variables.
    pub(crate) fn check_needs(&self, needs: &[Need]) -> Vec<Diagnostic> {
        let mut reduced = Reduced::default();
        needs.iter().filter_map(|need| self.state.reduce(need, &[], &mut reduced).err()).collect()
    }

    /// Reports an implementation that needs more of a method's own type variables than
    /// the protocol says.
    fn limited_method(&self, id: DefId) -> Option<Diagnostic> {
        let def = self.state.def(id);
        let Some(Part::Implementation(..)) = &def.part else { return None };
        let Some(DefKind::Generic { generic, group, index }) = &def.kind else { return None };
        let input = group.get(*index)?;
        let params = input.implementation?;
        for (index, limits) in generic.vars.iter().enumerate().skip(params) {
            let need = generic.needs.iter().find(|need| need.ty == Type::Var(index as u32));
            let what = match need {
                Some(need) => format!("implements `{}`", need.protocol.name),
                None if limits.order => "works with `<`".to_owned(),
                None if limits.equality => "works with `=`".to_owned(),
                None if limits.readable => "works with `read-string`".to_owned(),
                None => continue,
            };
            let (name, span) = &input.body.vars[index];
            let name = name.trim_end_matches('\'');
            let message = format!("this needs a type `{name}` that {what}");
            let mut diagnostic = Diagnostic::at(*span, message, "")
                .note("the protocol lets callers choose any type");
            for (span, text) in need.iter().flat_map(|need| &need.why) {
                diagnostic = diagnostic.label(*span, text.clone());
            }
            return Some(diagnostic);
        }
        None
    }
}

/// The name of the function for a method in a dynamic value. No program can write it.
fn field_name(method: &str) -> String {
    format!("({method})")
}

/// Why a protocol with a method has no dynamic values, if that is so: calls need types that
/// aren't known.
fn not_dynamic(form: &Form) -> Option<(Span, String)> {
    let MethodSyntax { name, span, params } = method_syntax(form).ok()?;
    let Kind::Vector(forms) = &params.kind else { unreachable!() };
    for form in forms.iter().skip(1).chain([params]) {
        let Ok(Some(ty)) = annotation_form(form) else { continue };
        if mentions_self(ty) {
            let place = match std::ptr::eq(form, params) {
                true => "returns a `Self`".to_owned(),
                false => format!("needs another `Self`, `{}`", form.name().unwrap_or("_")),
            };
            return Some((span, format!("`{name}` {place}")));
        }
        let mut vars = Vec::new();
        type_variables(ty, &mut vars);
        if let Some((var, _)) = vars.first() {
            return Some((span, format!("`{name}` works with any type `{var}`")));
        }
    }
    None
}

fn mentions_self(form: &Form) -> bool {
    match &form.kind {
        Kind::List(parts) | Kind::Vector(parts) => parts.iter().any(mentions_self),
        _ => form.name() == Some(crate::resolve::SELF),
    }
}

/// The variables that a method's types start with.
fn method_vars(span: Span) -> Vec<(String, Span)> {
    vec![(crate::resolve::SELF.to_owned(), span)]
}
