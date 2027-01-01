//! Macros: how they are defined, and how their uses are replaced.
//!
//! A macro is compiled as a function from an array of its arguments. The resolver expands
//! a use when it reaches it, because only then is it known whether a local name hides the
//! macro. Forms that define something are expanded before that.

use crate::DefId;
use crate::compiler::{Compiler, Result, head, is_definition, one};
use crate::ir::Code;
use crate::library::{CORE, SYNTAX};
use crate::resolve::{Resolver, arity_error};
use crate::state::{Class, DefKind, MacroParams, State};
use abel_syntax::{Diagnostic, Form, Kind, Sources, Span, Symbol};
use std::cell::Cell;
use std::collections::{BTreeSet, HashSet};
use std::sync::Arc;

/// Runs macros. `abel-session` has the implementation.
pub trait Macros {
    /// Calls a macro. Parts of the result that aren't in the source of the call get the
    /// span of the call.
    fn expand(
        &self,
        state: &State,
        sources: &Sources,
        id: DefId,
        call: Span,
        args: &[Form],
    ) -> std::result::Result<Form, Failure>;
}

/// Why a macro gave no form.
#[derive(Debug)]
pub struct Failure {
    pub diagnostic: Diagnostic,
    /// It was stopped, so expanding more is likely to take as long.
    pub stopped: bool,
}

impl From<Diagnostic> for Failure {
    fn from(diagnostic: Diagnostic) -> Self {
        Self { diagnostic, stopped: false }
    }
}

/// For compilers that never need macros.
pub struct NoMacros;

impl Macros for NoMacros {
    fn expand(
        &self,
        _: &State,
        _: &Sources,
        _: DefId,
        call: Span,
        _: &[Form],
    ) -> std::result::Result<Form, Failure> {
        Err(Diagnostic::at(call, "macros can't run here", "").into())
    }
}

/// What expanding needs besides definitions.
#[derive(Clone, Copy)]
pub(crate) struct Expander<'a> {
    pub macros: &'a dyn Macros,
    pub sources: &'a Sources,
    /// Definitions that must be compiled again before they can run.
    pub stale: &'a BTreeSet<DefId>,
    /// How many expansions there were, to make names unique.
    pub count: &'a Cell<u32>,
}

/// Where a macro was used, and its name.
pub(crate) type Expansion = (Span, String);

/// How many times the result of a macro can be another macro's use.
const MAX_REPEATED: usize = 1000;

impl Expander<'_> {
    /// Replaces a use of a macro.
    pub fn expand(
        &self,
        state: &State,
        id: DefId,
        form: &Form,
    ) -> std::result::Result<Form, Failure> {
        let args = &form.list().unwrap()[1..];
        let def = state.def(id);
        let name = &def.name;
        let MacroParams { required, has_rest } = def.macro_params.unwrap();
        if args.len() < required || args.len() > required && !has_rest {
            let diagnostic = match has_rest {
                false => arity_error(form.span, name, required, args.len()),
                true => {
                    let message = format!(
                        "`{name}` needs at least {}, found {}",
                        crate::resolve::count(required, "argument"),
                        args.len()
                    );
                    Diagnostic::at(form.span, message, "")
                }
            };
            return Err(diagnostic.label(def.span, "defined here").into());
        }
        if def.kind.is_none() {
            let message = format!("the macro `{name}` can't be used in the file that defines it");
            return Err(Diagnostic::at(form.span, message, "")
                .label(def.span, "defined here")
                .note("macros run while a file is compiled, so they must be compiled before it")
                .note("move it to a namespace that this one requires")
                .into());
        }
        if let Some(import) = state.reachable(id).find(|id| state.import(*id).is_some()) {
            // It can start to use one after it was defined.
            let message = format!("the macro `{name}` can't use an import");
            let note = format!("it calls `{}`", state.def(import).name);
            return Err(Diagnostic::at(form.span, message, "").note(note).into());
        }
        if let Some(broken) = state.reachable(id).find(|id| state.def(*id).broken.is_some()) {
            let broken = state.def(broken);
            let message = format!("the macro `{name}` can't run");
            let label = format!("`{}` no longer type-checks", broken.name);
            return Err(Diagnostic::at(form.span, message, "").label(broken.span, label).into());
        }
        let is_stale = |id: &DefId| {
            self.stale.contains(&state.def(*id).instance.as_ref().map_or(*id, |i| i.generic))
        };
        if state.reachable(id).any(|id| is_stale(&id)) {
            let message = format!("the macro `{name}` depends on code that uses it");
            return Err(Diagnostic::at(form.span, message, "")
                .label(def.span, "defined here")
                .into());
        }
        if let Some(span) = args.iter().find_map(too_large) {
            let message = "this integer is too large for any type";
            return Err(Diagnostic::at(span, message, "").into());
        }
        let expanded = self.macros.expand(state, self.sources, id, form.span, args)?;
        self.count.set(self.count.get() + 1);
        state.watch.expansion(form.span);
        Ok(with_unique_names(expanded, self.count.get()))
    }
}

/// Finds an integer that `Syntax` can't hold.
fn too_large(form: &Form) -> Option<Span> {
    let here = match &form.kind {
        Kind::Int(value) => {
            let fits = i64::try_from(*value).is_ok() || u64::try_from(*value).is_ok();
            (!fits).then_some(form.span)
        }
        Kind::List(items) | Kind::Vector(items) | Kind::Map(items) | Kind::Set(items) => {
            items.iter().find_map(too_large)
        }
        _ => None,
    };
    here.or_else(|| form.meta.iter().find_map(too_large))
}

/// Finishes the names that syntax quote made from `name#`. They already differ between
/// syntax quotes, and must also differ between expansions of the same one.
fn with_unique_names(mut form: Form, number: u32) -> Form {
    match &mut form.kind {
        Kind::Symbol(Symbol { namespace: None, name }) => {
            if let Some(base) = name.strip_suffix('#').filter(|base| base.contains("__")) {
                *name = format!("{base}_{number}").into();
            }
        }
        Kind::List(items) | Kind::Vector(items) | Kind::Map(items) | Kind::Set(items) => {
            for item in std::mem::take(items) {
                items.push(with_unique_names(item, number));
            }
        }
        _ => {}
    }
    form.meta = form.meta.into_iter().map(|meta| with_unique_names(meta, number)).collect();
    form
}

/// Turns `(defmacro name [a & b] ...)` into the same form with one parameter, the array of
/// all arguments.
pub(crate) fn macro_function(form: &Form) -> std::result::Result<(Form, MacroParams), Diagnostic> {
    let items = form.list().unwrap();
    let is_doc = |form: &&Form| matches!(form.kind, Kind::String(_));
    let at = if items.get(2).filter(is_doc).is_some() { 3 } else { 2 };
    let Some(params) = items.get(at).filter(|params| matches!(params.kind, Kind::Vector(_))) else {
        let span = items.get(at).map_or(form.span, |form| form.span);
        let message = "a macro needs a parameter vector";
        return Err(Diagnostic::at(span, message, "such as `[condition & body]`"));
    };
    if let Some(ty) = params.meta.first() {
        let message = "the result of a macro always has the type `(Result Syntax MacroError)`";
        return Err(Diagnostic::at(ty.span, message, "remove this"));
    }
    if let Some(export) = items[1].meta.first() {
        return Err(Diagnostic::at(export.span, "a macro has no metadata", "remove this")
            .note("it only exists while programs are compiled"));
    }
    let Kind::Vector(names) = &params.kind else { unreachable!() };
    let span = params.span;
    let new = |kind| Form::new(kind, span);
    let symbol = |namespace: Option<&str>, name: &str| {
        let namespace = namespace.map(Into::into);
        new(Kind::Symbol(Symbol { namespace, name: name.into() }))
    };
    let core = |name| symbol(Some(CORE), name);
    let int = |value: usize| new(Kind::Int(value as i128));
    // This name can't be written in source, so it hides nothing.
    let all = symbol(None, "(arguments)");
    let (mut bindings, mut seen) = (Vec::new(), Vec::<&Form>::new());
    let rest = names.iter().position(|name| name.name() == Some("&"));
    let required = rest.unwrap_or(names.len());
    if let Some(rest) = rest
        && names.len() != rest + 2
    {
        return Err(Diagnostic::at(names[rest].span, "`&` needs one name after it", ""));
    }
    for (i, name) in names.iter().filter(|name| name.name() != Some("&")).enumerate() {
        if let Some(first) =
            seen.iter().find(|other| other.kind == name.kind && other.name() != Some("_"))
        {
            let message = format!("duplicate parameter `{name}`");
            return Err(Diagnostic::at(name.span, message, "").label(first.span, "first used here"));
        }
        seen.push(name);
        let value = match i < required {
            true => vec![core("nth"), all.clone(), int(i)],
            false => {
                let end = new(Kind::List(vec![core("count"), all.clone()]));
                vec![core("slice"), all.clone(), int(i), end]
            }
        };
        bindings.extend([name.clone(), new(Kind::List(value))]);
    }
    let ty = |name| symbol(Some(SYNTAX), name);
    let mut all_param = all;
    all_param.meta = vec![new(Kind::List(vec![core("Array"), ty("Syntax")]))];
    let mut params = new(Kind::Vector(vec![all_param]));
    params.meta = vec![new(Kind::List(vec![core("Result"), ty("Syntax"), ty("MacroError")]))];
    let body = [symbol(None, "let"), new(Kind::Vector(bindings))];
    let body = body.into_iter().chain(items[at + 1..].iter().cloned()).collect();
    let mut all: Vec<_> = items[..at].to_vec();
    all.extend([params, Form::new(Kind::List(body), form.span)]);
    let function = Form { kind: Kind::List(all), span: form.span, meta: form.meta.clone() };
    Ok((function, MacroParams { required, has_rest: rest.is_some() }))
}

impl State {
    pub(crate) fn is_macro(&self, id: DefId) -> bool {
        self.def(id).macro_params.is_some()
    }

    /// Everything that running a definition can use, starting with itself.
    pub fn reachable(&self, id: DefId) -> impl Iterator<Item = DefId> {
        let (mut seen, mut open) = (HashSet::from([id]), vec![id]);
        std::iter::from_fn(move || {
            let id = open.pop()?;
            open.extend(self.uses(id).into_iter().filter(|used| seen.insert(*used)));
            Some(id)
        })
    }

    /// The code that running a definition can use. While all of it is the same, so is a
    /// module made from it.
    pub fn reachable_code(&self, id: DefId) -> Vec<Arc<Code>> {
        let code = |id| match &self.def(id).kind {
            Some(DefKind::Function { code, .. } | DefKind::Value { code, .. }) => {
                Some(code.clone())
            }
            _ => None,
        };
        self.reachable(id).filter_map(code).collect()
    }

    /// The macros whose results can depend on any of some definitions.
    fn macros_that_use(&self, ids: &[DefId]) -> Vec<DefId> {
        let origin = |id: DefId| self.def(id).instance.as_ref().map_or(id, |i| i.generic);
        let is_changed = |id: DefId| ids.contains(&origin(id));
        let macros = self.defs().filter(|(_, def)| def.macro_params.is_some());
        macros.map(|(id, _)| id).filter(|id| self.reachable(*id).any(is_changed)).collect()
    }
}

/// Says what a macro must return, for one that returns something else.
pub(crate) fn explain_result(diagnostic: &mut Diagnostic) {
    if diagnostic.message.starts_with("expected `(Result Syntax MacroError)`") {
        diagnostic.notes.push("a macro returns `(ok form)`, or `(err error)` to stop".into());
    }
}

/// Points out that a message is about code the user didn't write.
pub(crate) fn explain_expansion(diagnostic: &mut Diagnostic, expansions: &[Expansion]) {
    let Some(label) = diagnostic.labels.first() else { return };
    // Later expansions are inside earlier ones.
    let Some((_, name)) = expansions.iter().rfind(|(span, _)| *span == label.span) else { return };
    let note = format!("this is in code that the macro `{name}` makes");
    if !diagnostic.notes.contains(&note) {
        diagnostic.notes.push(note);
    }
}

/// A form at the top level, and whether a macro made it.
pub(crate) type TopForm = (Form, bool);

impl Compiler {
    /// Replaces uses of macros at the top level, which may give several forms.
    pub(crate) fn expand_top(&mut self, ns: &str, form: &Form) -> Result<Vec<TopForm>> {
        let mut done = Vec::new();
        let mut open = vec![(form.clone(), false)];
        let mut expansions = 0;
        while let Some((form, expanded)) = open.pop() {
            let name = form.list().and_then(|items| items.first()).filter(|f| f.symbol().is_some());
            // Metadata on an expression is its type, which the resolver handles.
            let found = name.filter(|_| form.meta.is_empty()).and_then(|name| {
                let scope = crate::state::Scope { ns, expanded };
                let id = self.state.lookup_visible(scope, name.symbol()?, name.span).ok()??;
                self.state.is_macro(id).then_some(id)
            });
            if let Some(id) = found {
                let name = self.state.def(id).name.clone();
                expansions += 1;
                if expansions > MAX_REPEATED {
                    return Err(one(endless(form.span, &name)));
                }
                let expanded = self.expander().expand(&self.state, id, &form);
                let expanded = expanded.map_err(|failure| one(failure.diagnostic))?;
                self.expansions.push((form.span, name));
                open.push((expanded, true));
            } else if expanded && head(&form) == Some("do") && self.has_definition(ns, &form) {
                let forms = form.list().unwrap()[1..].iter().rev();
                open.extend(forms.map(|form| (form.clone(), true)));
            } else {
                done.push((form, expanded));
            }
        }
        Ok(done)
    }

    /// Whether a `do` that a macro made holds more than expressions.
    fn has_definition(&self, ns: &str, form: &Form) -> bool {
        form.list().unwrap()[1..].iter().any(|form| {
            let scope = crate::state::Scope { ns, expanded: true };
            let find =
                |name: &Form| self.state.lookup_visible(scope, name.symbol()?, name.span).ok()?;
            let first = form.list().and_then(|items| items.first());
            is_definition(form)
                || matches!(head(form), Some("extend"))
                || head(form) == Some("do") && self.has_definition(ns, form)
                // It may define something too. Only a macro that is used here can tell.
                || first.and_then(find).is_some_and(|id| self.state.is_macro(id))
        })
    }

    pub(crate) fn expander(&self) -> Expander<'_> {
        Expander {
            macros: &*self.macros,
            sources: &self.sources,
            stale: &self.stale,
            count: &self.expansion_count,
        }
    }

    /// Checks that macros use nothing that only exists while a program runs.
    pub(crate) fn check_macros(&self, ids: &[DefId]) -> Vec<Diagnostic> {
        let macros = ids.iter().filter(|id| self.state.is_macro(**id));
        macros.filter_map(|id| self.uses_import(*id, "the macro")).collect()
    }

    /// The macros to compile again after a change, with everything that uses them: those
    /// that can give something else now.
    pub(crate) fn affected_macros(&self, changed: &[DefId]) -> Vec<DefId> {
        self.state.macros_that_use(changed)
    }

    /// Which definitions must be compiled again before the others can be expanded, in steps.
    /// A macro can use code that another macro makes, so each step needs those before it.
    pub(crate) fn before_expansion(&self, ids: &[DefId]) -> Vec<Vec<DefId>> {
        let members: BTreeSet<DefId> = ids.iter().copied().collect();
        let macros: Vec<_> = ids.iter().copied().filter(|id| self.state.is_macro(*id)).collect();
        let needed_by = |id: DefId| {
            let (mut seen, mut open) = (BTreeSet::new(), vec![id]);
            while let Some(id) = open.pop() {
                if seen.insert(id) {
                    let deps = self.state.def(id).deps.iter().copied();
                    open.extend(deps.filter(|dep| members.contains(dep)));
                }
            }
            seen
        };
        let mut left: Vec<_> = macros.into_iter().map(|id| (id, needed_by(id))).collect();
        let (mut steps, mut done) = (Vec::new(), BTreeSet::new());
        loop {
            let is_ready = |id: DefId, needed: &BTreeSet<DefId>| {
                let mut others = needed.iter().filter(|other| self.state.is_macro(**other));
                let mut users = needed.iter().filter(|user| **user != id);
                others.all(|other| *other == id || done.contains(other))
                    && !users.any(|user| self.state.def(*user).deps.contains(&id))
            };
            let (ready, rest): (Vec<_>, _) =
                left.into_iter().partition(|(id, needed)| is_ready(*id, needed));
            left = rest;
            // In a session, redefining something can put macros in a cycle. Those that are
            // left then can't be expanded.
            if ready.is_empty() {
                return steps;
            }
            done.extend(ready.iter().map(|(id, _)| *id));
            let step: BTreeSet<_> = ready.into_iter().flat_map(|(_, needed)| needed).collect();
            let is_function = |id: &DefId| self.state.def(*id).class == Class::Function;
            steps.push(step.into_iter().filter(is_function).collect());
        }
    }
}

pub(crate) fn endless(span: Span, name: &str) -> Diagnostic {
    Diagnostic::at(span, format!("the macro `{name}` expands into itself too many times"), "")
}

impl Resolver<'_> {
    /// Replaces a use of a macro, unless that fails.
    pub(crate) fn expand(&mut self, id: DefId, form: &Form) -> Option<Form> {
        self.deps.insert(id);
        if self.stopped {
            return None;
        }
        match self.expander.expand(self.state, id, form) {
            Ok(expanded) => {
                self.expansions.push((form.span, self.state.def(id).name.clone()));
                Some(expanded)
            }
            Err(Failure { diagnostic, stopped }) => {
                self.stopped = stopped;
                self.diagnostics.push(diagnostic);
                None
            }
        }
    }
}
