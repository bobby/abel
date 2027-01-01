mod definitions;
mod namespaces;
mod syntax;
mod types;

use self::syntax::*;
pub(crate) use self::syntax::{def_name, export_mark, head, implementations, is_definition};
use crate::DefId;
use crate::derive::READ;
use crate::expand::{
    Expansion, Macros, NoMacros, explain_expansion, explain_result, macro_function,
};
use crate::infer::{Inferred, Input, Output, Request, Solved, infer, specialize};
use crate::ir::{self, Code};
use crate::layout::Layouts;
use crate::library::{BUNDLED, CLI, HTTP, LAST, Library, always_visible};
use crate::modes::{Modes, no_mark};
use crate::owned::{Checker, OWNED, has_mark};
use crate::protocol::{Extended, Part, check_methods, method_names};
use crate::resolve::{
    FnSyntax, Resolver, SPECIAL, Vars, annotation_form, fn_syntax, is_type_variable, parse_part,
    qualified_name, reserved, type_variables,
};
use crate::state::{
    Broken, Case, Class, Def, DefKind, Export, Field, Instance, Namespace, Scope, State, TypeDef,
    TypeKind,
};
use crate::types::{Con, Generic, Limits, Prim, Type, TypeId};
use crate::wit::{NoWit, UNIMPLEMENTED, Wit};
use abel_syntax::{Diagnostic, Form, Kind, Sources, Span, Symbol, read_all};
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::sync::Arc;

pub(crate) type Result<T> = std::result::Result<T, Vec<Diagnostic>>;

/// Finds the source of required namespaces.
pub trait Loader {
    /// The name and text of the file that defines a namespace, if there is one.
    fn load(&self, namespace: &str) -> std::result::Result<Option<(String, String)>, String>;

    /// Whether a namespace belongs to another project, whose exports aren't those of this one.
    fn is_dependency(&self, _: &str) -> bool {
        false
    }
}

pub struct NoLoader;

impl Loader for NoLoader {
    fn load(&self, _: &str) -> std::result::Result<Option<(String, String)>, String> {
        Ok(None)
    }
}

/// What one evaluation changed, in the order it must take effect.
#[derive(Default)]
pub struct Unit {
    /// What a definition that was evaluated defines.
    pub defined: Option<DefId>,
    /// The protocol and the type of an implementation that was evaluated.
    pub extended: Option<String>,
    /// Functions with new code.
    pub functions: Vec<DefId>,
    /// The modules that were compiled with the library whose functions it uses for the first time.
    pub modules: BTreeSet<u32>,
    /// Values to initialize.
    pub values: Vec<DefId>,
    /// An expression to evaluate, as a function with no parameters.
    pub entry: Option<(Type, Arc<Code>)>,
    /// What is known about functions in its value.
    pub entry_modes: Modes,
    /// The definition that holds the value of such an expression instead, if it is kept.
    pub last: Option<DefId>,
    /// Functions that no longer type-check.
    pub broken: Vec<DefId>,
    /// What may be a mistake in the definitions.
    pub warnings: Vec<Diagnostic>,
    /// Globals whose values were replaced, with the types of those values.
    pub replaced: Vec<(u32, Type)>,
}

/// The definitions and current namespace at some time.
pub struct Saved {
    state: State,
    namespace: String,
}

pub struct Compiler {
    pub sources: Sources,
    pub(crate) state: State,
    /// The namespace that evaluated forms belong to.
    pub(crate) namespace: String,
    /// Whether `*1` names the value of the last expression.
    pub keep_last: bool,
    /// Whether a form is evaluated, and not a file or what it requires.
    at_prompt: bool,
    pub(crate) loader: Box<dyn Loader>,
    pub(crate) wit: Box<dyn Wit>,
    pub(crate) unit: Unit,
    /// Namespaces being loaded, with where each was required.
    loading: Vec<(String, Option<Span>)>,
    pub(crate) slots: u32,
    pub(crate) globals: u32,
    pub(crate) order: u32,
    /// Specialized functions that must be compiled.
    unfinished: Vec<DefId>,
    /// Code whose owned values haven't been checked.
    unchecked: BTreeSet<DefId>,
    /// Whether definitions in a file can replace those that are there.
    reloading: bool,
    /// Whether everything that uses what changed is being compiled again.
    rechecking: bool,
    /// The types that names stood for before the current change.
    previous: HashMap<DefId, TypeId>,
    /// Runs macros.
    pub macros: Box<dyn Macros>,
    /// Where the current change uses macros.
    pub(crate) expansions: Vec<Expansion>,
    pub(crate) expansion_count: Cell<u32>,
    /// The interfaces that are being defined, and those that each needs.
    pub(crate) describing: Vec<String>,
    /// Which of the modules that `Precompiled` has contain a function.
    pub(crate) homes: BTreeMap<DefId, u32>,
    pub(crate) needs: BTreeMap<String, BTreeSet<String>>,
    /// Definitions that use something that changed, until they are compiled again.
    pub(crate) stale: BTreeSet<DefId>,
}

/// More values than this can't be passed between functions efficiently. Wasm allows
/// a thousand.
const MAX_FLAT: usize = 200;

/// How often a specialized function may need another version of itself.
const MAX_NESTED: usize = 50;
/// How many parts the types may have that a function is specialized for.
const MAX_TYPE: usize = 10_000;

pub(crate) fn one(diagnostic: Diagnostic) -> Vec<Diagnostic> {
    vec![diagnostic]
}

fn sort(diagnostics: &mut [Diagnostic]) {
    diagnostics.sort_by_key(|d| d.labels.first().map(|l| l.span));
}

/// The core name of an export, and which parameters the world lends it.
type Exported = (Option<String>, Vec<bool>);

impl Compiler {
    pub fn new(loader: Box<dyn Loader>, wit: Box<dyn Wit>) -> Self {
        Self::with_library(Library::compiled(), loader, wit)
    }

    pub(crate) fn with_library(
        library: Library,
        loader: Box<dyn Loader>,
        wit: Box<dyn Wit>,
    ) -> Self {
        let Library { sources, mut state, slots, globals, order, homes } = library;
        state.namespaces.insert("user".into(), Namespace::default());
        if !wit.has_standard_wasi() {
            // What was compiled with the library is for other interfaces.
            state.asleep.clear();
            state.channels.clear();
        }
        Self {
            sources,
            state,
            slots,
            globals,
            order,
            homes,
            namespace: "user".into(),
            loader,
            wit,
            ..Self::empty()
        }
    }

    /// A compiler without the library, for compiling that.
    pub(crate) fn empty() -> Self {
        let mut state = State::default();
        state.namespaces.insert("user".into(), Namespace::default());
        Self {
            sources: Sources::default(),
            state,
            namespace: "user".into(),
            loader: Box::new(NoLoader),
            wit: Box::new(NoWit),
            keep_last: false,
            at_prompt: false,
            unit: Unit::default(),
            loading: Vec::new(),
            // An index of zero means that a function has nothing to drop.
            slots: 1,
            globals: 0,
            order: 0,
            unfinished: Vec::new(),
            unchecked: BTreeSet::new(),
            reloading: false,
            rechecking: false,
            previous: HashMap::new(),
            macros: Box::new(NoMacros),
            expansions: Vec::new(),
            expansion_count: Cell::new(0),
            stale: BTreeSet::new(),
            describing: Vec::new(),
            homes: BTreeMap::new(),
            needs: BTreeMap::new(),
        }
    }

    pub fn state(&self) -> &State {
        &self.state
    }

    /// Finds namespaces in another way from now on.
    pub fn set_loader(&mut self, loader: Box<dyn Loader>) {
        self.loader = loader;
    }

    /// What `restore` needs to undo later changes.
    pub fn save(&self) -> Saved {
        Saved { state: self.state.clone(), namespace: self.namespace.clone() }
    }

    /// Undoes the change that made `unit`, for when running it failed. Returns the
    /// functions whose old code must be put back.
    pub fn restore(&mut self, saved: Saved, unit: &Unit) -> Unit {
        (self.state, self.namespace) = (saved.state, saved.namespace);
        let existed = |id: &DefId| {
            self.state.defs.get(id.0 as usize).is_some_and(|d| d.class == Class::Function)
        };
        let functions = unit.functions.iter().copied().filter(existed).collect();
        Unit { functions, ..Unit::default() }
    }

    /// Keeps those values that belong to the library, although the change that used them first
    /// is undone: tasks that go on can use them.
    pub fn keep_values(&mut self, done: &[DefId]) {
        let existed = |id: &DefId| (id.0 as usize) < self.state.defs.len();
        let values = done.iter().copied().filter(|id| existed(id) && self.state.is_library(*id));
        self.state.installed.extend(values.collect::<Vec<_>>());
    }

    pub fn namespace(&self) -> &str {
        &self.namespace
    }

    /// Table slots allocated so far.
    pub fn slots(&self) -> u32 {
        self.slots
    }

    /// Compiles everything that a session uses instead of loading the modules of `Precompiled`.
    pub fn forget_modules(&mut self) {
        self.homes.clear();
    }

    /// Allocates slots for a module's own functions.
    pub fn reserve_slots(&mut self, count: u32) {
        self.slots += count;
    }

    /// Allocates a session's global for a value.
    pub(crate) fn new_global(&mut self) -> u32 {
        self.globals += 1;
        self.globals - 1
    }

    /// Runs a change, undoing it if it fails.
    fn change(&mut self, change: impl FnOnce(&mut Self) -> Result<()>) -> Result<Unit> {
        let saved = self.save();
        self.unit = Unit::default();
        self.loading.clear();
        self.describing.clear();
        let types = (0..self.state.types.len() as u32).map(TypeId);
        let current = types.filter(|id| self.state.is_current(*id));
        self.previous = current.map(|id| (self.state.type_def(id).def, id)).collect();
        self.unfinished.clear();
        self.unchecked.clear();
        self.expansions.clear();
        self.stale.clear();
        match change(self) {
            Ok(()) => {
                self.install_used();
                Ok(std::mem::take(&mut self.unit))
            }
            Err(mut diagnostics) => {
                self.restore(saved, &Unit::default());
                for diagnostic in &mut diagnostics {
                    explain_expansion(diagnostic, &self.expansions);
                }
                Err(diagnostics)
            }
        }
    }

    /// Loads a file and what it requires. Its namespace becomes the current one.
    pub fn load_file(&mut self, name: &str, text: &str) -> Result<Unit> {
        self.change(|c| {
            c.namespace = c.load(name, text, None)?;
            Ok(())
        })
    }

    /// Loads a file again after it was edited, or for the first time. Only what changed is
    /// defined again, so other values keep their state. What is no longer in the file stays.
    pub fn reload_file(&mut self, name: &str, text: &str) -> Result<Unit> {
        self.change(|c| {
            c.reloading = true;
            let result = c.load(name, text, None);
            c.reloading = false;
            c.namespace = result?;
            Ok(())
        })
    }

    /// Loads a namespace, unless it is loaded already.
    pub fn require(&mut self, namespace: &str) -> Result<Unit> {
        self.change(|c| c.require_from(namespace, None))
    }

    /// Calls a function that has no parameters.
    pub fn call(&mut self, id: DefId) -> Unit {
        let def = self.state.def(id);
        let ret = self.state.signature(id).ret.clone();
        let mut call = ir::ExprKind::Call(ir::Callee::Def(id), Vec::new());
        let suspends = self.state.signature(id).suspends();
        if suspends {
            let call_expr = ir::Expr::new(ret.clone(), def.span, call);
            // Nothing comes after it, so nothing has to be kept.
            let wait = ir::Await { call: call_expr, point: None, kept: Vec::new() };
            call = ir::ExprKind::Await(Box::new(wait));
        }
        let function = ir::Function {
            suspends,
            name: def.name.clone(),
            captures: 0,
            params: Vec::new(),
            ret: ret.clone(),
            ret_modes: None,
            is_library: false,
            body: ir::Expr::new(ret.clone(), def.span, call),
        };
        let code = Arc::new(ir::Code::of(function, Vec::new()));
        self.change(|c| {
            c.unit.entry = Some((ret, code));
            Ok(())
        })
        .expect("a call of a compiled function is valid")
    }

    /// Evaluates one form in the current namespace.
    pub fn eval(&mut self, form: &Form) -> Result<Unit> {
        self.change(|c| {
            let ns = c.namespace.clone();
            if head(form) == Some("ns") {
                c.namespace = c.ns_form(form, None)?;
                // Not what the files that this loads define.
                (c.unit.defined, c.unit.extended) = (None, None);
                return Ok(());
            }
            let forms = c.expand_top(&ns, form)?;
            let count = forms.len();
            c.at_prompt = true;
            let mut forms = forms.iter().enumerate();
            let result = forms.try_for_each(|(index, (form, expanded))| {
                c.eval_expanded(&ns, form, *expanded, index + 1 == count)?;
                let defined = c.unit.defined;
                for form in extensions(form) {
                    c.eval_expanded(&ns, &form, *expanded, false)?;
                    // They are a part of the type.
                    (c.unit.defined, c.unit.extended) = (defined, None);
                }
                Ok(())
            });
            c.at_prompt = false;
            result
        })
    }

    /// Evaluates a form that isn't a use of a macro.
    fn eval_expanded(
        &mut self,
        ns: &str,
        form: &Form,
        expanded: bool,
        is_last: bool,
    ) -> Result<()> {
        let c = self;
        let scope = Scope { ns, expanded };
        // Of several forms, the last is what the evaluation defines.
        (c.unit.defined, c.unit.extended) = (None, None);
        match head(form) {
            Some("ns") => {
                let message = "a macro can't make an `ns` form";
                return Err(one(Diagnostic::at(form.span, message, "")));
            }
            Some("extend") => {
                let Extended { methods, is_new, protocol } =
                    c.extend(scope, form, true).map_err(one)?;
                let mut changed = Vec::new();
                if !c.compile(&methods, false)?.is_empty() || is_new {
                    // Any use of the protocol may be for this type.
                    changed.extend(c.methods(protocol).into_values());
                }
                c.recheck_dependents(&changed, &methods)?;
            }
            Some("defprotocol") => {
                let name = form.list().unwrap().get(1).and_then(Form::name);
                let old = name.and_then(|name| c.state.namespaces[ns].defs.get(name));
                let old = old.map(|id| c.methods(*id)).unwrap_or_default();
                let id = c.declare(scope, form, true)?;
                c.unit.defined = Some(id);
                let new = c.methods(id);
                if c.define_protocols(&[id], true)? || old != new {
                    let methods = c.implement_dynamics(&[id])?;
                    c.compile(&methods, false)?;
                    let mut changed = vec![id];
                    changed.extend(c.dynamic_types(&[id]));
                    changed.extend(old.into_values().chain(new.into_values()));
                    c.recheck_dependents(&changed, &[])?;
                }
            }
            _ if is_definition(form) => {
                let left_out = c.leave_out(scope, form);
                let id = c.declare(scope, form, true)?;
                c.unit.defined = Some(id);
                let mut changed = match c.state.def(id).class {
                    Class::Type => {
                        let changed = c.define_types(&[id])?;
                        c.warn_of_cycles(&[id]);
                        changed
                    }
                    _ => c.compile(&[id], false)?,
                };
                changed.extend(left_out);
                let errors = c.check_macros(&[id]);
                if !errors.is_empty() {
                    return Err(errors);
                }
                c.recheck_dependents(&changed, &[id])?;
            }
            _ if !is_last => {
                let message = "a macro makes an expression before a definition";
                let label = "its result would be lost";
                return Err(one(Diagnostic::at(form.span, message, label)));
            }
            _ => {
                let mut resolver = Resolver::new(&c.state, scope, c.expander());
                resolver.at_prompt = c.at_prompt;
                let mut body = resolver.value("result", None, form)?;
                c.expansions.append(&mut body.expansions);
                let mut deps = body.deps.clone();
                let input = Input {
                    id: None,
                    name: "result".into(),
                    body,
                    expected: None,
                    concrete: true,
                    implementation: None,
                };
                let Solved { mut all, requests, needs, hidden } = infer(&c.state, &[input])?;
                deps.extend(hidden.into_iter().map(|(_, id)| id));
                let errors = c.check_needs(&needs);
                if !errors.is_empty() {
                    return Err(errors);
                }
                let Some(Inferred::Code(output)) = all.pop() else { unreachable!() };
                c.add_instances(requests, None)?;
                match c.keep_last {
                    true => c.keep(ns, form, deps, output),
                    false => {
                        c.unit.entry = Some((output.signature.ret, Arc::new(output.code)));
                    }
                }
                c.finish_instances(false)?;
                c.check_owned(false)?;
            }
        }
        Ok(())
    }

    /// Makes the value of an expression the one that `*1` names, and gives up the one before
    /// unless something can still use it.
    fn keep(&mut self, ns: &str, form: &Form, deps: BTreeSet<DefId>, output: Output) {
        let old = self.state.last;
        let id = DefId(self.state.defs.len() as u32);
        let def = Def { deps, ..Def::new(ns, LAST, form.span, form.clone(), Class::Value) };
        self.state.defs.push(def.into());
        self.install(id, output);
        self.state.last = Some(id);
        self.unit.last = Some(id);
        let Some(old) = old else { return };
        // What came with Abel can't.
        let is_used = self.state.defs[self.state.compiled as usize..].iter().any(|def| {
            def.deps.contains(&old)
                && match &def.kind {
                    // Its own code is done, but functions that it made may not be.
                    Some(DefKind::Value { code, .. }) => {
                        let mut uses = Vec::new();
                        code.functions[1..].iter().for_each(|function| function.uses(&mut uses));
                        uses.contains(&old)
                    }
                    _ => true,
                }
        });
        if !is_used && let Some(DefKind::Value { ty, global, .. }) = &self.state.def(old).kind {
            self.unit.replaced.push((*global, ty.clone()));
            self.state.def_mut(old).is_released = true;
        }
    }

    /// The definition that a form in a file repeats without a change. It is taken to be at the
    /// new place.
    fn repeated(&mut self, scope: Scope, form: &Form) -> Option<DefId> {
        let name = form.list()?.get(1)?.name()?;
        let id = *self.state.namespaces.get(scope.ns)?.defs.get(name)?;
        let form = match head(form) {
            Some("defmacro") => macro_function(form).ok()?.0,
            _ => form.clone(),
        };
        let span = def_syntax(&form).ok()?.span;
        let def = self.state.def(id);
        let is_same = def.part.is_none()
            && def.broken.is_none()
            && def.kind.is_some()
            && def.expanded == scope.expanded
            && *def.form == form;
        is_same.then(|| {
            let def = self.state.def_mut(id);
            (def.span, def.form) = (span, Arc::new(form));
            id
        })
    }

    /// Records a definition so that others can refer to it before it is compiled.
    fn declare(&mut self, scope: Scope, form: &Form, redefine: bool) -> Result<DefId> {
        let ns = scope.ns;
        let (function, macro_params);
        let form = match head(form) {
            Some("defmacro") if form.list().is_some_and(|items| items.len() > 1) => {
                (function, macro_params) =
                    macro_function(form).map(|(form, params)| (form, Some(params))).map_err(one)?;
                &function
            }
            _ => {
                macro_params = None;
                form
            }
        };
        let syntax = def_syntax(form).map_err(one)?;
        let namespace = &self.state.namespaces[ns];
        if namespace.refers.contains_key(syntax.name) {
            let message = format!("`{}` is already referred from another namespace", syntax.name);
            return Err(one(Diagnostic::at(syntax.span, message, "")));
        }
        let test = test_mark(form);
        if let Some(mark) = test {
            let can_be_test = match &syntax.content {
                Content::Function(f) => {
                    macro_params.is_none()
                        && matches!(&f.params.kind, Kind::Vector(params) if params.is_empty())
                }
                _ => false,
            };
            if !can_be_test {
                let message = "a test must be a function without parameters";
                return Err(one(
                    Diagnostic::at(syntax.span, message, "").label(mark, "marked here")
                ));
            }
        }
        let old = namespace.defs.get(syntax.name).copied();
        if let Some(old) = old.filter(|_| !redefine) {
            return Err(one(self.already_defined(syntax.name, syntax.span, old)));
        }
        // Protocols and their methods can only be replaced together.
        let is_protocol = matches!(syntax.content, Content::Protocol(_));
        if let Some(old) = old
            && (self.state.def(old).part.is_some()
                || is_protocol != (self.state.def(old).class == Class::Protocol))
        {
            return Err(one(self.already_defined(syntax.name, syntax.span, old)));
        }
        if let Some((owner, case)) = namespace.cases.get(syntax.name).copied()
            && Some(owner) != old
        {
            return Err(one(self.case_conflict(syntax.name, syntax.span, owner, case)));
        }
        let id = old.unwrap_or(DefId(self.state.defs.len() as u32));
        let namespace = self.state.namespaces.get_mut(ns).unwrap();
        namespace.defs.insert(syntax.name.to_owned(), id);
        namespace.cases.retain(|_, (owner, _)| *owner != id);
        let param_spans = match &syntax.content {
            Content::Function(f) => match &f.params.kind {
                Kind::Vector(params) => params.iter().map(|p| p.span).collect(),
                _ => unreachable!(),
            },
            Content::Value(..) | Content::Lazy(..) | Content::Type(_) | Content::Protocol(_) => {
                Vec::new()
            }
        };
        let class = match &syntax.content {
            Content::Function(_) => Class::Function,
            Content::Value(..) | Content::Lazy(..) => Class::Value,
            Content::Type(_) => Class::Type,
            Content::Protocol(_) => Class::Protocol,
        };
        let def = Def {
            param_spans,
            export: syntax.export,
            kind: old.and_then(|old| self.state.def(old).kind.clone()),
            ownership: old.map(|old| self.state.def(old).ownership.clone()).unwrap_or_default(),
            macro_params,
            expanded: scope.expanded,
            is_private: has_mark(form, "private"),
            is_test: test.is_some(),
            is_dynamic: dynamic_mark(form).is_some(),
            docs: documentation(form),
            ..Def::new(ns, syntax.name, syntax.span, form.clone(), class)
        };
        match old {
            Some(old) => *self.state.def_mut(old) = def,
            None => self.state.defs.push(def.into()),
        }
        if let Content::Type(content) = &syntax.content {
            let declared = self.declare_type(id, content, syntax.params.len());
            if let Err(diagnostic) = declared {
                // Nothing can use it.
                self.state.namespaces.get_mut(ns).unwrap().defs.remove(syntax.name);
                return Err(one(diagnostic));
            }
        }
        if let Content::Protocol(methods) = &syntax.content {
            self.declare_methods(id, methods).map_err(one)?;
        }
        Ok(id)
    }

    /// The types of protocols' dynamic values. What defines a protocol defines them too, so
    /// they count as changed with it.
    fn dynamic_types(&self, protocols: &[DefId]) -> Vec<DefId> {
        let is_one =
            |def: &Def| matches!(def.part, Some(Part::Dynamic(p)) if protocols.contains(&p));
        self.state.defs().filter(|(_, def)| is_one(def)).map(|(id, _)| id).collect()
    }

    /// The methods of a protocol, or nothing if it is something else.
    pub(crate) fn methods(&self, id: DefId) -> BTreeMap<String, DefId> {
        match &self.state.def(id).kind {
            Some(DefKind::Protocol { methods }) => methods.clone(),
            _ => BTreeMap::new(),
        }
    }

    pub(crate) fn already_defined(&self, name: &str, span: Span, old: DefId) -> Diagnostic {
        let message = format!("`{name}` is already defined");
        let old = self.state.def(old);
        let what = match (&old.part, old.class) {
            (Some(Part::Method(protocol)), _) => {
                format!("a method of `{}`", self.state.def(*protocol).name)
            }
            (_, Class::Protocol) => "a protocol".to_owned(),
            _ => "defined here".to_owned(),
        };
        Diagnostic::at(span, message, "").label(old.span, what)
    }

    /// The function that is exported in place of one whose types have resources of the program.
    fn wrapper(&self, form: &Form) -> Option<Form> {
        is_definition(form).then_some(())?;
        let syntax = def_syntax(form).ok()?;
        let (Some(export), Content::Function(function)) = (&syntax.export, &syntax.content) else {
            return None;
        };
        let Kind::Vector(params) = &function.params.kind else { return None };
        let found = self.wit.export(syntax.name, export, params.len()).ok()??;
        found.signature.has_exported().then(|| {
            crate::export::wrapper(syntax.name, &found.path, &found.signature, export.span)
        })
    }
}
