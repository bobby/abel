//! Compiles functions and values, keeps the results, and finds out what they affect.

use super::*;

/// Splits definitions into groups that refer to each other, ordered so that each group
/// uses only earlier ones (Tarjan's algorithm).
pub(super) fn groups(state: &State, ids: &[DefId]) -> Vec<Vec<DefId>> {
    struct Search<'a> {
        state: &'a State,
        members: BTreeSet<DefId>,
        index: HashMap<DefId, usize>,
        low: HashMap<DefId, usize>,
        stack: Vec<DefId>,
        groups: Vec<Vec<DefId>>,
    }
    impl Search<'_> {
        fn visit(&mut self, id: DefId) {
            let index = self.index.len();
            self.index.insert(id, index);
            self.low.insert(id, index);
            self.stack.push(id);
            for dep in &self.state.def(id).deps {
                if !self.members.contains(dep) {
                    continue;
                }
                if !self.index.contains_key(dep) {
                    self.visit(*dep);
                    self.low.insert(id, self.low[&id].min(self.low[dep]));
                } else if self.stack.contains(dep) {
                    self.low.insert(id, self.low[&id].min(self.index[dep]));
                }
            }
            if self.low[&id] == index {
                let start = self.stack.iter().position(|s| *s == id).unwrap();
                let mut group = self.stack.split_off(start);
                group.sort();
                self.groups.push(group);
            }
        }
    }
    let mut search = Search {
        state,
        members: ids.iter().copied().collect(),
        index: HashMap::new(),
        low: HashMap::new(),
        stack: Vec::new(),
        groups: Vec::new(),
    };
    for id in ids {
        if !search.index.contains_key(id) {
            search.visit(*id);
        }
    }
    search.groups
}

impl Compiler {
    /// Resolves a definition's names, returning what `infer` needs.
    pub(super) fn resolve(&mut self, id: DefId) -> Result<(Input, Exported)> {
        let def = self.state.def(id);
        let form = def.form.clone();
        if let Some(Part::Implementation(protocol, ty)) = &def.part {
            let input = self.resolve_implementation(id, *protocol, ty)?;
            return Ok((input, Exported::default()));
        }
        let syntax = def_syntax(&form).map_err(one)?;
        let mut resolver = Resolver::new(&self.state, def.scope(), self.expander());
        resolver.at_prompt = self.at_prompt;
        let name = def.name.clone();
        let body = match &syntax.content {
            Content::Function(function) => resolver.function(&name, function)?,
            Content::Value(ty, init) => resolver.value(&name, *ty, init)?,
            Content::Lazy(ty, init) => resolver.lazy(&name, *ty, init)?,
            Content::Type(_) | Content::Protocol(_) => {
                unreachable!("these are defined before functions")
            }
        };
        let (mut expected, mut exported) = (None, Exported::default());
        // A component's functions have one type each, and a value has one too.
        let concrete =
            def.export.is_some() || def.class == Class::Value || def.is_macro() || def.is_test;
        if let Some(export) = def.export.clone()
            && let Some(found) =
                self.wit.export(&name, &export, def.param_spans.len()).map_err(one)?
        {
            let is_wrapped = found.signature.has_exported() && !crate::export::is_wrapper(&name);
            let types = match is_wrapped {
                true => found.signature.clone(),
                false => found.signature.shared(),
            };
            let signature = self.wit_signature(&types, export.span)?;
            expected = Some((signature, found.description));
            exported = ((!is_wrapped).then_some(found.core_name), found.signature.borrows);
            self.state.def_mut(id).is_wrapped = is_wrapped;
        }
        let implementation = None;
        Ok((Input { id: Some(id), name, body, expected, concrete, implementation }, exported))
    }

    /// Compiles definitions in dependency order, returning those whose type changed.
    ///
    /// When rechecking, a function that fails is marked as broken and keeps its old
    /// type. Otherwise any failure is an error.
    pub(super) fn compile(&mut self, ids: &[DefId], recheck: bool) -> Result<Vec<DefId>> {
        self.rechecking = recheck;
        for id in ids.iter().filter(|_| recheck) {
            // No order is known between implementations and what calls them.
            if let Some(Part::Implementation(..)) = self.state.def(*id).part {
                self.forget_instances(*id);
            }
        }
        let mut diagnostics = Vec::new();
        let mut inputs = HashMap::new();
        let mut failed: BTreeSet<DefId> = BTreeSet::new();
        let mut reported = HashSet::new();
        for id in ids {
            match self.resolve(*id) {
                Ok((mut input, (core_name, borrows))) => {
                    self.expansions.append(&mut input.body.expansions);
                    let def = self.state.def_mut(*id);
                    def.deps = input.body.deps.clone();
                    def.export_name = core_name;
                    def.borrows = borrows;
                    inputs.insert(*id, input);
                }
                Err(errors) => {
                    failed.insert(*id);
                    match recheck {
                        true => self.mark_broken(&[*id], errors),
                        // One mistake is enough for all functions that use a resource.
                        false => diagnostics.extend(errors.into_iter().filter(|error| {
                            !error.message.starts_with(UNIMPLEMENTED)
                                || reported.insert(error.message.clone())
                        })),
                    }
                }
            }
        }
        let mut changed = Vec::new();
        let (mut inferred, mut needs) = (Vec::new(), Vec::new());
        for group in groups(&self.state, ids) {
            let members: Vec<_> = group.iter().filter_map(|id| inputs.remove(id)).collect();
            let members = Arc::new(members);
            // Errors in what a definition uses would only be repeated here.
            let blocked = |id: &DefId| self.state.def(*id).deps.iter().any(|d| failed.contains(d));
            if members.len() < group.len() || (!recheck && group.iter().any(blocked)) {
                failed.extend(&group);
                continue;
            }
            if group.len() > 1 {
                // Its members may refer to new versions of each other.
                group.iter().for_each(|id| self.forget_instances(*id));
            }
            let mut result = match self.value_cycle(&group) {
                Some(diagnostic) => Err(one(diagnostic)),
                None => infer(&self.state, &members),
            };
            if let Ok(solved) = &result
                && let ([id], [Inferred::Code(output)]) = (&group[..], &solved.all[..])
                && self.state.def(*id).is_dynamic
                && let Some(diagnostic) = self.owned_dynamic(*id, &output.signature.ret)
            {
                result = Err(one(diagnostic));
            }
            if let Err(errors) = &mut result
                && group.iter().any(|id| self.state.is_macro(*id))
            {
                errors.iter_mut().for_each(explain_result);
            }
            match result {
                Ok(solved) => {
                    inferred.extend(&group);
                    for (index, id) in solved.hidden {
                        self.state.def_mut(group[index]).deps.insert(id);
                    }
                    needs.push((group.clone(), solved.needs));
                    for (index, (id, output)) in group.iter().zip(solved.all).enumerate() {
                        let is_new = match output {
                            Inferred::Code(output) => self.install(*id, output),
                            Inferred::Generic(generic, suspension) => {
                                let def = self.state.def_mut(*id);
                                def.suspension = suspension.into();
                                self.install_generic(*id, generic, members.clone(), index)
                            }
                        };
                        if is_new {
                            changed.push(*id);
                        }
                    }
                    self.add_instances(solved.requests, None)?;
                }
                Err(errors) => {
                    failed.extend(&group);
                    match recheck {
                        true => self.mark_broken(&group, errors),
                        false => diagnostics.extend(errors),
                    }
                }
            }
        }
        for (group, error) in self.solve_needs(&inferred, &needs) {
            match recheck {
                true => self.mark_broken(&group, one(error)),
                false => diagnostics.push(error),
            }
        }
        if diagnostics.is_empty() {
            let samples = inferred.iter().filter_map(|id| self.sample(*id)).collect();
            self.add_instances(samples, None)?;
            self.finish_instances(recheck)?;
            for id in &inferred {
                if self.state.def(*id).export.is_some() && self.state.def(*id).broken.is_none() {
                    self.add_converters(&self.state.signature(*id).clone())?;
                }
            }
            changed.extend(self.check_owned(recheck)?);
            return Ok(changed);
        }
        sort(&mut diagnostics);
        Err(diagnostics)
    }

    /// Adds the specialized functions that new code refers to.
    pub(crate) fn add_instances(
        &mut self,
        requests: Vec<Request>,
        parent: Option<DefId>,
    ) -> Result<()> {
        let mut requests = VecDeque::from(requests);
        while let Some(Request { generic, args }) = requests.pop_front() {
            for (generic, args) in self.state.item_conversions(generic, &args) {
                let is_known = self.state.instances.contains_key(&(generic, args.clone()))
                    || requests.iter().any(|r| r.generic == generic && r.args == args);
                if !is_known {
                    requests.push_back(Request { generic, args });
                }
            }
            let id = DefId(self.state.defs.len() as u32);
            // A program can't use a function for endlessly many types, but redefining a
            // function in a session can make it part of a cycle that does.
            let ancestors = std::iter::successors(parent, |id| {
                self.state.def(*id).instance.as_ref().unwrap().parent
            });
            // What the compiler writes only follows the parts of a type.
            let is_derived = |id: &DefId| self.state.is_derived(self.state.origin(*id));
            let same = ancestors
                .take_while(|id| !is_derived(id))
                .filter(|id| self.state.def(*id).instance.as_ref().unwrap().generic == generic);
            let def = self.state.def(generic);
            if same.take(MAX_NESTED).count() == MAX_NESTED
                || args.iter().any(|ty| ty.is_larger_than(MAX_TYPE))
            {
                let message = format!("`{}` is needed for endlessly many types", def.name);
                return Err(one(Diagnostic::at(def.span, message, "")
                    .note("it calls itself, maybe through others, with ever larger types")));
            }
            let mut def = def.clone();
            (def.kind, def.export, def.broken) = (None, None, None);
            def.instance = Some(Instance { generic, args: args.clone(), parent });
            self.state.defs.push(def.into());
            self.state.instances.insert((generic, args), id);
            self.unfinished.push(id);
        }
        Ok(())
    }

    /// Compiles specialized functions, and those that they need in turn.
    pub(crate) fn finish_instances(&mut self, recheck: bool) -> Result<()> {
        while let Some(id) = self.unfinished.pop() {
            let Instance { generic: origin, args, .. } =
                self.state.def(id).instance.clone().unwrap();
            let def = self.state.def(origin);
            let Some(DefKind::Generic { generic, group, index }) = &def.kind else {
                unreachable!("only generic functions are specialized")
            };
            let (deps, form, span) = (def.deps.clone(), def.form.clone(), def.span);
            let (mut broken, mut is_unfit) = (def.broken.clone(), false);
            if recheck && broken.is_none() && !self.state.fits(generic, &args) {
                // What asked for it is broken, and must ask again once it no longer is.
                let message = format!("`{}` doesn't work for these types", def.name);
                let diagnostics = Arc::new(vec![Diagnostic::at(span, message, "")]);
                broken = Some(Broken { diagnostics });
                is_unfit = true;
            }
            let result = match &broken {
                Some(_) => Ok((Output::broken(generic.specialize(&args)), Vec::new())),
                None if self.state.is_derived(origin) => {
                    let input = self.state.derive(origin, &args[0]);
                    specialize(&self.state, &[input], 0, &[])
                }
                None => specialize(&self.state, group, *index, &args),
            };
            if is_unfit {
                self.state.instances.remove(&(origin, args.clone()));
            }
            let def = self.state.def_mut(id);
            (def.deps, def.form, def.span) = (deps, form, span);
            match result {
                Ok((output, requests)) => {
                    self.add_instances(requests, Some(id))?;
                    self.install(id, output);
                    self.state.def_mut(id).broken = broken;
                }
                Err(errors) if recheck => {
                    if self.state.def(id).kind.is_none() {
                        let signature = self.state.generic(origin).unwrap().specialize(&args);
                        self.install(id, Output::broken(signature));
                    }
                    self.mark_instance_broken(id, Arc::new(errors));
                }
                Err(errors) => return Err(errors),
            }
        }
        Ok(())
    }

    /// A version of a generic function that has owned arguments, so that mistakes with these
    /// are found before something calls it.
    pub(super) fn sample(&self, id: DefId) -> Option<Request> {
        let Some(DefKind::Generic { generic, .. }) = &self.state.def(id).kind else { return None };
        let has_owned = generic.signature.params.iter().any(|ty| self.state.is_owned(ty));
        if self.state.is_library(id) || !has_owned || !generic.needs.is_empty() {
            return None;
        }
        let args: Option<Arc<[Type]>> = generic.vars.iter().map(Limits::sample).collect();
        let args = args.filter(|args| !self.state.instances.contains_key(&(id, args.clone())))?;
        Some(Request { generic: id, args })
    }

    /// Checks the owned values in new code. Returns the functions that now do something else
    /// with them, so that what is in the code that uses these must be checked too.
    pub(super) fn check_owned(&mut self, recheck: bool) -> Result<Vec<DefId>> {
        let ids = std::mem::take(&mut self.unchecked);
        let (new, mistakes) = Checker::new(&self.state).settle(&ids);
        let mut changed = Vec::new();
        for (id, ownership) in new {
            self.state.def_mut(id).ownership = ownership;
            changed.push(self.state.origin(id));
        }
        let mut diagnostics = Vec::new();
        for (id, errors) in mistakes {
            match recheck {
                true if self.state.def(id).instance.is_some() => {
                    self.mark_instance_broken(id, Arc::new(errors));
                }
                true => self.mark_broken(&[id], errors),
                false => diagnostics.extend(errors),
            }
        }
        if let Some((_, code)) = &self.unit.entry {
            let (modes, mistakes) = Checker::new(&self.state).entry(code);
            self.unit.entry_modes = modes;
            diagnostics.extend(mistakes);
        }
        if diagnostics.is_empty() {
            return Ok(changed);
        }
        sort(&mut diagnostics);
        // Versions of a function for several types can have the same mistake.
        diagnostics.dedup_by(|a, b| a.message == b.message && a.labels[0].span == b.labels[0].span);
        Err(diagnostics)
    }

    /// The specialized versions of a function, in the order they were made.
    pub(super) fn instances(&self, id: DefId) -> Vec<DefId> {
        let all = self.state.instances.iter().filter(|((generic, _), _)| *generic == id);
        let mut all: Vec<_> = all.map(|(_, instance)| *instance).collect();
        all.sort();
        all
    }

    /// Stores a generic function. Returns whether its type changed.
    pub(crate) fn install_generic(
        &mut self,
        id: DefId,
        mut generic: Generic,
        group: Arc<Vec<Input>>,
        index: usize,
    ) -> bool {
        let is_reader = self.state.is_library(id) && self.state.core_def(READ) == Some(id);
        self.unit.broken.retain(|broken| *broken != id);
        let def = self.state.def_mut(id);
        let old = def.kind.take();
        def.broken = None;
        let is_implementation = matches!(def.part, Some(Part::Implementation(..)));
        let same = matches!(&old, Some(DefKind::Generic { generic: old, .. }) if *old == generic);
        if is_reader {
            generic.vars[0].readable = true;
        }
        def.kind = Some(DefKind::Generic { generic, group, index });
        if let Some(DefKind::Value { ty, global, .. }) = &old {
            self.unit.replaced.push((*global, ty.clone()));
        }
        match same {
            // Code that calls the specialized functions can stay.
            true => self.unfinished.extend(self.instances(id)),
            // Callers that were compiled before this may refer to new ones already, which
            // `compile` made sure of.
            false if self.rechecking && is_implementation => {}
            false => self.forget_instances(id),
        }
        old.is_some() && !same
    }

    /// Makes new uses of a function specialize it again.
    pub(super) fn forget_instances(&mut self, id: DefId) {
        self.state.instances.retain(|(generic, _), _| *generic != id);
    }

    /// A value can't take part in a cycle, because it must exist before it is used.
    pub(super) fn value_cycle(&self, group: &[DefId]) -> Option<Diagnostic> {
        let value = group.iter().find(|id| self.state.def(**id).class == Class::Value)?;
        let def = self.state.def(*value);
        if group.len() == 1 && !def.deps.contains(value) {
            return None;
        }
        let message = format!("the value of `{}` depends on itself", def.name);
        let mut diagnostic = Diagnostic::at(def.span, message, "");
        for id in group.iter().filter(|id| *id != value) {
            let other = self.state.def(*id);
            diagnostic = diagnostic.label(other.span, format!("through `{}`", other.name));
        }
        Some(diagnostic)
    }

    /// Reports a dynamic definition whose value has one owner: what is bound is shared with the
    /// tasks that start meanwhile.
    fn owned_dynamic(&self, id: DefId, ty: &Type) -> Option<Diagnostic> {
        self.state.is_owned(ty).then(|| {
            let (def, ty) = (self.state.def(id), self.state.show_type(ty));
            let message = format!("a `{ty}` can't be a dynamic definition");
            Diagnostic::at(def.span, message, "")
                .note("it has one owner, but what `binding` binds can have several")
                .note(format!("use a `(Shared {ty})` instead"))
        })
    }

    pub(super) fn mark_broken(&mut self, ids: &[DefId], mut diagnostics: Vec<Diagnostic>) {
        for diagnostic in &mut diagnostics {
            explain_expansion(diagnostic, &self.expansions);
        }
        let diagnostics = Arc::new(diagnostics);
        for id in ids {
            self.retype_broken(*id);
            let broken = Broken { diagnostics: diagnostics.clone() };
            self.state.def_mut(*id).broken = Some(broken);
            self.unit.broken.push(*id);
            self.unit.functions.push(*id);
            for instance in self.instances(*id) {
                self.mark_instance_broken(instance, diagnostics.clone());
            }
        }
    }

    pub(super) fn mark_instance_broken(&mut self, id: DefId, diagnostics: Arc<Vec<Diagnostic>>) {
        self.state.def_mut(id).broken = Some(Broken { diagnostics });
        self.unit.functions.push(id);
    }

    /// Stores compiled code. Returns whether the definition's type changed.
    pub(crate) fn install(&mut self, id: DefId, output: Output) -> bool {
        let code = Arc::new(output.code);
        self.unchecked.insert(id);
        self.unit.broken.retain(|broken| *broken != id);
        let def = self.state.def_mut(id);
        let old = def.kind.take();
        let existed = old.is_some();
        if let Some(DefKind::Value { ty, global, .. }) = &old {
            self.unit.replaced.push((*global, ty.clone()));
        }
        def.broken = None;
        def.suspension = output.suspension.into();
        let was_generic = matches!(old, Some(DefKind::Generic { .. }));
        let same;
        def.kind = Some(if def.class == Class::Function {
            let slot = match old {
                Some(DefKind::Function { signature, slot, .. })
                    if signature == output.signature =>
                {
                    Some(slot)
                }
                _ => None,
            };
            same = slot.is_some();
            let slot = slot.unwrap_or_else(|| {
                self.slots += 1;
                self.slots - 1
            });
            self.unit.functions.push(id);
            DefKind::Function { signature: output.signature, slot, code }
        } else {
            let ty = output.signature.ret;
            let is_dynamic = def.is_dynamic;
            let (global, was_dynamic) = match old {
                Some(DefKind::Value { ty: old, global, is_dynamic, .. }) if old == ty => {
                    (Some(global), is_dynamic)
                }
                _ => (None, false),
            };
            same = global.is_some() && was_dynamic == is_dynamic;
            let global = global.unwrap_or_else(|| {
                self.globals += 1;
                self.globals - 1
            });
            self.unit.values.push(id);
            self.order += 1;
            DefKind::Value { ty, global, code, order: self.order, is_dynamic }
        });
        if was_generic {
            self.forget_instances(id);
        }
        existed && !same
    }

    /// Checks every function that uses `changed`, directly or not. Macros that use
    /// `redefined` can give something else even if its type is the same.
    pub(super) fn recheck_dependents(
        &mut self,
        changed: &[DefId],
        redefined: &[DefId],
    ) -> Result<()> {
        let mut affected: BTreeSet<DefId> = changed.iter().copied().collect();
        affected.extend(self.affected_macros(redefined));
        loop {
            let more: Vec<_> = self
                .state
                .defs()
                .filter(|(id, def)| {
                    def.class != Class::Value
                        && def.instance.is_none()
                        && !affected.contains(id)
                        && def.deps.iter().any(|d| affected.contains(d))
                })
                .map(|(id, _)| id)
                .collect();
            // What a type with arguments needs to implement a protocol may change too.
            let implements =
                |id: &DefId| match (&self.state.def(*id).part, &self.state.def(*id).kind) {
                    (Some(Part::Implementation(protocol, _)), Some(DefKind::Generic { .. })) => {
                        self.methods(*protocol).into_values().collect()
                    }
                    _ => Vec::new(),
                };
            let methods: Vec<_> = more.iter().flat_map(implements).collect();
            if more.is_empty() {
                break;
            }
            affected.extend(more);
            affected.extend(methods);
        }
        // Values keep what they were initialized with, since effects happen once.
        let is_done = |id: &DefId| redefined.contains(id) && self.state.is_macro(*id);
        let dependents = affected.into_iter().filter(|id| !changed.contains(id) && !is_done(id));
        let (types, dependents): (Vec<_>, Vec<_>) =
            dependents.partition(|id| self.state.def(*id).class == Class::Type);
        // Other types can mention those of dynamic values, which follow from protocols.
        let is_dynamic = |id: &DefId| matches!(self.state.def(*id).part, Some(Part::Dynamic(_)));
        let (dynamic, types): (Vec<_>, Vec<_>) = types.into_iter().partition(is_dynamic);
        dynamic.iter().for_each(|id| self.renew_dynamic(*id));
        for id in &types {
            let def = self.state.def(*id);
            let (form, ns) = (def.form.clone(), def.namespace.clone());
            self.state.namespaces.get_mut(&ns).unwrap().cases.retain(|_, (owner, _)| owner != id);
            let DefSyntax { content: Content::Type(syntax), params, .. } =
                def_syntax(&form).map_err(one)?
            else {
                unreachable!()
            };
            self.declare_type(*id, &syntax, params.len()).map_err(one)?;
        }
        if !types.is_empty() {
            self.define_types(&types)?;
        }
        let (protocols, mut dependents): (Vec<_>, Vec<_>) =
            dependents.into_iter().partition(|id| self.state.def(*id).class == Class::Protocol);
        self.define_protocols(&protocols, false)?;
        dependents.retain(|id| !matches!(self.state.def(*id).part, Some(Part::Method(_))));
        self.stale = dependents.iter().copied().collect();
        for step in self.before_expansion(&dependents) {
            self.compile(&step, true)?;
            step.iter().for_each(|id| {
                self.stale.remove(id);
            });
        }
        self.compile(&dependents, true)?;
        self.stale.clear();
        Ok(())
    }
}
