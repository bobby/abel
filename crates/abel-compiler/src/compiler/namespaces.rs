//! Files and the namespaces that they require.

use super::*;

impl Compiler {
    /// Makes one of Abel's namespaces that were compiled with the library visible.
    pub(crate) fn wake(&mut self, namespace: &str) -> bool {
        let Some(values) = self.state.wake(namespace) else { return false };
        // Its functions are installed when something uses them.
        for id in values {
            if self.state.installed.insert(id) {
                self.unit.values.push(id);
            }
        }
        true
    }

    pub(crate) fn require_from(&mut self, namespace: &str, span: Option<Span>) -> Result<()> {
        if let Some(start) = self.loading.iter().position(|(n, _)| n == namespace) {
            let mut diagnostic = Diagnostic::new("namespaces require each other in a cycle");
            for (_, span) in self.loading[start + 1..].iter().chain([&(String::new(), span)]) {
                if let Some(span) = span {
                    diagnostic = diagnostic.label(*span, "required here");
                }
            }
            return Err(one(diagnostic));
        }
        // `user` is there from the start, but can have a file too.
        let is_untouched = namespace == "user"
            && self.state.namespaces.get(namespace).is_some_and(Namespace::is_empty);
        if !is_untouched && (self.state.has_namespace(namespace) || self.wake(namespace)) {
            return Ok(());
        }
        let message = |text: String| {
            let diagnostic = Diagnostic::new(text);
            one(match span {
                Some(span) => diagnostic.label(span, ""),
                None => diagnostic,
            })
        };
        let bundled = |(name, file, text): &(&str, &str, &str)| {
            (*name == namespace).then(|| ((*file).to_owned(), (*text).to_owned()))
        };
        let found = BUNDLED.iter().find_map(bundled);
        let (is_bundled, start) = (found.is_some(), self.state.defs.len());
        let (name, text) = match found.map_or_else(|| self.loader.load(namespace), |f| Ok(Some(f)))
        {
            Ok(Some(found)) => found,
            Ok(None) if is_untouched => return Ok(()),
            Ok(None) => return Err(message(format!("can't find the namespace `{namespace}`"))),
            Err(error) => return Err(message(error)),
        };
        self.loading.push((namespace.to_owned(), span));
        let result = self.load(&name, &text, Some(namespace));
        // Others can require it too, and it isn't a cycle if it failed.
        self.loading.pop();
        result?;
        if is_bundled {
            self.state.hide_arities(start);
        }
        Ok(())
    }

    /// Loads a file's definitions, returning its namespace.
    pub(super) fn load(
        &mut self,
        name: &str,
        text: &str,
        expected: Option<&str>,
    ) -> Result<String> {
        let file = self.sources.add(name, text);
        if expected.is_some_and(crate::library::is_bundled) {
            self.state.bundled_files.push(file);
        }
        let forms = read_all(file, text).map_err(|e| one(e.diagnostic))?;
        // Those that this one requires are only loaded if they are new.
        let reloading = std::mem::take(&mut self.reloading);
        let known = reloading.then(|| self.state.namespaces.clone());
        let (ns, forms) = match forms.first() {
            Some(first) if head(first) == Some("ns") => {
                (self.ns_form(first, expected)?, &forms[1..])
            }
            _ => match expected {
                Some(expected) => {
                    let start = Span { file, start: 0, end: 0 };
                    let message = format!("this file must start with `(ns {expected})`");
                    return Err(one(Diagnostic::at(start, message, "")));
                }
                None => ("user".to_owned(), &forms[..]),
            },
        };
        let mut diagnostics = Vec::new();
        // If a prefix means something else now, any form can.
        let known = known.as_ref().and_then(|known| known.get(&ns));
        let means_the_same = known.is_some_and(|old| {
            let new = &self.state.namespaces[&ns];
            old.aliases.iter().all(|(name, full)| new.aliases.get(name) == Some(full))
                && old.refers.iter().all(|(name, id)| new.refers.get(name) == Some(id))
        });
        let mut seen: HashSet<DefId> = HashSet::new();
        let mut ids = Vec::new();
        let mut undeclared = Vec::new();
        let mut has_broken_type = false;
        let mut implementations = Vec::new();
        let is_macro = |form: &&Form| head(form) == Some("defmacro");
        let own_macros: Vec<_> =
            forms.iter().filter(is_macro).filter_map(|form| form.list()?.get(1)?.name()).collect();
        let mut expanded_forms = Vec::new();
        for form in forms {
            if let Some(name) = head(form).filter(|name| own_macros.contains(name)) {
                let message =
                    format!("the macro `{name}` can't be used in the file that defines it");
                diagnostics.push(
                    Diagnostic::at(form.span, message, "")
                        .note("move it to a namespace that this one requires"),
                );
                continue;
            }
            match self.expand_top(&ns, form) {
                Ok(forms) => expanded_forms.extend(forms),
                Err(errors) => diagnostics.extend(errors),
            }
        }
        if expected.is_some_and(|ns| self.loader.is_dependency(ns)) {
            expanded_forms.iter_mut().for_each(|(form, _)| remove_exports(form));
        }
        for entry in &ENTRIES {
            let mut first: Option<Span> = None;
            for index in 0..expanded_forms.len() {
                let form = &expanded_forms[index].0;
                let Some(mark) = entry.find(form) else { continue };
                let Some(definition) = entry.definition(form, mark) else {
                    let diagnostic = Diagnostic::at(mark, entry.wrong, "").note(entry.example);
                    diagnostics.push(diagnostic);
                    continue;
                };
                if let Some(first) = first {
                    let message = format!("a program can only have one `^:{}`", entry.mark);
                    diagnostics.push(Diagnostic::at(mark, message, "").label(first, "the first"));
                    continue;
                }
                first = Some(mark);
                match self.require_from(entry.library, Some(mark)) {
                    Ok(()) => expanded_forms.push((definition, true)),
                    Err(errors) => diagnostics.extend(errors),
                }
            }
        }
        for index in 0..expanded_forms.len() {
            // What is wrong with an export is reported when it is compiled.
            if let Some(wrapper) = self.wrapper(&expanded_forms[index].0) {
                expanded_forms.push((wrapper, true));
            }
        }
        for index in 0..expanded_forms.len() {
            let (form, expanded) = &expanded_forms[index];
            let expanded = *expanded;
            expanded_forms.extend(extensions(form).into_iter().map(|form| (form, expanded)));
        }
        let mut left_out = Vec::new();
        for (form, expanded) in &expanded_forms {
            let scope = Scope { ns: &ns, expanded: *expanded };
            match head(form) {
                Some("extend") => implementations.push((form, scope)),
                _ if reloading
                    && means_the_same
                    && let Some(id) = self.repeated(scope, form)
                    && seen.insert(id) => {}
                _ if is_definition(form) => {
                    if reloading {
                        left_out.extend(self.leave_out(scope, form));
                    }
                    match self.declare_again(scope, form, reloading, &seen) {
                        Ok(id) => {
                            seen.insert(id);
                            ids.push(id);
                        }
                        Err(errors) => {
                            diagnostics.extend(errors);
                            has_broken_type |=
                                matches!(head(form), Some("defrecord" | "defvariant"));
                            undeclared.extend(form.list().unwrap().get(1).and_then(Form::name));
                            undeclared.extend(method_names(form));
                        }
                    }
                }
                Some("ns") => diagnostics.push(Diagnostic::at(
                    form.span,
                    "`ns` must be the first form in a file",
                    "",
                )),
                _ => diagnostics.push(crate::clojure::top_level(form).unwrap_or_else(|| {
                    Diagnostic::at(
                        form.span,
                        "a file can only contain definitions",
                        "this would be evaluated and discarded",
                    )
                })),
            }
        }
        // Check the other definitions too, but don't report uses of a name whose
        // definition has an error already.
        let (types, others): (Vec<_>, Vec<_>) =
            ids.iter().partition(|id| self.state.def(**id).class == Class::Type);
        let (protocols, mut others): (Vec<_>, Vec<_>) =
            others.into_iter().partition(|id| self.state.def(*id).class == Class::Protocol);
        // Nothing that uses a broken type or protocol can be checked.
        let mut changed = left_out;
        let mut result = self.define_types(&types).map(|types| changed.extend(types));
        if result.is_ok() {
            self.warn_of_cycles(&types);
            result = self.define_protocols(&protocols, false).map(|_| ());
            changed.extend(protocols.iter().flat_map(|id| self.methods(*id).into_values()));
            changed.extend(&protocols);
            changed.extend(self.dynamic_types(&protocols));
        }
        let mut unimplemented = Vec::new();
        if result.is_ok() && !has_broken_type {
            others.extend(self.implement_dynamics(&protocols)?);
            for (form, scope) in implementations {
                match self.extend(scope, form, reloading) {
                    Ok(extended) => {
                        if extended.is_new {
                            changed.extend(self.methods(extended.protocol).into_values());
                        }
                        others.extend(extended.methods);
                    }
                    Err(diagnostic) => {
                        diagnostics.push(diagnostic);
                        let name = form.list().unwrap().get(1).and_then(Form::symbol);
                        unimplemented.extend(name.map(|name| format!("implement `{}`", name.name)));
                    }
                }
            }
            result = self.compile(&others, false).and_then(|types| {
                for id in types {
                    // Any use of the protocol may be for its type.
                    if let Some(Part::Implementation(protocol, _)) = self.state.def(id).part {
                        changed.extend(self.methods(protocol).into_values());
                    }
                    changed.push(id);
                }
                let errors = self.order_values(&others);
                if !errors.is_empty() {
                    return Err(errors);
                }
                let values = others
                    .iter()
                    .filter(|id| !self.state.is_function(**id) && !self.state.def(**id).is_lazy());
                let mut errors: Vec<_> =
                    values.filter_map(|id| self.check_initializer(*id)).collect();
                errors.extend(self.check_macros(&others));
                if !errors.is_empty() {
                    return Err(errors);
                }
                // With errors, none of this will be used.
                match reloading && diagnostics.is_empty() {
                    true => self.recheck_dependents(&changed, &others),
                    false => Ok(()),
                }
            });
        }
        if let Err(errors) = result {
            let unknown: Vec<_> = (undeclared.iter())
                .flat_map(|n| {
                    ["name", "type", "protocol"].map(|what| format!("unknown {what} `{n}`"))
                })
                .collect();
            // An implementation with an error isn't missing.
            let is_known = |e: &Diagnostic| {
                unknown.contains(&e.message)
                    || unimplemented.iter().any(|end| e.message.ends_with(end))
            };
            diagnostics.extend(errors.into_iter().filter(|e| !is_known(e)));
        }
        if diagnostics.is_empty() {
            return Ok(ns);
        }
        sort(&mut diagnostics);
        Err(diagnostics)
    }

    /// Records a definition in a file, which can replace an older one but not one of the file.
    fn declare_again(
        &mut self,
        scope: Scope,
        form: &Form,
        reloading: bool,
        seen: &HashSet<DefId>,
    ) -> Result<DefId> {
        let name = form.list().and_then(|items| items.get(1)).and_then(Form::name);
        let old = name.and_then(|name| self.state.namespaces[scope.ns].defs.get(name));
        let redefine = reloading && !old.is_some_and(|old| seen.contains(old));
        self.declare(scope, form, redefine)
    }

    /// Applies an `ns` form, returning the namespace's name.
    pub(super) fn ns_form(&mut self, form: &Form, expected: Option<&str>) -> Result<String> {
        let items = form.list().unwrap();
        let Some(name) = items.get(1).and_then(Form::name) else {
            return Err(one(Diagnostic::at(form.span, "`ns` needs a name", "")));
        };
        if let Some(expected) = expected.filter(|e| *e != name) {
            let message = format!("expected the namespace `{expected}`");
            return Err(one(Diagnostic::at(
                items[1].span,
                message,
                "the file's path decides its name",
            )));
        }
        if always_visible(name).is_some() && self.state.library > 0 {
            let message = format!("the namespace `{name}` belongs to Abel");
            return Err(one(Diagnostic::at(items[1].span, message, "choose another name")));
        }
        if self.loading.is_empty() {
            self.loading.push((name.to_owned(), None));
        }
        let mut aliases = BTreeMap::new();
        let mut refers = BTreeMap::new();
        let mut diagnostics = Vec::new();
        for clause in &items[2..] {
            if matches!(clause.kind, Kind::String(_)) {
                continue;
            }
            let specs = match clause.list() {
                Some([first, specs @ ..]) if matches!(&first.kind, Kind::Keyword(k) if *k.name == *"require") => {
                    specs
                }
                _ => {
                    diagnostics.push(crate::clojure::clause(clause));
                    continue;
                }
            };
            for spec in specs {
                if let Err(errors) = self.require_spec(spec, &mut aliases, &mut refers) {
                    diagnostics.extend(errors);
                }
            }
        }
        if !diagnostics.is_empty() {
            return Err(diagnostics);
        }
        let namespace = self.state.namespaces.entry(name.to_owned()).or_default();
        (namespace.aliases, namespace.refers) = (aliases, refers);
        Ok(name.to_owned())
    }

    pub(super) fn require_spec(
        &mut self,
        spec: &Form,
        aliases: &mut BTreeMap<String, String>,
        refers: &mut BTreeMap<String, DefId>,
    ) -> Result<()> {
        let (target, options) = match &spec.kind {
            Kind::Symbol(_) => (spec, &[][..]),
            Kind::Vector(items) if !items.is_empty() => (&items[0], &items[1..]),
            _ => {
                return Err(one(Diagnostic::at(spec.span, "expected `[namespace :as alias]`", "")));
            }
        };
        let interface;
        let namespace = if let Kind::String(name) = &target.kind {
            interface = self.require_interface(name, target.span)?;
            &interface
        } else {
            let Some(namespace) = target.name() else {
                return Err(one(Diagnostic::at(target.span, "expected a namespace", "")));
            };
            self.require_from(namespace, Some(target.span))?;
            namespace
        };
        aliases.insert(namespace.to_owned(), namespace.to_owned());
        if options.len() % 2 == 1 {
            let span = options.last().unwrap().span;
            return Err(one(Diagnostic::at(span, "this option has no value", "")));
        }
        for option in options.chunks(2) {
            let (key, value) = (&option[0], &option[1]);
            match (&key.kind, &value.kind) {
                (Kind::Keyword(k), Kind::Symbol(alias)) if *k.name == *"as" => {
                    let old = aliases.insert(alias.to_string(), namespace.to_owned());
                    if old.is_some_and(|old| old != namespace) {
                        let message = format!("the alias `{alias}` is already used");
                        return Err(one(Diagnostic::at(value.span, message, "")));
                    }
                }
                (Kind::Keyword(k), Kind::Vector(names)) if *k.name == *"refer" => {
                    for name in names {
                        let text = name.to_string();
                        let Some(id) = self.state.namespaces[namespace].defs.get(&text) else {
                            let message = format!("`{namespace}` has no `{text}`");
                            let diagnostic = Diagnostic::at(name.span, message, "");
                            let namespace = &self.state.namespaces[namespace];
                            return Err(one(match namespace.unsupported.get(&text) {
                                Some(reason) => diagnostic.note(reason),
                                None => diagnostic,
                            }));
                        };
                        self.state.note_def(name.span, &text, *id);
                        if refers.insert(text.clone(), *id).is_some_and(|old| old != *id) {
                            let message = format!("`{text}` is already referred");
                            return Err(one(Diagnostic::at(name.span, message, "")));
                        }
                    }
                }
                _ => {
                    let message = "expected `:as alias` or `:refer [names]`";
                    return Err(one(Diagnostic::at(key.span, message, "")));
                }
            }
        }
        Ok(())
    }
}
