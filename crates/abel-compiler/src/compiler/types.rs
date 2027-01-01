//! Definitions of types.

use super::*;

/// The property of a type whose atoms may refer to themselves.
const CYCLIC: &str = "cyclic";

impl Compiler {
    pub(crate) fn case_conflict(
        &self,
        name: &str,
        span: Span,
        owner: DefId,
        case: usize,
    ) -> Diagnostic {
        let owner = self.state.def(owner);
        let message = format!("`{name}` is already a case of `{}`", owner.name);
        let diagnostic = Diagnostic::at(span, message, "");
        match &owner.kind {
            Some(DefKind::Type(id)) => match &self.state.type_def(*id).kind {
                TypeKind::Variant(cases) => diagnostic.label(cases[case].span, "defined here"),
                TypeKind::Record(_) => diagnostic,
            },
            _ => diagnostic,
        }
    }

    /// Gives a type definition a new identity, so that other types can refer to it before
    /// its fields are known.
    pub(super) fn declare_type(
        &mut self,
        id: DefId,
        syntax: &TypeSyntax,
        params: usize,
    ) -> std::result::Result<(), Diagnostic> {
        let def = self.state.def(id);
        let (name, ns) = (def.name.clone(), def.namespace.clone());
        let is_owned = has_mark(&def.form, OWNED);
        let kind = match syntax {
            TypeSyntax::Record(_) => TypeKind::Record(Vec::new()),
            TypeSyntax::Variant(forms) => {
                let mut cases: Vec<Case> = Vec::new();
                for form in *forms {
                    let (name, span) = (head(form).unwrap(), form.list().unwrap()[0].span);
                    if SPECIAL.contains(&name) {
                        return Err(reserved(name, span));
                    }
                    if let Some(first) = cases.iter().find(|c| c.name == name) {
                        let message = format!("duplicate case `{name}`");
                        return Err(Diagnostic::at(span, message, "")
                            .label(first.span, "first defined here"));
                    }
                    let namespace = &self.state.namespaces[&ns];
                    if let Some((owner, case)) = namespace.cases.get(name) {
                        return Err(self.case_conflict(name, span, *owner, *case));
                    }
                    if let Some(other) = namespace.defs.get(name) {
                        let message = format!("`{name}` is already defined");
                        return Err(Diagnostic::at(span, message, "")
                            .label(self.state.def(*other).span, "defined here"));
                    }
                    cases.push(Case { name: name.to_owned(), fields: Vec::new(), span });
                }
                let namespace = self.state.namespaces.get_mut(&ns).unwrap();
                for (index, case) in cases.iter().enumerate() {
                    namespace.cases.insert(case.name.clone(), (id, index));
                }
                TypeKind::Variant(cases)
            }
        };
        if let Some(DefKind::Value { ty, global, .. }) = &self.state.def(id).kind {
            self.unit.replaced.push((*global, ty.clone()));
        }
        let mut exported = None;
        if let Some(export) = self.state.def(id).export.clone() {
            let names = self.wit.export_type(&name, &export)?;
            let mut others = self.state.exported_types();
            if let Some((other, _)) =
                others.find(|(ty, found)| **found == names && self.state.type_def(*ty).def != id)
            {
                let first = self.state.def(self.state.type_def(other).def).span;
                let message = format!("`{}` is exported twice", names.1);
                return Err(Diagnostic::at(export.span, message, "").label(first, "first here"));
            }
            exported = Some(names.into());
        }
        let type_id = TypeId(self.state.types.len() as u32);
        let new = TypeDef {
            name,
            def: id,
            params,
            is_owned,
            resource: None,
            exported,
            is_flags: false,
            kind,
        };
        self.state.types.push(Arc::new(new));
        self.state.def_mut(id).kind = Some(DefKind::Type(type_id));
        Ok(())
    }

    /// Resolves the fields of declared types, returning the types that are new. One that
    /// was defined the same way before keeps its old identity.
    pub(super) fn define_types(&mut self, ids: &[DefId]) -> Result<Vec<DefId>> {
        let mut diagnostics = Vec::new();
        for id in ids {
            if let Err(errors) = self.define_type(*id) {
                diagnostics.extend(errors);
            }
        }
        for id in ids {
            if !diagnostics.is_empty() {
                break;
            }
            let ty = self.state.type_of_def(*id);
            let span = self.state.def(*id).span;
            let layouts = Layouts::new(&self.state);
            if layouts.is_endless(&ty) {
                let message = format!("`{ty}` contains itself with ever larger types");
                diagnostics.push(
                    Diagnostic::at(span, message, "")
                        .note("inside its definition, apply it to its own parameters"),
                );
                continue;
            }
            if let Some(export) = &self.state.def(*id).export
                && self.state.is_owned(&ty)
            {
                let message = format!("`{ty}` can't be exported, because it has one owner");
                diagnostics.push(
                    Diagnostic::at(export.span, message, "")
                        .note("other components share its values with this one")
                        .note("a field can hold a stream or another resource as a `Shared`"),
                );
                continue;
            }
            // A generic type has at least the size it has for numbers.
            let Type::Con(_, params) = &ty else { unreachable!() };
            let sample = ty.substitute(&vec![Prim::S64.into(); params.len()]);
            if layouts.flat(&sample).len() > MAX_FLAT {
                let message = format!("`{ty}` holds too many values");
                diagnostics
                    .push(Diagnostic::at(span, message, "").note("put some of them in an `Array`"));
            }
        }
        if !diagnostics.is_empty() {
            sort(&mut diagnostics);
            return Err(diagnostics);
        }
        let mut changed = ids.to_vec();
        if let [id] = ids
            && self.keep_same_type(*id)
        {
            changed.clear();
        }
        Ok(changed)
    }

    /// Warns of atoms that could refer to themselves, because nothing frees them then. Each is
    /// found where its type is written, or applied to its content.
    pub(super) fn warn_of_cycles(&mut self, ids: &[DefId]) {
        for id in ids {
            let def = self.state.def(*id);
            if self.state.is_library(*id) || has_mark(&def.form, CYCLIC) {
                continue;
            }
            let ty = self.state.type_of_def(*id);
            let fields: Vec<_> = match &self.state.type_def(ty.named().unwrap().id).kind {
                TypeKind::Record(fields) => fields.iter().collect(),
                TypeKind::Variant(cases) => cases.iter().flat_map(|case| &case.fields).collect(),
            };
            let head = head(&def.form).expect("it is a definition");
            for field in fields {
                let Some(atom) = self.atom_that_reaches(&field.ty, *id) else { continue };
                let message = format!("an atom in `{}` can refer to itself", field.name);
                let text = match atom == field.ty {
                    true => format!("this leads back to `{ty}`"),
                    false => format!("the `{atom}` in this leads back to `{ty}`"),
                };
                let warning = Diagnostic::at(field.span, message, text)
                    .note("nothing frees values that refer to each other in a circle")
                    .note("a `(Weak …)` in place of an `(Atom …)` doesn't keep what it refers to")
                    .note(format!("`({head} ^:{CYCLIC} {} …)` turns this warning off", def.name))
                    .warning();
                self.unit.warnings.push(warning);
            }
        }
    }

    /// An atom in a type through which it leads to a definition.
    fn atom_that_reaches(&self, ty: &Type, id: DefId) -> Option<Type> {
        let (mut seen, mut open) = (HashSet::new(), vec![ty.clone()]);
        while let Some(ty) = open.pop() {
            let Type::Con(con, parts) = &ty else { continue };
            if *con == Con::Weak || !seen.insert(ty.clone()) || !self.leads_to(&ty, id) {
                continue;
            }
            if *con == Con::Atom {
                return Some(ty);
            }
            open.extend(parts.iter().rev().cloned());
            // Others are reported at their own definitions, unless this gives them the content.
            if let Con::Named(named) = con
                && !self.state.is_library(self.state.type_def(named.id).def)
                && parts.iter().any(|part| self.leads_to(part, id))
            {
                open.extend(self.state.type_kind(&ty).iter().flat_map(|kind| kind.field_types()));
            }
        }
        None
    }

    /// Whether values of a type can refer to those that a definition is for.
    fn leads_to(&self, ty: &Type, id: DefId) -> bool {
        let (mut seen, mut open) = (HashSet::new(), vec![ty.clone()]);
        while let Some(ty) = open.pop() {
            let Type::Con(con, parts) = &ty else { continue };
            if ty.named().is_some_and(|named| self.state.type_def(named.id).def == id) {
                return true;
            }
            if *con == Con::Weak || !seen.insert(ty.clone()) {
                continue;
            }
            open.extend(parts.iter().cloned());
            open.extend(self.state.type_kind(&ty).iter().flat_map(|kind| kind.field_types()));
        }
        false
    }

    pub(super) fn define_type(&mut self, id: DefId) -> Result<()> {
        let def = self.state.def(id);
        let (ns, form, expanded) = (def.namespace.clone(), def.form.clone(), def.expanded);
        let scope = Scope { ns: &ns, expanded };
        let DefSyntax { content: Content::Type(syntax), params, .. } =
            def_syntax(&form).map_err(one)?
        else {
            unreachable!()
        };
        let (mut deps, mut diagnostics) = (BTreeSet::new(), Vec::new());
        let mut vars = params.clone();
        let mut read = |forms: &[Form]| {
            let mut fields: Vec<Field> = Vec::new();
            for form in forms {
                let Some(name) = form.name() else {
                    let label = format!("this is {}", form.describe());
                    diagnostics.push(Diagnostic::at(form.span, "expected a field's name", label));
                    continue;
                };
                if let Some(first) = fields.iter().find(|f| f.name == name) {
                    let message = format!("duplicate field `{name}`");
                    diagnostics.push(
                        Diagnostic::at(form.span, message, "")
                            .label(first.span, "first defined here"),
                    );
                }
                let ty = match annotation_form(form) {
                    Ok(Some(ty)) => {
                        parse_part(&self.state, scope, ty, &mut deps, &mut vars, Some(id))
                    }
                    Ok(None) => {
                        let message = format!("the field `{name}` needs a type");
                        Err(Diagnostic::at(form.span, message, "")
                            .note(format!("such as `^s64 {name}`, or `^a {name}` for any type")))
                    }
                    Err(diagnostic) => Err(diagnostic),
                };
                let ty = ty.unwrap_or_else(|diagnostic| {
                    diagnostics.push(diagnostic);
                    Type::UNIT
                });
                if let Err(diagnostic) = no_mark(form) {
                    diagnostics.push(diagnostic);
                }
                let modes = annotation_form(form).ok().flatten().map(Modes::read);
                let (name, modes) = (name.to_owned(), modes.unwrap_or_default());
                fields.push(Field { name, ty, modes, span: form.span });
            }
            fields
        };
        let kind = match syntax {
            TypeSyntax::Record(forms) => TypeKind::Record(read(forms)),
            TypeSyntax::Variant(forms) => {
                let case = |form: &Form| {
                    let name = &form.list().unwrap()[0];
                    let fields = read(case_fields(form));
                    Case { name: name.name().unwrap().to_owned(), fields, span: name.span }
                };
                TypeKind::Variant(forms.iter().map(case).collect())
            }
        };
        if !diagnostics.is_empty() {
            return Err(diagnostics);
        }
        let def = self.state.def_mut(id);
        def.deps = deps;
        let Some(DefKind::Type(type_id)) = def.kind else { unreachable!() };
        let name = def.name.clone();
        let (params, is_owned) = (params.len(), has_mark(&def.form, OWNED));
        let exported = self.state.type_def(type_id).exported.clone();
        self.state.types[type_id.0 as usize] = Arc::new(TypeDef {
            name,
            def: id,
            params,
            is_owned,
            resource: None,
            exported,
            is_flags: false,
            kind,
        });
        Ok(())
    }

    /// If the newest type repeats the previous definition of its name, goes back to that.
    pub(crate) fn keep_same_type(&mut self, id: DefId) -> bool {
        let Some(DefKind::Type(new_id)) = self.state.def(id).kind else { unreachable!() };
        let is_older = |ty: &&TypeId| self.state.type_def(**ty).def == id;
        let ids: Vec<_> = (0..new_id.0).map(TypeId).collect();
        let Some(old_id) = ids.iter().rev().find(is_older).copied() else { return false };
        if !self.was_current(id, old_id) {
            return false;
        }
        // The type may refer to itself.
        fn rename(ty: &Type, from: TypeId, to: TypeId) -> Type {
            let Type::Con(con, parts) = ty else { return ty.clone() };
            let con = match con {
                Con::Named(named) if named.id == from => {
                    let mut named = (**named).clone();
                    named.id = to;
                    Con::Named(Arc::new(named))
                }
                con => con.clone(),
            };
            Type::new(con, parts.iter().map(|part| rename(part, from, to)))
        }
        let params = self.state.type_def(new_id).params;
        let is_owned = self.state.type_def(new_id).is_owned;
        let same_fields = |old: &[Field], new: &[Field]| {
            old.len() == new.len()
                && (old.iter().zip(new))
                    .all(|(o, n)| o.name == n.name && o.ty == rename(&n.ty, new_id, old_id))
                && old.iter().zip(new).all(|(o, n)| o.modes == n.modes)
        };
        let same = match (&self.state.type_def(old_id).kind, &self.state.type_def(new_id).kind) {
            _ if params != self.state.type_def(old_id).params => false,
            _ if is_owned != self.state.type_def(old_id).is_owned => false,
            (TypeKind::Record(old), TypeKind::Record(new)) => same_fields(old, new),
            (TypeKind::Variant(old), TypeKind::Variant(new)) => {
                old.len() == new.len()
                    && (old.iter().zip(new))
                        .all(|(o, n)| o.name == n.name && same_fields(&o.fields, &n.fields))
            }
            _ => false,
        };
        if same {
            // Keep the new source positions.
            let mut kind = self.state.type_def(new_id).kind.clone();
            match &mut kind {
                TypeKind::Record(fields) => {
                    fields.iter_mut().for_each(|f| f.ty = rename(&f.ty, new_id, old_id));
                }
                TypeKind::Variant(cases) => {
                    for field in cases.iter_mut().flat_map(|c| &mut c.fields) {
                        field.ty = rename(&field.ty, new_id, old_id);
                    }
                }
            }
            let name = self.state.def(id).name.clone();
            let exported = self.state.type_def(new_id).exported.clone();
            self.state.types[old_id.0 as usize] = Arc::new(TypeDef {
                name,
                def: id,
                params,
                is_owned,
                resource: None,
                exported,
                is_flags: false,
                kind,
            });
            // In a file, protocols that were declared after it have types too. Nothing refers to
            // this one then.
            if new_id.0 as usize + 1 == self.state.types.len() {
                self.state.types.pop();
            }
            self.state.def_mut(id).kind = Some(DefKind::Type(old_id));
        }
        same
    }

    /// Whether a name stood for a type until the current change.
    pub(super) fn was_current(&self, id: DefId, ty: TypeId) -> bool {
        self.previous.get(&id) == Some(&ty)
    }
}
