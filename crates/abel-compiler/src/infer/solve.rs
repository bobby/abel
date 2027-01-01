//! Requirements that can only be checked once more is known about a type, and what is decided at
//! the end: defaults, type variables, and errors for what is still open.

use super::*;
use crate::state::INSIDE;

impl<'a> Engine<'a> {
    /// Checks a requirement now if possible, and otherwise later.
    pub(super) fn require(&mut self, pending: Pending<'a>) {
        if !self.try_solve(&pending) {
            self.pending.push(pending);
        }
    }

    /// Checks what it can of the requirements that are still open.
    pub(super) fn solve(&mut self) {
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
    pub(super) fn try_solve(&mut self, pending: &Pending<'a>) -> bool {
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
            Pending::Try { value, value_span, ret, convert, head, result, stops } => {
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
                if let Some(user) = stops {
                    // Nothing else says what a failure that isn't returned could have been.
                    let parts = [Some(success), error].into_iter().flatten();
                    self.endless.extend(parts.map(|ty| (user, ty)));
                }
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
    pub(super) fn comparable(&self, ty: Ty, op: Op) -> Option<bool> {
        let is_any = op.is_equality() || op == Op::Readable;
        match self.shape(ty) {
            Shape::Any | Shape::Suspension => None,
            Shape::Scalar(mask) => Some(is_any || mask.meet(Mask::ORDERED).is_some()),
            Shape::Con(Con::String, _) => Some(true),
            Shape::Con(con, parts) if is_any => match con {
                Con::Fn => Some(false),
                Con::Atom | Con::Weak => Some(op != Op::Readable),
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
    pub(super) fn lacks(&self, named: &Arc<Named>, op: Op) -> bool {
        let params = (0..self.state.type_def(named.id).params as u32).map(Type::Var);
        let ty = Type::new(Con::Named(named.clone()), params);
        match op {
            Op::Readable => Layouts::new(self.state).is_unreadable(&ty),
            _ => Layouts::new(self.state).has_function(&ty),
        }
    }

    pub(super) fn case_pattern(&mut self, value: Ty, pattern: &'a Pattern) -> bool {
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
            let message = match name == INSIDE {
                true => format!("expected an `Option` or `Result`, found {found}"),
                false => format!("{found} has no case `{name}`"),
            };
            let mut diagnostic = Diagnostic::at(*name_span, message, "");
            if let Shape::Con(con, _) = &shape
                && name != INSIDE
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
        if let Con::Named(named) = &con {
            self.state.note_case(*name_span, name, self.state.type_def(named.id).def);
        }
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
    pub(super) fn deref(&mut self, pending: &Pending<'a>) {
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

    /// Chooses types for numbers that nothing decided, and reports what is still
    /// unknown.
    pub(super) fn settle(&mut self) {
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
    pub(super) fn free(&self, index: usize) -> Vec<Ty> {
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

    pub(super) fn collect(&self, ty: Ty, all: &mut Vec<Ty>) {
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
    pub(super) fn generalize(&mut self) -> Vec<Option<Generic>> {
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
    pub(super) fn undecided(&self, ty: Ty) -> Vec<Ty> {
        let mut all = Vec::new();
        self.collect(ty, &mut all);
        all.retain(|ty| *self.shape(*ty) != Shape::Suspension);
        all
    }

    /// The requirements on types that some variables are part of.
    pub(super) fn needs_of(&self, vars: &[Ty]) -> Vec<Need> {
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
    pub(super) fn closed_needs(&self) -> Vec<Need> {
        let closed = self.needs.iter().filter(|(ty, ..)| self.undecided(*ty).is_empty());
        let need = |(ty, protocol, why): &(Ty, Arc<ProtocolName>, Chain)| Need {
            protocol: protocol.clone(),
            ty: self.complete(*ty),
            why: why.clone(),
        };
        closed.map(need).collect()
    }

    /// Checks that the variables in annotations stand for any type, as they say.
    pub(super) fn check_vars(&mut self, index: usize) {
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
    pub(super) fn general(&self, ty: Ty, vars: &[Ty]) -> Type {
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
    pub(super) fn try_type(&mut self, ty: Ty) {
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

    /// Reports a requirement on a type that nothing decided.
    pub(super) fn unsolved(&mut self, pending: Pending) {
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

    pub(super) fn default(&mut self, ty: Ty, kept: &[Ty], span: Span, what: &str) {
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
}
