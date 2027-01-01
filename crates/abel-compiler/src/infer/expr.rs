//! The type of each kind of expression.

use super::*;

impl<'a> Engine<'a> {
    pub(super) fn expr(&mut self, expr: &'a Expr) -> Ty {
        let ty = self.expr_type(expr);
        if let Some(literal) = literal(expr) {
            self.types[self.current].literals.push((expr.id, literal));
        }
        self.types[self.current].exprs[expr.id] = ty;
        self.types[self.current].spans[expr.id] = Some(expr.span);
        ty
    }

    pub(super) fn call(&mut self, args: &'a [Expr], params: &[Ty]) {
        for (arg, param) in args.iter().zip(params) {
            self.expect(arg, *param);
        }
    }

    /// The type of an expression, if that was written or belongs to an earlier definition. It
    /// doesn't depend on what was inferred so far.
    fn written_type(&self, expr: &Expr) -> Option<Type> {
        let is_member = |id: &DefId| self.inputs.iter().any(|input| input.id == Some(*id));
        match &expr.kind {
            ExprKind::Local(local) => {
                let local = &self.inputs[self.current].body.locals[local.0 as usize];
                local.annotation.as_ref().map(|annotation| annotation.ty.clone())
            }
            ExprKind::Ascribe(annotation, _) => Some(annotation.ty.clone()),
            ExprKind::Value(id) if !is_member(id) => Some(self.state.value_type(*id).clone()),
            ExprKind::CallDef(id, _) if !is_member(id) && self.state.generic(*id).is_none() => {
                Some(self.state.signature(*id).ret.clone())
            }
            ExprKind::Update(record, _) => self.written_type(record),
            ExprKind::Make(Maker::Case(id, _), ..) => Some(self.state.type_of_def(*id)),
            ExprKind::Field(record, name, _) => {
                self.written_field(&self.written_type(record)?, name)
            }
            _ => None,
        }
    }

    /// The declared type of a record's field.
    fn written_field(&self, record: &Type, name: &str) -> Option<Type> {
        let Type::Con(Con::Named(named), args) = record else { return None };
        let TypeKind::Record(fields) = &self.state.type_def(named.id).kind else { return None };
        let field = fields.iter().find(|field| field.name == name)?;
        Some(field.ty.substitute(args))
    }

    /// Infers values for the parameters of a function or loop in an input.
    fn call_locals(&mut self, index: usize, params: &[LocalId], args: &'a [Expr]) {
        let inputs = self.inputs;
        for (arg, param) in args.iter().zip(params) {
            let param = param.0 as usize;
            let ty = self.types[index].locals[param];
            match &inputs[index].body.locals[param].annotation {
                Some(annotation) => self.declared(arg, ty, &annotation.ty),
                None => self.expect(arg, ty),
            }
        }
    }

    /// Infers what a function returns or a name is bound to. It is converted only to a type
    /// that is `declared`, since others may depend on what was visited first.
    pub(super) fn produce(&mut self, expr: &'a Expr, ty: Ty, declared: Option<&Type>) {
        if let Some(declared) = declared {
            return self.declared(expr, ty, declared);
        }
        let found = self.expr(expr);
        self.unify(found, ty, result_span(expr));
    }

    pub(super) fn expr_type(&mut self, expr: &'a Expr) -> Ty {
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
                    let (ret, used) = (types.returns[0], types.suspensions[0]);
                    let target = Target::Function(index, 0);
                    self.called(target, &inputs[index].name, used, expr.span);
                    self.types[current].calls.insert(expr.id, used);
                    self.call_locals(index, &inputs[index].body.functions[0].params, args);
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
                let params = &function.params;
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
                self.call_locals(current, params, args);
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
                    self.compare_items(item, "#{}", items.first(), expr.span);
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
                self.compare_items(key, "{}", entries.first(), expr.span);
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
                let written = self.written_type(record);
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
                    match written.as_ref().and_then(|ty| self.written_field(ty, name)) {
                        // The field is known by now.
                        Some(declared) if *self.shape(result) != Shape::Any => {
                            self.declared(value, result, &declared);
                        }
                        _ => self.awaited_type(value, result),
                    }
                }
                ty
            }
            ExprKind::Match(value, arms, _) => {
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
            ExprKind::Try(value, convert, head, stop) => {
                let ty = self.expr(value);
                let convert = convert.as_ref().map(|(local, converted)| {
                    let error = self.types[current].locals[local.0 as usize];
                    (error, self.expr(converted))
                });
                let ret = match stop {
                    Some((local, _)) => self.types[current].locals[local.0 as usize],
                    None => self.types[current].returns[self.around(self.function)],
                };
                let (result, value_span) = (self.any(), result_span(value));
                self.require(Pending::Try {
                    value: ty,
                    value_span,
                    ret,
                    convert,
                    head: *head,
                    result,
                    stops: stop.as_ref().map(|_| current),
                });
                if let Some((_, stop)) = stop {
                    let stopped = self.expr(stop);
                    self.unify(stopped, result, value_span);
                }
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
                self.condition(condition, *head);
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
                self.call_locals(current, params, args);
                // `recur` never produces a value, so it fits wherever the loop's
                // result does.
                self.types[current].loops[id]
            }
            ExprKind::Ascribe(annotation, inner) => {
                let expected =
                    self.annotated(&Some(annotation.clone()), &self.types[current].vars.clone());
                self.declared(inner, expected, &annotation.ty);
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
                self.declared(value, ty, state.value_type(*held));
                ty
            }
            ExprKind::Bound(id, value) => {
                let (state, def) = (self.state, self.state.def(*id));
                let ty = state.value_type(*id);
                let to = self.fixed(ty, def.span, format!("`{}` is `{ty}`", def.name));
                self.declared(value, to, ty);
                to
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
    pub(super) fn around(&self, mut function: usize) -> usize {
        while let Some(around) = self.inputs[self.current].body.functions[function].leaves {
            function = around;
        }
        function
    }

    pub(super) fn bindings(&mut self, bindings: &'a [(LocalId, Expr)]) {
        for (local, value) in bindings {
            let ty = self.types[self.current].locals[local.0 as usize];
            let local = &self.inputs[self.current].body.locals[local.0 as usize];
            self.produce(value, ty, local.annotation.as_ref().map(|annotation| &annotation.ty));
            // Locals without a name come from the compiler.
            if local.annotation.is_none() && !local.name.is_empty() {
                self.name_literal(value, ty);
            }
        }
    }

    /// Points at `span` as the reason for a type that is known but has none.
    pub(super) fn explain(&mut self, ty: Ty, span: Span, what: &str) {
        if let (root, shape, None) = self.root(ty)
            && shape.is_decided()
        {
            let text = format!("{what} {}", self.describe(shape));
            self.nodes[root.0] = Node::Root(shape.clone(), Some(Reason { span, text }));
        }
    }

    pub(super) fn call_value(&mut self, span: Span, callee: &'a Expr, args: &'a [Expr]) -> Ty {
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
                match self.written_type(callee) {
                    Some(Type::Con(Con::Fn, declared)) => {
                        for ((arg, param), declared) in args.iter().zip(params).zip(declared.iter())
                        {
                            self.declared(arg, *param, declared);
                        }
                    }
                    _ => self.call(args, params),
                }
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
    pub(super) fn maker(&mut self, maker: Maker, count: usize, span: Span) -> (Ty, Vec<FieldTy>) {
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
    pub(super) fn case_fields(&mut self, ty: Ty, case: usize) -> Vec<FieldTy> {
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
    pub(super) fn explain_fields(&mut self, fields: &[FieldTy], name: &str) -> Vec<Ty> {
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

    pub(super) fn pattern(&mut self, pattern: &'a Pattern, ty: Ty) {
        self.types[self.current].exprs[pattern.id] = ty;
        self.types[self.current].spans[pattern.id] = Some(pattern.span);
        let span = pattern.span;
        let literal = match &pattern.kind {
            PatternKind::Any => return,
            PatternKind::Bind(local) => {
                let local = self.types[self.current].locals[local.0 as usize];
                return self.unify(ty, local, span);
            }
            PatternKind::Unit => self.scalar(Prim::Unit, span, "this is `unit`"),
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

    pub(super) fn condition(&mut self, condition: &'a Expr, head: Span) {
        let ty = self.expr(condition);
        let reason = Reason { span: head, text: "this needs a condition".into() };
        self.narrow(ty, Mask::of(Prim::Bool), reason, result_span(condition));
    }

    /// Requires that what a set or a map finds its items by can be compared.
    pub(super) fn compare_items(
        &mut self,
        ty: Ty,
        name: &'static str,
        first: Option<&Expr>,
        head: Span,
    ) {
        let span = first.map_or(head, result_span);
        self.require(Pending::Compare { ty, op: Op::Eq, name, head, span });
    }

    /// Requires that all parts of a literal have one type.
    pub(super) fn items(&mut self, items: impl Iterator<Item = &'a Expr>, ty: Ty, what: &str) {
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

    /// An operation whose operands or result have parts.
    pub(super) fn heap_op(&mut self, op: Op, name: &'a str, head: Span, args: &'a [Expr]) -> Ty {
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
                // What comes first decides what the others are.
                match i {
                    0 => self.expect(arg, param),
                    _ => self.awaited_type(arg, param),
                }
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

    pub(super) fn instantiate(
        &mut self,
        scheme: &Scheme,
        var: &mut Vars,
        name: &str,
        head: Span,
    ) -> Ty {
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
            Scheme::Weak(inner) => (Con::Weak, inner),
        };
        let inner = self.instantiate(inner, var, name, head);
        let text = match con {
            Con::Array => format!("`{name}` needs an array"),
            Con::Atom => format!("`{name}` needs an atom"),
            Con::Weak => format!("`{name}` needs a weak reference"),
            _ => format!("`{name}` returns an `Option`"),
        };
        self.new_type(Shape::Con(con, vec![inner]), Some(Reason { span: head, text }))
    }

    pub(super) fn op(
        &mut self,
        expr: &'a Expr,
        op: Op,
        name: &'a str,
        head: Span,
        args: &'a [Expr],
    ) -> Ty {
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

    /// Starts a use of a generic function, returning new types for its variables.
    pub(super) fn instantiate_vars(
        &mut self,
        expr: &'a Expr,
        id: DefId,
        generic: &Generic,
    ) -> Vec<Ty> {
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
}
