//! Produces typed code once every type is known.

use super::*;

/// Binds locals one after another around `body`.
pub(super) fn let_all(bindings: Vec<(LocalId, ir::Expr)>, body: ir::Expr) -> ir::Expr {
    bindings.into_iter().rev().fold(body, |body, (local, value)| {
        let (ty, span) = (body.ty.clone(), body.span);
        ir::Expr::new(ty, span, ir::ExprKind::Let(local, Box::new(value), Box::new(body)))
    })
}

/// Whether a flag is there, in a local with a value of flags.
pub(super) fn flag(local: LocalId, bits: Prim, index: usize, span: Span) -> ir::Expr {
    let ty = Type::from(bits);
    let place = ir::Place::new(local, vec![(0, 0)]);
    let all = ir::Expr::new(ty.clone(), span, ir::ExprKind::Project(place));
    let mask = ir::Expr::new(ty.clone(), span, ir::ExprKind::Int(1 << index));
    let bit = ir::Expr::new(ty.clone(), span, ir::ExprKind::Op(Op::BitAnd, vec![all, mask]));
    let zero = ir::Expr::new(ty, span, ir::ExprKind::Int(0));
    ir::Expr::new(Prim::Bool.into(), span, ir::ExprKind::Op(Op::Ne, vec![bit, zero]))
}

/// A value of flags, given whether each is there.
pub(super) fn make_flags(ty: &Type, bits: Prim, values: Vec<ir::Expr>, span: Span) -> ir::Expr {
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

impl<'a> Engine<'a> {
    /// The text that `str` uses for a value.
    pub(super) fn text_of(&mut self, value: ir::Expr) -> ir::Expr {
        let name = match &value.ty {
            Type::Con(Con::String, _) => return value,
            Type::Prim(Prim::Char) => "char-text",
            _ => "pr-str",
        };
        let span = value.span;
        self.library_call(name, vec![value], Type::string(), span)
    }

    /// The function that a use of a definition calls: itself, or a specialized version.
    pub(super) fn callee(&mut self, expr: &Expr, id: DefId) -> ir::Callee {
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
    pub(super) fn instance(&mut self, id: DefId, args: Vec<Type>) -> ir::Callee {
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

    /// The final type, once everything is decided.
    pub(super) fn complete(&self, ty: Ty) -> Type {
        match self.shape(ty) {
            Shape::Any | Shape::Items(..) => unreachable!("`settle` decides every type"),
            Shape::Suspension => Type::suspension(false),
            Shape::Scalar(mask) => mask.single().unwrap().into(),
            Shape::Con(con, parts) => {
                Type::Con(con.clone(), parts.iter().map(|part| self.complete(*part)).collect())
            }
        }
    }

    pub(super) fn output(&mut self) -> Output {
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
                is_library: false,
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
        let code = ir::Code {
            functions,
            locals: std::mem::take(&mut self.locals),
            names: body.locals.iter().map(|local| local.name.clone()).collect(),
            declared: std::mem::take(&mut self.declared),
        };
        let suspension = self.why(self.current, 0, &mut Vec::new());
        Output { signature, code, suspension }
    }

    /// Reports a task whose failure nobody could see.
    pub(super) fn check_ignored(&mut self, expr: &ir::Expr) {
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

    pub(super) fn lower_all(&mut self, exprs: &'a [Expr]) -> Vec<ir::Expr> {
        exprs.iter().map(|e| self.lower(e)).collect()
    }

    pub(super) fn new_local(&mut self, ty: &Type) -> LocalId {
        self.locals.push(ty.clone());
        LocalId(self.locals.len() as u32 - 1)
    }

    pub(super) fn read(&self, local: LocalId, span: Span) -> ir::Expr {
        let ty = self.locals[local.0 as usize].clone();
        ir::Expr::new(ty, span, ir::ExprKind::Local(local, ir::Use::Copy))
    }

    /// Puts a value in a local, unless it is one already, for `body` to look into.
    pub(super) fn with_local(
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
    pub(super) fn captures(&self, index: usize, span: Span) -> Vec<ir::Expr> {
        let captures = &self.inputs[self.current].body.functions[index].captures;
        captures.iter().map(|local| self.read(*local, span)).collect()
    }

    /// Marks a call of a function by name if it may suspend.
    pub(super) fn awaited(&self, expr: &Expr, call: ir::ExprKind, ty: &Type) -> ir::ExprKind {
        let used = self.types[self.current].calls[&expr.id];
        let suspends = self.complete(used) == Type::suspension(true);
        suspend::await_if(suspends, call, ty, expr.span)
    }

    /// Reads a dynamic definition, which `binding` may have bound.
    fn dynamic_value(&mut self, id: DefId, ty: Type, span: Span) -> ir::Expr {
        let own = || ir::Expr::new(ty.clone(), span, ir::ExprKind::Value(id, ir::Use::Copy));
        let prim = |prim: Prim, kind| ir::Expr::new(prim.into(), span, kind);
        let key = prim(Prim::U64, ir::ExprKind::Int(self.state.bound_key(id).into()));
        let found = self.library_call("bound-or", vec![key, own()], ty.clone(), span);
        let binds = prim(Prim::Bool, ir::ExprKind::Op(Op::Binds(Some(id)), Vec::new()));
        let kind = ir::ExprKind::If(Box::new(binds), Box::new(found), Box::new(own()));
        ir::Expr::new(ty.clone(), span, kind)
    }

    /// Lowers an expression without converting its value.
    pub(super) fn lower_value(&mut self, expr: &'a Expr) -> ir::Expr {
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
            ExprKind::Value(id) if self.state.def(*id).is_dynamic => {
                return self.dynamic_value(*id, ty, span);
            }
            ExprKind::Value(id) => ir::ExprKind::Value(*id, ir::Use::Copy),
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
                let place = ir::Place::new(local, vec![(0, index)]);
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
                            let place = ir::Place::new(local, vec![(0, i)]);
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
            ExprKind::Match(value, arms, is_let) => self
                .with_local(value, |this, local| this.lower_match(local, arms, *is_let, &ty, span)),
            ExprKind::Try(value, convert, _, stop) => self.with_local(value, |this, local| {
                let (value_ty, span) = (this.locals[local.0 as usize].clone(), value.span);
                let Type::Con(con, parts) = &value_ty else { unreachable!() };
                let is_option = *con == Con::Option;
                let project = |case: usize, part: &Type| {
                    let place = ir::Place::new(local, vec![(case, 0)]);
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
                let failed = match stop {
                    Some((failed, stop)) => {
                        let shown = this.locals[failed.0 as usize].clone();
                        let failure = ir::Expr::new(shown, span, failure);
                        let_all(vec![(*failed, failure)], this.lower(stop)).kind
                    }
                    None => {
                        let failure = this.leave(this.function, span, failure);
                        ir::ExprKind::Return(Box::new(failure))
                    }
                };
                let success = is_option as usize;
                let place = ir::Place::new(local, Vec::new());
                let test = ir::ExprKind::Matches(place, ir::Pattern::Case(success, Vec::new()));
                let kind = ir::ExprKind::If(
                    Box::new(ir::Expr::new(Prim::Bool.into(), span, test)),
                    Box::new(project(success, &parts[0])),
                    Box::new(ir::Expr::new(ty.clone(), span, failed)),
                );
                ir::Expr::new(ty.clone(), span, kind)
            }),
            ExprKind::Left(value) => self.with_local(value, |this, local| {
                let Type::Con(_, parts) = this.locals[local.0 as usize].clone() else {
                    unreachable!()
                };
                let place = |path| ir::Place::new(local, path);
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
            ExprKind::Ascribe(_, inner)
            | ExprKind::Steady(inner, ..)
            | ExprKind::Bound(_, inner) => return self.lower(inner),
            ExprKind::Error => unreachable!(),
        };
        ir::Expr { ty, span, kind }
    }

    /// What a function returns so that the one around the forms that it is in returns `value`.
    pub(super) fn leave(&self, function: usize, span: Span, value: ir::ExprKind) -> ir::Expr {
        let ret = self.complete(self.types[self.current].returns[function]);
        let value = match self.inputs[self.current].body.functions[function].leaves {
            Some(around) => ir::ExprKind::Make(1, vec![self.leave(around, span, value)]),
            None => value,
        };
        ir::Expr::new(ret, span, value)
    }

    pub(super) fn lower_bindings(
        &mut self,
        bindings: &'a [(LocalId, Expr)],
    ) -> Vec<(LocalId, ir::Expr)> {
        bindings.iter().map(|(local, value)| (*local, self.lower(value))).collect()
    }

    /// Turns arms into a chain of tests, after checking that they cover every value.
    pub(super) fn lower_match(
        &mut self,
        local: LocalId,
        arms: &'a [(Pattern, Expr)],
        is_let: bool,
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
        self.diagnostics.extend(matching::check(layouts, &value_ty, &patterns, is_let, span));
        let mut result = lowered.pop().unwrap().2;
        while let Some((pattern, pattern_span, body)) = lowered.pop() {
            let place = ir::Place::new(local, Vec::new());
            let test = ir::ExprKind::Matches(place, pattern);
            let test = ir::Expr::new(Prim::Bool.into(), pattern_span, test);
            let kind = ir::ExprKind::If(Box::new(test), Box::new(body), Box::new(result));
            result = ir::Expr::new(ty.clone(), span, kind);
        }
        result
    }

    /// Lowers a pattern for the part of `local` at `path`, collecting what it binds.
    pub(super) fn lower_pattern(
        &mut self,
        pattern: &Pattern,
        ty: &Type,
        local: LocalId,
        path: &mut Vec<(usize, usize)>,
        bindings: &mut Vec<(LocalId, ir::Expr)>,
    ) -> ir::Pattern {
        let mut fields: Vec<(usize, &Pattern)> = Vec::new();
        let case = match &pattern.kind {
            // There is only one value of that type.
            PatternKind::Any | PatternKind::Unit => return ir::Pattern::Any,
            PatternKind::Bind(name) => {
                let value = match path.is_empty() {
                    true => self.read(local, pattern.span),
                    false => {
                        let place = ir::Place::new(local, path.clone());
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

    pub(super) fn int(&mut self, value: i128, ty: Prim, span: Span) -> ir::ExprKind {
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

    pub(super) fn float(&mut self, text: &str, ty: Prim, span: Span) -> ir::ExprKind {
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
