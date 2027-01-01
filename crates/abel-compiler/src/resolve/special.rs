//! Special forms, and calls that are expanded here.

use super::*;

impl<'a> Resolver<'a> {
    /// Resolves a body with a `defer` at the end of a function. What follows that is a function
    /// of its own, which `?` can leave.
    pub(super) fn deferring(
        &mut self,
        forms: &[Form],
        span: Span,
        target: Option<&Target>,
        body: fn(&mut Self, &[Form], Span, Option<&Target>) -> Expr,
    ) -> Option<Expr> {
        let target = target.filter(|target| target.ends)?;
        let is_defer = |form: &Form| {
            let head = form.list().and_then(|parts| parts.first());
            head.and_then(Form::symbol).and_then(core_name) == Some("defer")
        };
        let index = forms.iter().position(is_defer)?;
        let (form, rest) = (&forms[index], &forms[index + 1..]);
        let (head, cleanup) = form.list().unwrap().split_first().unwrap();
        let first: Vec<_> = forms[..index].iter().map(|form| self.expr(form, None)).collect();
        let problem = match (cleanup, rest) {
            ([], _) => {
                Some(("`defer` needs something to do", "such as `(defer (reset! busy false))`"))
            }
            (_, []) => Some((
                "nothing follows this `defer`",
                "it runs when what follows it in the body has ended",
            )),
            _ => None,
        };
        if let Some((message, note)) = problem {
            self.diagnostics.push(Diagnostic::at(form.span, message, "").note(note));
            return Some(self.new_expr(form.span, ExprKind::Error));
        }
        let target = Target { is_deferred: true, ..target.clone() };
        let (rest, is_left) =
            self.inner("defer", span, |this| body(this, rest, span, Some(&target)));
        let (cleanup, leaves) = self.inner("defer", form.span, |this| {
            let body = this.body(cleanup, form.span, None);
            let body = ExprKind::Steady(Box::new(body), head.span, Steady::Defer);
            let body = this.new_expr(form.span, body);
            let unit = this.new_expr(form.span, ExprKind::Unit);
            this.new_expr(form.span, ExprKind::Do(vec![body], Box::new(unit)))
        });
        if leaves {
            let message = "`?` can't be used in `defer`";
            let diagnostic = Diagnostic::at(form.span, message, "")
                .note("the function already has its result when this runs");
            self.diagnostics.push(diagnostic);
        }
        let functions =
            [rest, cleanup].map(|index| self.new_expr(form.span, ExprKind::LocalFunction(index)));
        let call = ExprKind::Op(Op::Finally, "defer".into(), form.span, functions.into());
        let mut last = self.new_expr(form.span, call);
        if is_left {
            last = self.new_expr(form.span, ExprKind::Left(Box::new(last)));
        }
        if first.is_empty() {
            return Some(last);
        }
        Some(self.new_expr(span, ExprKind::Do(first, Box::new(last))))
    }

    /// Splits a binding vector into names and values.
    pub(super) fn pairs<'f>(
        &mut self,
        form: &Form,
        args: &'f [Form],
        what: &str,
    ) -> Option<(Vec<Pair<'f>>, &'f [Form])> {
        let diagnostic = match args.split_first() {
            Some((Form { kind: Kind::Vector(items), .. }, body)) if items.len() % 2 == 0 => {
                return Some((items.chunks(2).map(|pair| (&pair[0], &pair[1])).collect(), body));
            }
            Some((Form { kind: Kind::Vector(items), .. }, _)) => {
                Diagnostic::at(items.last().unwrap().span, "this binding has no value", "")
            }
            _ => Diagnostic::at(form.span, format!("`{what}` needs a vector of bindings"), ""),
        };
        self.diagnostics.push(diagnostic);
        None
    }

    pub(super) fn special(
        &mut self,
        form: &Form,
        name: &str,
        head: Span,
        args: &[Form],
        target: Option<&Target>,
    ) -> ExprKind {
        match name {
            "do" => self.body(args, form.span, target).kind,
            "if" => {
                let [condition, then, other] = args else {
                    return self.report(Diagnostic::at(
                        form.span,
                        "`if` needs a condition and two branches",
                        format!("found {} forms", args.len()),
                    ));
                };
                let condition = self.expr(condition, None);
                let then = self.expr(then, target);
                let other = self.expr(other, target);
                ExprKind::If(Box::new(condition), Box::new(then), Box::new(other), head)
            }
            "when" => {
                let Some((condition, body)) = args.split_first() else {
                    return self.report(Diagnostic::at(form.span, "`when` needs a condition", ""));
                };
                let condition = self.expr(condition, None);
                let then = self.then_unit(body, form.span, target);
                let other = self.new_expr(form.span, ExprKind::Unit);
                ExprKind::If(Box::new(condition), Box::new(then), Box::new(other), head)
            }
            "match" => {
                let Some((value, arms)) = args.split_first() else {
                    return self.report(Diagnostic::at(form.span, "`match` needs a value", ""));
                };
                let value = self.expr(value, None);
                if arms.is_empty() {
                    return self.report(Diagnostic::at(form.span, "`match` needs cases", ""));
                }
                if arms.len() % 2 == 1 {
                    let span = arms.last().unwrap().span;
                    return self.report(Diagnostic::at(span, "this pattern has no result", ""));
                }
                let arms = (arms.chunks(2))
                    .map(|arm| self.arm(&arm[0], &arm[1..], arm[1].span, target))
                    .collect();
                ExprKind::Match(Box::new(value), arms)
            }
            "if-let" | "when-let" => {
                let Some((pairs, body)) = self.pairs(form, args, name) else {
                    return ExprKind::Error;
                };
                let ([(pattern, value)], true) =
                    (&pairs[..], name == "when-let" || body.len() == 2)
                else {
                    let message = match name {
                        "if-let" => "`if-let` needs one binding and two branches",
                        _ => "`when-let` needs one binding",
                    };
                    return self.report(Diagnostic::at(form.span, message, ""));
                };
                let value = self.expr(value, None);
                let scope = self.scope.len();
                let inner = self.pattern(pattern);
                let then = match name {
                    "if-let" => self.expr(&body[0], target),
                    _ => self.then_unit(body, form.span, target),
                };
                self.scope.truncate(scope);
                let other = match name {
                    "if-let" => self.expr(&body[1], target),
                    _ => self.new_expr(form.span, ExprKind::Unit),
                };
                self.exprs += 2;
                let some = PatternKind::Case("some".into(), head, Some(Maker::Some), vec![inner]);
                let some = Pattern { id: self.exprs - 1, span: pattern.span, kind: some };
                let any = Pattern { id: self.exprs - 2, span: form.span, kind: PatternKind::Any };
                ExprKind::Match(Box::new(value), vec![(some, then), (any, other)])
            }
            "?" => {
                let (value, convert) = match args {
                    [value] => (value, None),
                    [value, convert] => (value, Some(convert)),
                    _ => {
                        let message = "`?` needs a value, and possibly a function for its error";
                        return self.report(Diagnostic::at(form.span, message, ""));
                    }
                };
                // It returns from the function around the forms that it is in.
                let forms = self.active.iter().rev().take_while(|f| self.inner.contains_key(f));
                let forms: Vec<_> = forms.copied().collect();
                let is_outside = self.is_value && self.active.len() == 1 + forms.len();
                if is_outside && !self.at_prompt {
                    self.expr(value, None);
                    return self.report(Diagnostic::at(
                        form.span,
                        "`?` can only be used in a function",
                        "there is nothing to return from",
                    ));
                }
                if !is_outside {
                    self.inner.extend(forms.into_iter().map(|form| (form, true)));
                }
                let value = self.expr(value, None);
                let convert = convert.map(|convert| {
                    let scope = self.scope.len();
                    let local = self.new_local("(error)", convert.span, None);
                    self.scope.push(("(error)".into(), Binding::Local(local)));
                    let symbol = Symbol { namespace: None, name: "(error)".into() };
                    let error = Form::new(Kind::Symbol(symbol), convert.span);
                    let call = Kind::List([convert.clone(), error].into_iter().collect());
                    let call = self.expr(&Form::new(call, convert.span), None);
                    self.scope.truncate(scope);
                    (local, Box::new(call))
                });
                // At the prompt, a failure is shown instead of returned.
                let stop = is_outside.then(|| {
                    let local = self.new_local("(failure)", form.span, None);
                    let failure = self.new_expr(form.span, ExprKind::Local(local));
                    let text = self.library_call(form.span, "pr-str", vec![failure]);
                    (local, Box::new(self.library_call(form.span, "stop-here", vec![text])))
                });
                ExprKind::Try(Box::new(value), convert, head, stop)
            }
            "and" | "or" => {
                let Some((first, rest)) = args.split_first() else {
                    return ExprKind::Bool(name == "and");
                };
                let first_expr = self.expr(first, None);
                let Some(_) = rest.first() else {
                    // Still require a `bool`.
                    let constant = self.new_expr(first.span, ExprKind::Bool(true));
                    let other = self.new_expr(first.span, ExprKind::Bool(false));
                    return ExprKind::If(
                        Box::new(first_expr),
                        Box::new(constant),
                        Box::new(other),
                        head,
                    );
                };
                let kind = self.special(form, name, head, rest, None);
                let rest = self.new_expr(rest[0].span.to(rest[rest.len() - 1].span), kind);
                let constant = self.new_expr(first.span, ExprKind::Bool(name == "or"));
                let (then, other) = if name == "and" { (rest, constant) } else { (constant, rest) };
                ExprKind::If(Box::new(first_expr), Box::new(then), Box::new(other), head)
            }
            "cond" => {
                let [condition, value, rest @ ..] = args else {
                    let diagnostic = match args {
                        [] => {
                            Diagnostic::at(form.span, "`cond` must end with an `:else` branch", "")
                        }
                        _ => Diagnostic::at(args[0].span, "this `cond` branch has no value", ""),
                    };
                    return self.report(diagnostic);
                };
                if matches!(&condition.kind, Kind::Keyword(k) if *k.name == *"else") {
                    let value = self.expr(value, target);
                    if let Some(extra) = rest.first() {
                        return self.report(Diagnostic::at(
                            extra.span,
                            "nothing can follow `:else`",
                            "",
                        ));
                    }
                    return value.kind;
                }
                let condition = self.expr(condition, None);
                let value = self.expr(value, target);
                let kind = self.special(form, name, head, rest, target);
                let rest = self.new_expr(rest.first().map_or(form.span, |f| f.span), kind);
                ExprKind::If(Box::new(condition), Box::new(value), Box::new(rest), head)
            }
            "let" | "loop" => {
                let Some((pairs, body)) = self.pairs(form, args, name) else {
                    return ExprKind::Error;
                };
                let scope = self.scope.len();
                let mut bindings = Vec::new();
                for (binding, value) in pairs {
                    let is_fn =
                        value.list().and_then(|l| l.first()).and_then(Form::name) == Some("fn");
                    let Some(local_name) = self.binding_name(binding) else {
                        self.expr(value, None);
                        continue;
                    };
                    if is_fn && name == "let" {
                        if let Err(diagnostic) = no_mark(binding) {
                            self.diagnostics.push(diagnostic);
                        }
                        if let Some(index) = self.fn_form(value, local_name) {
                            self.name_function(index, local_name, binding.span);
                            self.scope.push((local_name.to_owned(), Binding::Lambda(index)));
                        }
                        continue;
                    }
                    let annotation = self.annotation(binding);
                    let value = self.expr(value, None);
                    let local = self.new_local(local_name, binding.span, annotation);
                    self.scope.push((local_name.to_owned(), Binding::Local(local)));
                    bindings.push((local, value));
                }
                let kind = if name == "let" {
                    let body = self.body(body, form.span, target);
                    ExprKind::Let(bindings, Box::new(body))
                } else {
                    self.loops += 1;
                    let id = self.loops - 1;
                    let params: Vec<_> = bindings.iter().map(|(local, _)| *local).collect();
                    let ends = target.is_some_and(|target| target.ends);
                    let target = Target { id, params: params.clone(), ends, is_deferred: false };
                    let body = self.body(body, form.span, Some(&target));
                    ExprKind::Loop(id, params, bindings, Box::new(body))
                };
                self.scope.truncate(scope);
                kind
            }
            "recur" => {
                let args = self.args(args);
                let Some(target) = target else {
                    return self.report(
                        Diagnostic::at(
                            form.span,
                            "`recur` isn't in tail position",
                            "more work follows this",
                        )
                        .note("`recur` must be the last thing a `loop` or function does"),
                    );
                };
                if target.is_deferred {
                    let message = "`recur` can't go back over a `defer`";
                    return self
                        .report(Diagnostic::at(form.span, message, "").note(
                            "each round would need its own cleanup: call a function with it",
                        ));
                }
                if target.params.len() != args.len() {
                    let message = format!(
                        "`recur` needs {}, found {}",
                        count(target.params.len(), "value"),
                        args.len()
                    );
                    return self.report(Diagnostic::at(form.span, message, ""));
                }
                self.used_loops.insert(target.id);
                ExprKind::Recur(target.id, target.params.clone(), args)
            }
            "defer" => self
                .report(Diagnostic::at(form.span, "`defer` can't be used here", "").note(
                "it is for the body of a function, where what follows it is the last thing that \
                     the function does",
            )),
            "fn" => {
                let Some(index) = self.fn_form(form, "fn") else { return ExprKind::Error };
                let user = *self.active.last().unwrap();
                self.captures[user].1.insert(index);
                ExprKind::LocalFunction(index)
            }
            "quote" | "syntax-quote" => self.quoted(form, name, args),
            "unquote" | "unquote-splicing" => {
                let prefix = if name == "unquote" { "~" } else { "~@" };
                let message = format!("`{prefix}` is only allowed in a syntax quote");
                self.report(Diagnostic::at(form.span, message, ""))
            }
            _ => self.report(Diagnostic::at(
                form.span,
                format!("`{name}` is only allowed at the top level"),
                "",
            )),
        }
    }

    /// A body evaluated for its effects.
    pub(super) fn then_unit(&mut self, body: &[Form], span: Span, target: Option<&Target>) -> Expr {
        if let Some(expr) = self.deferring(body, span, target, Self::then_unit) {
            return expr;
        }
        // What has no value can stay in tail position.
        if body.last().is_some_and(has_no_value) {
            return self.body(body, span, target);
        }
        let mut all: Vec<_> = body.iter().map(|form| self.expr(form, None)).collect();
        let unit = self.new_expr(span, ExprKind::Unit);
        match all.is_empty() {
            true => unit,
            false => self.new_expr(span, ExprKind::Do(std::mem::take(&mut all), Box::new(unit))),
        }
    }

    pub(super) fn builtin(
        &mut self,
        form: &Form,
        head: &Form,
        builtin: Builtin,
        args: &[Form],
        target: Option<&Target>,
    ) -> ExprKind {
        let name = shown(head);
        if let (Builtin::Assoc, [record, pairs @ ..]) = (builtin, args)
            && pairs.first().is_some_and(|key| matches!(key.kind, Kind::Keyword(_)))
        {
            let record = self.expr(record, None);
            let mut fields = Vec::new();
            for pair in pairs.chunks(2) {
                let (Some(field), [_, value]) = (field_name(&pair[0]), pair) else {
                    let message = "expected a field and its new value";
                    return self.report(Diagnostic::at(pair[0].span, message, ""));
                };
                fields.push((field, pair[0].span, self.expr(value, None)));
            }
            return ExprKind::Update(Box::new(record), fields);
        }
        if let Builtin::Swap = builtin {
            return self.swap(form, head, args);
        }
        if let Builtin::Atomic = builtin {
            let body = self.body(args, form.span, target);
            return ExprKind::Steady(Box::new(body), head.span, Steady::Atomic);
        }
        if let Builtin::Dyn = builtin {
            return self.dynamic(form, args);
        }
        if let Builtin::WithRedefs = builtin {
            return self.with_redefs(form, args);
        }
        if let Builtin::Binding = builtin {
            return self.binding(form, args);
        }
        if let Builtin::Spawn = builtin {
            // Here `?` ends only the task.
            let params = Form::new(Kind::Vector(Vec::new()), form.span);
            let index = self.lambda("spawn", None, &FnSyntax { params: &params, body: args });
            self.captures[*self.active.last().unwrap()].1.insert(index);
            let body = self.new_expr(form.span, ExprKind::LocalFunction(index));
            return self.library_call(form.span, "spawn*", vec![body]).kind;
        }
        if let Builtin::WithScope = builtin {
            return self.call_with_body(form, "with-scope*", Vec::new(), args);
        }
        if let Builtin::Par = builtin {
            return self.par(form, args, target);
        }
        if let Builtin::Select = builtin {
            return self.select(form, args, target);
        }
        if let Builtin::Assert = builtin {
            // The message is only for whoever reads the source or the explanation of a trap.
            if let Some(message) = args.get(1).filter(|a| !matches!(a.kind, Kind::String(_))) {
                let text = "the message of `assert` must be a literal string";
                return self.report(Diagnostic::at(message.span, text, ""));
            }
            if let [condition] | [condition, _] = args {
                let condition = self.expr(condition, None);
                return ExprKind::Op(Op::Assert, name.clone(), head.span, vec![condition]);
            }
            let message = format!("`{name}` needs a condition and maybe a message");
            return self.report(Diagnostic::at(form.span, message, ""));
        }
        let args = self.args(args);
        let wrong = |arity: &str| {
            let message = format!("`{name}` needs {arity}, found {}", args.len());
            Diagnostic::at(form.span, message, "")
        };
        let op = |op: Op, args| ExprKind::Op(op, name.clone(), head.span, args);
        if let Builtin::Exact(op, _) | Builtin::Fold(op) = builtin
            && op.collection().is_some()
        {
            self.uses_collections();
        }
        match (builtin, args.len()) {
            (Builtin::Exact(o, arity), n) if n == arity => op(o, args),
            (Builtin::Exact(_, arity), _) => self.report(wrong(&count(arity, "argument"))),
            (Builtin::Assoc, n) if n >= 3 && n % 2 == 1 => {
                self.uses_collections();
                let mut args = args.into_iter();
                let mut result = args.next().unwrap();
                while let (Some(key), Some(value)) = (args.next(), args.next()) {
                    let kind = op(Op::Assoc, vec![result, key, value]);
                    result = self.new_expr(form.span, kind);
                }
                result.kind
            }
            (Builtin::Assoc, _) => self.report(
                wrong("a collection with keys and values")
                    .note("as in `(assoc item :name value)` or `(assoc items 0 value)`"),
            ),
            (Builtin::Get, 2 | 3) => {
                self.uses_collections();
                let mut args = args.into_iter();
                let found = op(Op::Get, args.by_ref().take(2).collect());
                let Some(other) = args.next() else { return found };
                // Everything is evaluated before the choice, as for any function.
                let [local, value] = [(); 2].map(|()| self.new_local("", form.span, None));
                let absent = self.new_local("", other.span, None);
                let absent_value = self.new_expr(other.span, ExprKind::Local(absent));
                let found = self.new_expr(form.span, found);
                let bindings = vec![(local, found), (absent, other)];
                let found = self.new_expr(form.span, ExprKind::Local(local));
                let present = self.new_expr(form.span, ExprKind::Local(value));
                self.exprs += 3;
                let pattern = |id, kind| Pattern { id, span: form.span, kind };
                let bind = pattern(self.exprs - 1, PatternKind::Bind(value));
                let some =
                    PatternKind::Case("some".into(), head.span, Some(Maker::Some), vec![bind]);
                let arms = vec![
                    (pattern(self.exprs - 2, some), present),
                    (pattern(self.exprs - 3, PatternKind::Any), absent_value),
                ];
                let choice = self.new_expr(form.span, ExprKind::Match(Box::new(found), arms));
                ExprKind::Let(bindings, Box::new(choice))
            }
            (Builtin::Get, _) => self.report(wrong("2 or 3 arguments")),
            (Builtin::Array, _) => ExprKind::Array(args),
            (Builtin::Str, _) => op(Op::Str, args),
            (Builtin::Print(function, how), _) => {
                let text = |this: &mut Self, text: &str| {
                    this.new_expr(form.span, ExprKind::String(text.into()))
                };
                let mut parts = Vec::new();
                for arg in args {
                    if !parts.is_empty() {
                        parts.push(text(self, " "));
                    }
                    parts.push(match how {
                        Printed::Source => self.library_call(arg.span, "pr-str", vec![arg]),
                        _ => arg,
                    });
                }
                if how != Printed::Text {
                    parts.push(text(self, "\n"));
                }
                let text = self.new_expr(form.span, op(Op::Str, parts));
                self.library_call(form.span, function, vec![text]).kind
            }
            (
                Builtin::Make(_)
                | Builtin::Swap
                | Builtin::Assert
                | Builtin::Dyn
                | Builtin::WithRedefs
                | Builtin::Binding
                | Builtin::Atomic
                | Builtin::Spawn
                | Builtin::WithScope
                | Builtin::Par
                | Builtin::Select,
                _,
            ) => unreachable!("handled before"),
            (Builtin::Minus, 1) => op(Op::Neg, args),
            (Builtin::Minus, 0) => self.report(wrong("at least 1 argument")),
            (Builtin::Fold(_) | Builtin::Chain(_), 0 | 1) => {
                self.report(wrong("at least 2 arguments"))
            }
            (Builtin::Minus, _) => self.fold(Op::Sub, op, args),
            (Builtin::Fold(o), _) => self.fold(o, op, args),
            (Builtin::Chain(o), 2) => op(o, args),
            (Builtin::Chain(o), _) => {
                // Evaluate every operand once, then compare neighbours.
                let mut bindings = Vec::new();
                for arg in args {
                    let local = self.new_local("", arg.span, None);
                    bindings.push((local, arg));
                }
                let mut result: Option<Expr> = None;
                for pair in (0..bindings.len() - 1).rev() {
                    let operands = [pair, pair + 1].map(|i| {
                        let (local, span) = (bindings[i].0, bindings[i].1.span);
                        self.new_expr(span, ExprKind::Local(local))
                    });
                    let compare = self.new_expr(form.span, op(o, operands.into()));
                    result = Some(match result {
                        None => compare,
                        Some(rest) => {
                            let no = self.new_expr(form.span, ExprKind::Bool(false));
                            let kind = ExprKind::If(
                                Box::new(compare),
                                Box::new(rest),
                                Box::new(no),
                                head.span,
                            );
                            self.new_expr(form.span, kind)
                        }
                    });
                }
                ExprKind::Let(bindings, Box::new(result.unwrap()))
            }
            (Builtin::With(o, n), 1) => {
                let n = self.new_expr(head.span, ExprKind::Int(n));
                op(o, args.into_iter().chain([n]).collect())
            }
            (Builtin::Zero(o), 1) => {
                let zero = self.new_expr(head.span, ExprKind::Int(0));
                op(o, args.into_iter().chain([zero]).collect())
            }
            (Builtin::Not, 1) => {
                let [yes, no] = [false, true].map(|b| self.new_expr(form.span, ExprKind::Bool(b)));
                let arg = args.into_iter().next().unwrap();
                ExprKind::If(Box::new(arg), Box::new(yes), Box::new(no), head.span)
            }
            (Builtin::With(..) | Builtin::Zero(_) | Builtin::Not, _) => {
                self.report(wrong("1 argument"))
            }
        }
    }

    /// The library must compile the functions that implement collections before those that
    /// use them.
    pub(super) fn uses_collections(&mut self) {
        if self.ns == CORE && self.state.library == 0 {
            let implementations = self.state.implementations_of_collections();
            self.deps.extend(implementations);
        }
    }

    /// Resolves `(swap! atom f args...)`. Everything but the call of `f` comes first, since
    /// the atom can't be used while its value is taken out.
    /// Evaluates several expressions at the same time, each in a task. These belong to a scope
    /// that ends before the body begins.
    pub(super) fn par(&mut self, form: &Form, args: &[Form], target: Option<&Target>) -> ExprKind {
        let Some((pairs, body)) = self.pairs(form, args, "par") else { return ExprKind::Error };
        if pairs.is_empty() {
            return self.body(body, form.span, target).kind;
        }
        let before = self.together.len();
        let mut names = Vec::new();
        for (binding, _) in &pairs {
            let Some(name) = self.binding_name(binding) else { return ExprKind::Error };
            if self.together[before..].iter().any(|other| other == name) {
                let message = format!("`par` binds `{name}` twice");
                self.diagnostics.push(Diagnostic::at(binding.span, message, ""));
            }
            self.together.push(name.to_owned());
            names.push((name, binding.span));
        }
        let span = form.span;
        let (index, is_left) = self.inner("par", span, |this| {
            let group = this.new_local("", span, None);
            let read = |this: &mut Self, local| this.new_expr(span, ExprKind::Local(local));
            let count = this.new_expr(span, ExprKind::Int(pairs.len() as i128));
            let mut bindings = vec![(group, this.library_call(span, "par-group", vec![count]))];
            let mut tasks = Vec::new();
            for (binding, value) in &pairs {
                let (index, can_fail) = this.inner("par", value.span, |this| {
                    let annotation = this.annotation(binding);
                    let kind = this.expr(value, None);
                    match annotation {
                        Some(ty) => {
                            this.new_expr(value.span, ExprKind::Ascribe(ty, Box::new(kind)))
                        }
                        None => kind,
                    }
                });
                let function = this.new_expr(value.span, ExprKind::LocalFunction(index));
                let args = vec![read(this, group), function];
                let name = if can_fail { "par-try" } else { "par-start" };
                let task = this.new_local("", value.span, None);
                bindings.push((task, this.library_call(value.span, name, args)));
                tasks.push((task, can_fail, value.span));
            }
            let args = vec![read(this, group)];
            let mut steps = vec![this.library_call(span, "par-wait", args)];
            let result = |this: &mut Self, (task, can_fail, span): (LocalId, bool, Span)| {
                let args = vec![read(this, task)];
                let value = this.library_call(span, "join", args);
                match can_fail {
                    true => this.new_expr(span, ExprKind::Left(Box::new(value))),
                    false => value,
                }
            };
            for (task, _, span) in &tasks {
                let args = vec![read(this, *task)];
                steps.push(this.library_call(*span, "par-check", args));
            }
            // The first in the source that has failed counts.
            for task in tasks.iter().filter(|(_, can_fail, _)| *can_fail) {
                let args = vec![read(this, task.0)];
                let has_failed = this.library_call(span, "par-failed?", args);
                let failure = result(this, *task);
                let units = [0; 2].map(|_| this.new_expr(span, ExprKind::Unit));
                let [then, other] = units.map(Box::new);
                let then = this.new_expr(span, ExprKind::Do(vec![failure], then));
                let check = ExprKind::If(Box::new(has_failed), Box::new(then), other, span);
                steps.push(this.new_expr(span, check));
            }
            let results = tasks.into_iter().map(|task| result(this, task)).collect();
            let results = ExprKind::Make(Maker::Tuple, "tuple".into(), results);
            let results = this.new_expr(span, results);
            let end = this.new_expr(span, ExprKind::Do(steps, Box::new(results)));
            this.new_expr(span, ExprKind::Let(bindings, Box::new(end)))
        });
        self.together.truncate(before);
        let all = self.new_expr(span, ExprKind::LocalFunction(index));
        let mut results = self.library_call(span, "par*", vec![all]);
        if is_left {
            results = self.new_expr(span, ExprKind::Left(Box::new(results)));
        }
        let scope = self.scope.len();
        let mut parts = Vec::new();
        for (name, span) in names {
            let local = self.new_local(name, span, None);
            self.scope.push((name.to_owned(), Binding::Local(local)));
            self.exprs += 1;
            parts.push(Pattern { id: self.exprs - 1, span, kind: PatternKind::Bind(local) });
        }
        let kind = PatternKind::Case("tuple".into(), span, Some(Maker::Tuple), parts);
        let body = self.body(body, span, target);
        self.scope.truncate(scope);
        self.exprs += 1;
        let pattern = Pattern { id: self.exprs - 1, span, kind };
        ExprKind::Match(Box::new(results), vec![(pattern, body)])
    }

    /// Evaluates the values of the clauses at the same time until one is done, and then what
    /// follows that one.
    pub(super) fn select(
        &mut self,
        form: &Form,
        args: &[Form],
        target: Option<&Target>,
    ) -> ExprKind {
        let is_default =
            |form: &Form| matches!(&form.kind, Kind::Keyword(k) if *k.name == *"default");
        let (clauses, default) = match args {
            [clauses @ .., mark, default] if clauses.len() % 2 == 0 && is_default(mark) => {
                (clauses, Some(default))
            }
            _ => (args, None),
        };
        if clauses.is_empty() || clauses.len() % 2 != 0 {
            let message = "`select` needs pairs of an operation and what follows it";
            return self.report(
                Diagnostic::at(form.span, message, "")
                    .note("such as `(select [items (read! reader)] (use items) ...)`"),
            );
        }
        let span = form.span;
        let read = |this: &mut Self, local| {
            this.capture(local);
            this.new_expr(span, ExprKind::Local(local))
        };
        let group = self.new_local("", span, None);
        let mut bindings = vec![(group, self.library_call(span, "select-group", Vec::new()))];
        let mut all = Vec::new();
        for clause in clauses.chunks(2) {
            let Kind::Vector(items) = &clause[0].kind else {
                let label = format!("this is {}", clause[0].describe());
                let message = "expected a vector with a name and an operation";
                return self.report(Diagnostic::at(clause[0].span, message, label));
            };
            let [binding, value] = &items[..] else {
                let message = "expected a vector with one name and one operation";
                return self.report(Diagnostic::at(clause[0].span, message, ""));
            };
            let Some(name) = self.binding_name(binding) else { return ExprKind::Error };
            let cell = self.new_local("", value.span, None);
            bindings.push((cell, self.library_call(value.span, "select-cell", Vec::new())));
            all.push((name, binding, value, &clause[1], cell));
        }
        let around = *self.active.last().unwrap();
        let mut fails = Vec::new();
        let (index, _) = self.inner("select", span, |this| {
            let mut steps = Vec::new();
            for (number, (_, binding, value, _, cell)) in all.iter().enumerate() {
                let (index, can_fail) = this.inner("select", value.span, |this| {
                    let annotation = this.annotation(binding);
                    let expr = this.expr(value, None);
                    match annotation {
                        Some(ty) => {
                            this.new_expr(value.span, ExprKind::Ascribe(ty, Box::new(expr)))
                        }
                        None => expr,
                    }
                });
                if can_fail {
                    // Its result is only looked at after the scope.
                    this.functions[index].as_mut().unwrap().leaves = Some(around);
                }
                fails.push(can_fail);
                let function = this.new_expr(value.span, ExprKind::LocalFunction(index));
                let number = this.new_expr(span, ExprKind::Int(number as i128));
                let args = vec![read(this, group), number, read(this, *cell), function];
                steps.push(this.library_call(value.span, "select-start", args));
            }
            let end = match default {
                Some(_) => this.new_expr(span, ExprKind::Unit),
                None => {
                    let args = vec![read(this, group)];
                    this.library_call(span, "select-wait", args)
                }
            };
            this.new_expr(span, ExprKind::Do(steps, Box::new(end)))
        });
        let run = self.new_expr(span, ExprKind::LocalFunction(index));
        let run = self.library_call(span, "select*", vec![run]);
        let mut result = default.map(|form| self.expr(form, target));
        for (number, ((name, binding, value, body, cell), can_fail)) in
            all.into_iter().zip(fails).enumerate().rev()
        {
            let args = vec![read(self, cell)];
            let mut taken = self.library_call(value.span, "select-take", args);
            if can_fail {
                taken = self.new_expr(value.span, ExprKind::Left(Box::new(taken)));
            }
            let scope = self.scope.len();
            let local = self.new_local(name, binding.span, None);
            self.scope.push((name.to_owned(), Binding::Local(local)));
            let body = self.expr(body, target);
            self.scope.truncate(scope);
            let clause = ExprKind::Let(vec![(local, taken)], Box::new(body));
            let clause = self.new_expr(span, clause);
            result = Some(match result {
                None => clause,
                Some(other) => {
                    let args = vec![read(self, group)];
                    let first = self.library_call(span, "select-first", args);
                    let number = self.new_expr(span, ExprKind::Int(number as i128));
                    let is_first = ExprKind::Op(Op::Eq, "=".into(), span, vec![first, number]);
                    let is_first = self.new_expr(span, is_first);
                    let kind =
                        ExprKind::If(Box::new(is_first), Box::new(clause), Box::new(other), span);
                    self.new_expr(span, kind)
                }
            });
        }
        let body = ExprKind::Do(vec![run], Box::new(result.expect("there is a clause")));
        let body = self.new_expr(span, body);
        ExprKind::Let(bindings, Box::new(body))
    }

    pub(super) fn swap(&mut self, form: &Form, head: &Form, args: &[Form]) -> ExprKind {
        let [atom, function, rest @ ..] = args else {
            self.args(args);
            let message = format!("`swap!` needs an atom and a function, found {}", args.len());
            return self.report(Diagnostic::at(form.span, message, ""));
        };
        let scope = self.scope.len();
        let mut bindings = Vec::new();
        let mut bind = |this: &mut Self, form: &Form, name: &str| {
            let value = this.expr(form, None);
            let local = this.new_local("", form.span, None);
            bindings.push((local, value, name.to_owned()));
            let symbol = Symbol { namespace: None, name: name.into() };
            Form::new(Kind::Symbol(symbol), form.span)
        };
        bind(self, atom, "(atom)");
        // What can be called without making a function value is.
        let is_direct = match &function.kind {
            _ if !function.meta.is_empty() => false,
            Kind::Symbol(_) => {
                !matches!(self.lookup(function), Ok(Found::Def(id)) if self.state.is_macro(id))
                    && self.lookup(function).is_ok()
            }
            Kind::Keyword(_) => true,
            Kind::List(items) => items.first().and_then(Form::name) == Some("fn"),
            _ => false,
        };
        let mut call = vec![match is_direct {
            true => function.clone(),
            false => bind(self, function, "(function)"),
        }];
        let taken = Symbol { namespace: None, name: "(taken)".into() };
        call.push(Form::new(Kind::Symbol(taken), atom.span));
        for (i, arg) in rest.iter().enumerate() {
            call.push(bind(self, arg, &format!("(arg {i})")));
        }
        let atom_local = bindings[0].0;
        let mut all = Vec::new();
        for (local, value, name) in bindings {
            self.scope.push((name, Binding::Local(local)));
            all.push((local, value));
        }
        let op = |this: &mut Self, op: Op, rest: Option<Expr>| {
            let read = this.new_expr(atom.span, ExprKind::Local(atom_local));
            let args = [read].into_iter().chain(rest).collect();
            ExprKind::Op(op, "swap!".into(), head.span, args)
        };
        let take = op(self, Op::AtomTake, None);
        let take = self.new_expr(atom.span, take);
        let taken = self.new_local("", atom.span, None);
        self.scope.push(("(taken)".into(), Binding::Local(taken)));
        all.push((taken, take));
        let call = self.expr(&Form::new(Kind::List(call), function.span), None);
        let call =
            self.new_expr(function.span, ExprKind::Steady(Box::new(call), head.span, Steady::Swap));
        self.scope.truncate(scope);
        let put = op(self, Op::AtomPut, Some(call));
        let put = self.new_expr(form.span, put);
        ExprKind::Let(all, Box::new(put))
    }

    /// Resolves `(dyn Protocol value)`, which makes a record of functions that hold the
    /// value. `lower` gives it a shorter form.
    pub(super) fn dynamic(&mut self, form: &Form, args: &[Form]) -> ExprKind {
        let [protocol, value] = args else {
            let message = format!("`dyn` needs a protocol and a value, found {}", args.len());
            return self.report(Diagnostic::at(form.span, message, "such as `(dyn Show item)`"));
        };
        let value = self.expr(value, None);
        let found = dynamic_type(self.state, self.names(), protocol);
        let (protocol, id) = match found {
            Ok(found) => found,
            Err(diagnostic) => return self.report(diagnostic),
        };
        self.deps.extend([protocol, id]);
        let Some(DefKind::Protocol { methods }) = &self.state.def(protocol).kind else {
            unreachable!("it has a type for its values")
        };
        let local = self.new_local(DYNAMIC, value.span, None);
        let methods = methods.values().map(|method| self.method_of(*method, local, form.span));
        let methods = methods.collect();
        let make = ExprKind::Make(Maker::Case(id, 0), "dyn".into(), methods);
        let make = self.new_expr(form.span, make);
        ExprKind::Let(vec![(local, value)], Box::new(make))
    }

    /// A function that calls a method with a value and its own parameters.
    pub(super) fn method_of(&mut self, method: DefId, value: LocalId, span: Span) -> Expr {
        self.deps.insert(method);
        let user = *self.active.last().unwrap();
        let index = self.functions.len();
        self.functions.push(None);
        self.captures.push(Default::default());
        self.active.push(index);
        self.capture(value);
        let count = self.state.arity(method) - 1;
        let params: Vec<_> = (0..count).map(|_| self.new_local("", span, None)).collect();
        let args = [value].into_iter().chain(params.iter().copied());
        let args: Vec<_> = args.map(|arg| self.new_expr(span, ExprKind::Local(arg))).collect();
        let body = self.new_expr(span, ExprKind::CallDef(method, args));
        self.active.pop();
        let name = self.state.def(method).name.clone();
        self.functions[index] = Some(Lambda::outermost(&name, params, body, span));
        self.captures[user].1.insert(index);
        self.new_expr(span, ExprKind::LocalFunction(index))
    }

    /// Resolves `(with-redefs [import function ...] body...)`. The functions are evaluated
    /// first. The body is a function of its own, so nothing can leave it without putting
    /// back what was there before.
    pub(super) fn with_redefs(&mut self, form: &Form, args: &[Form]) -> ExprKind {
        let Some((pairs, body)) = self.pairs(form, args, "with-redefs") else {
            return ExprKind::Error;
        };
        let mut bindings = Vec::new();
        let mut replaced = Vec::new();
        for (name, value) in pairs {
            let found = match name.symbol().is_some().then(|| self.lookup(name)) {
                Some(Err(diagnostic)) => {
                    self.diagnostics.push(diagnostic);
                    continue;
                }
                Some(Ok(Found::Def(id))) => Some(id),
                _ => None,
            };
            let import = found.filter(|id| self.state.import(*id).is_some());
            let Some(import) = import else {
                let message = "`with-redefs` can only replace an import";
                let label = "this isn't a function of a WIT interface";
                self.diagnostics.push(Diagnostic::at(name.span, message, label));
                continue;
            };
            let held = self.state.replacements[&import];
            self.deps.extend([import, held]);
            let value_span = value.span;
            let value = self.expr(value, None);
            let local = self.new_local("", value_span, None);
            bindings.push((local, value));
            replaced.push((held, local, value_span));
        }
        let mut old = Vec::new();
        for (held, local, span) in replaced {
            let new = self.new_expr(span, ExprKind::Local(local));
            let new = ExprKind::Make(Maker::Some, "some".into(), vec![new]);
            let new = self.new_expr(span, new);
            let before = self.new_expr(span, ExprKind::Replace(held, Box::new(new)));
            let local = self.new_local("", span, None);
            bindings.push((local, before));
            old.push((held, local, span));
        }
        let (body, is_left) =
            self.inner("with-redefs", form.span, |this| this.body(body, form.span, None));
        // This also runs if the body is cancelled.
        let (restore, _) = self.inner(crate::emit::RESTORE, form.span, |this| {
            let mut restored = Vec::new();
            for (held, local, span) in old.into_iter().rev() {
                this.capture(local);
                let before = this.new_expr(span, ExprKind::Local(local));
                restored.push(this.new_expr(span, ExprKind::Replace(held, Box::new(before))));
            }
            let unit = this.new_expr(form.span, ExprKind::Unit);
            this.new_expr(form.span, ExprKind::Do(restored, Box::new(unit)))
        });
        let functions =
            [body, restore].map(|index| self.new_expr(form.span, ExprKind::LocalFunction(index)));
        let call = ExprKind::Op(Op::Finally, "with-redefs".into(), form.span, functions.into());
        let call = self.new_expr(form.span, call);
        let last = match is_left {
            true => self.new_expr(form.span, ExprKind::Left(Box::new(call))),
            false => call,
        };
        ExprKind::Let(bindings, Box::new(last))
    }

    /// Resolves `(binding [name value ...] body...)`. All values are evaluated before any is
    /// bound. The body is a function of its own, so nothing can leave it without putting back
    /// what was bound before.
    fn binding(&mut self, form: &Form, args: &[Form]) -> ExprKind {
        let Some((pairs, body)) = self.pairs(form, args, "binding") else {
            return ExprKind::Error;
        };
        let (mut bindings, mut bound) = (Vec::new(), Vec::new());
        for (name, value) in pairs {
            let Some(id) = self.dynamic_def(name) else { continue };
            self.deps.insert(id);
            let inner = self.expr(value, None);
            let inner = self.new_expr(value.span, ExprKind::Bound(id, Box::new(inner)));
            let local = self.new_local("", value.span, None);
            bindings.push((local, inner));
            bound.push((id, local, value.span));
        }
        let mut all = self.library_call(form.span, "bound-here", Vec::new());
        for (id, local, span) in bound {
            let key = ExprKind::Op(Op::BoundKey(id), "binding".into(), span, Vec::new());
            let key = self.new_expr(span, key);
            let value = self.new_expr(span, ExprKind::Local(local));
            all = self.library_call(span, "bind", vec![all, key, value]);
        }
        let all = self.library_call(form.span, "bound-all", vec![all]);
        let call = self.call_with_body(form, "binding*", vec![all], body);
        ExprKind::Let(bindings, Box::new(self.new_expr(form.span, call)))
    }

    /// The definition that `binding` names, if it can be bound.
    fn dynamic_def(&mut self, name: &Form) -> Option<DefId> {
        let what = match name.symbol().is_some().then(|| self.lookup(name)) {
            Some(Err(diagnostic)) => {
                self.diagnostics.push(diagnostic);
                return None;
            }
            Some(Ok(Found::Def(id))) if self.state.def(id).is_dynamic => return Some(id),
            Some(Ok(Found::Def(id))) => Some(id),
            _ => None,
        };
        let def = what.map(|id| self.state.def(id));
        let message = match def {
            Some(_) => format!("`{name}` isn't dynamic, so `binding` can't change it"),
            None => "`binding` needs the names of dynamic definitions".to_owned(),
        };
        let mut diagnostic = Diagnostic::at(name.span, message, "");
        match def {
            Some(_) if self.state.import(what.unwrap()).is_some() => {
                diagnostic = diagnostic.note("`with-redefs` can replace an import");
            }
            Some(def) if def.class == Class::Value && !def.is_lazy() => {
                let add = format!("add `^:dynamic` here: `(def ^:dynamic {} ...)`", def.name);
                diagnostic = diagnostic.label(def.span, add);
            }
            Some(def) if def.class == Class::Function => {
                let define = format!("`(def ^:dynamic {} (fn [...] ...))`", def.name);
                diagnostic = diagnostic.note(format!("a dynamic function is defined as {define}"));
            }
            Some(_) => diagnostic = diagnostic.note("only what `def` defines can be dynamic"),
            None => diagnostic = diagnostic.note("use `let` to name a value"),
        }
        self.diagnostics.push(diagnostic);
        None
    }

    pub(super) fn fold(
        &mut self,
        o: Op,
        op: impl Fn(Op, Vec<Expr>) -> ExprKind,
        args: Vec<Expr>,
    ) -> ExprKind {
        let start = args[0].span;
        let mut args = args.into_iter();
        let mut left = args.next().unwrap();
        let last = args.next_back().unwrap();
        for arg in args {
            let span = start.to(arg.span);
            left = self.new_expr(span, op(o, vec![left, arg]));
        }
        op(o, vec![left, last])
    }
}
