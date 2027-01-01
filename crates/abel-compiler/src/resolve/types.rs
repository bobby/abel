//! Types as they are written.

use super::*;

/// Finds a type annotation in a form's metadata.
pub fn annotation_form(form: &Form) -> Result<Option<&Form>, Diagnostic> {
    let mut found: Option<&Form> = None;
    for meta in crate::meta::types(form) {
        if let Some(first) = found {
            return Err(Diagnostic::at(meta.span, "this already has a type", "second type")
                .label(first.span, "first type"));
        }
        found = Some(meta);
    }
    Ok(found)
}

/// The type variables that types use, with where each was first.
pub type Vars = Vec<(String, Span)>;

/// Whether a name in a type is a variable. A single letter can't be a misspelled type.
pub fn is_type_variable(name: &str) -> bool {
    matches!(name.as_bytes(), [b'a'..=b'z'])
}

/// Collects the type variables in a type that can't be read yet.
pub fn type_variables(form: &Form, vars: &mut Vars) {
    if let Some(name) = form.name().filter(|name| is_type_variable(name)) {
        if vars.iter().all(|(known, _)| known != name) {
            vars.push((name.to_owned(), form.span));
        }
    } else if let Kind::List(parts) | Kind::Vector(parts) = &form.kind {
        parts.iter().for_each(|part| type_variables(part, vars));
    }
}

/// The type that implements a protocol, in the types of the protocol's methods.
pub(crate) const SELF: &str = "Self";

/// The type in `(~> r)`, which marks the result of a function that may suspend.
pub(crate) fn suspending_result(form: &Form) -> Option<&Form> {
    match form.list()? {
        [arrow, result] if arrow.name() == Some("~>") => Some(result),
        _ => None,
    }
}

/// Reads a type, adding the definitions it uses to `deps`.
pub fn parse_type(
    state: &State,
    scope: Scope,
    form: &Form,
    deps: &mut BTreeSet<DefId>,
    vars: &mut Vars,
) -> Result<Type, Diagnostic> {
    parse_part(state, scope, form, deps, vars, None)
}

/// Reads a type in the definition of the type `own`, whose name alone stands for the type
/// with its own parameters there.
pub fn parse_part(
    state: &State,
    scope: Scope,
    form: &Form,
    deps: &mut BTreeSet<DefId>,
    vars: &mut Vars,
    own: Option<DefId>,
) -> Result<Type, Diagnostic> {
    no_mark(form)?;
    parse_marked(state, scope, form, deps, vars, own)
}

/// Reads the type of a parameter in a function's type, which can have a mark.
pub(super) fn parse_marked(
    state: &State,
    scope: Scope,
    form: &Form,
    deps: &mut BTreeSet<DefId>,
    vars: &mut Vars,
    own: Option<DefId>,
) -> Result<Type, Diagnostic> {
    if let Some(ty) = annotation_form(form)? {
        return Err(Diagnostic::at(ty.span, "a type has no type itself", "remove this")
            .label(form.span, "this is a type"));
    }
    if let Some(name) = form.name().filter(|name| is_type_variable(name)) {
        let known = vars.iter().position(|(known, _)| known == name);
        let index = known.unwrap_or_else(|| {
            vars.push((name.to_owned(), form.span));
            vars.len() - 1
        });
        return Ok(Type::Var(index as u32));
    }
    if form.name() == Some(SELF)
        && let Some(index) = vars.iter().position(|(known, _)| known == SELF)
    {
        return Ok(Type::Var(index as u32));
    }
    if let Some(symbol) = form.symbol() {
        if let Some(id) = state.lookup_visible(scope, symbol, form.span)? {
            if state.def(id).class == Class::Type {
                deps.insert(id);
                let ty = state.type_of_def(id);
                let Type::Con(_, params) = &ty else { unreachable!() };
                if !params.is_empty() && own != Some(id) {
                    let message =
                        format!("`{symbol}` needs {}", count(params.len(), "type argument"));
                    return Err(Diagnostic::at(form.span, message, "")
                        .label(state.def(id).span, "defined here")
                        .note(format!("write it as in `{ty}`")));
                }
                return Ok(ty);
            }
            if state.def(id).class == Class::Protocol {
                let (protocol, id) = dynamic_type(state, scope, form)?;
                deps.extend([protocol, id]);
                return Ok(state.type_of_def(id));
            }
            let message = format!("`{symbol}` isn't a type");
            return Err(
                Diagnostic::at(form.span, message, "").label(state.def(id).span, "defined here")
            );
        }
        if let Some(ty) = state.lookup_type_name(scope, symbol, form.span) {
            return Ok(ty.clone());
        }
        if let Some(reason) = state.lookup_unsupported(scope, symbol, form.span) {
            let message = format!("`{symbol}` can't be used: {reason}");
            return Err(Diagnostic::at(form.span, message, ""));
        }
        let name = core_name(symbol);
        if let Some(prim) = name.and_then(Prim::from_name) {
            return Ok(prim.into());
        }
        match name {
            Some("string") => return Ok(Type::string()),
            Some("Bytes") => return Ok(Type::new(Con::Array, [Prim::U8.into()])),
            _ => {}
        }
    }
    if let Some([head, args @ ..]) = form.list() {
        let mut defined = None;
        if let Some(symbol) = head.symbol()
            && let Some(id) = state.lookup_visible(scope, symbol, head.span)?
        {
            match state.def(id).class {
                Class::Type => {
                    deps.insert(id);
                    defined = Some(state.type_of_def(id));
                }
                Class::Protocol => {
                    let message = format!("the type of the protocol `{symbol}` has no arguments");
                    return Err(Diagnostic::at(form.span, message, format!("write `{symbol}`")));
                }
                _ => {}
            }
        }
        let mut parse = |form: &Form| parse_part(state, scope, form, deps, vars, own);
        let (con, arity) = match head.symbol().and_then(core_name) {
            _ if let Some(Type::Con(con, params)) = &defined => (con.clone(), params.len()),
            Some("Fn") => {
                let [Form { kind: Kind::Vector(params), .. }, ret] = args else {
                    let example = "such as `(Fn [s64 s64] bool)`";
                    return Err(Diagnostic::at(
                        form.span,
                        "a function type needs a vector of parameter types and a result",
                        example,
                    ));
                };
                no_mark(ret)?;
                let suspends = suspending_result(ret);
                let mut parts = Vec::new();
                for param in params {
                    mark(param)?;
                    parts.push(parse_marked(state, scope, param, deps, vars, own)?);
                }
                parts.push(parse_part(state, scope, suspends.unwrap_or(ret), deps, vars, own)?);
                parts.push(Type::suspension(suspends.is_some()));
                return Ok(Type::new(Con::Fn, parts));
            }
            Some("Option") => (Con::Option, 1),
            Some("Result") => (Con::Result, 2),
            Some("Array") => (Con::Array, 1),
            Some("Atom") => (Con::Atom, 1),
            Some("Weak") => (Con::Weak, 1),
            Some("Tuple") if !args.is_empty() => (Con::Tuple, args.len()),
            _ => return Err(unknown_type(form, head)),
        };
        if args.len() != arity {
            let message =
                format!("`{}` needs {}, found {}", shown(head), count(arity, "type"), args.len());
            return Err(Diagnostic::at(form.span, message, ""));
        }
        return Ok(Type::new(con, args.iter().map(&mut parse).collect::<Result<Vec<_>, _>>()?));
    }
    Err(unknown_type(form, form))
}

/// The name of a value that `dyn` puts into functions. It can't be written.
pub(crate) const DYNAMIC: &str = "(dyn)";

/// Finds a protocol, and the type of its dynamic values.
pub(super) fn dynamic_type(
    state: &State,
    scope: Scope,
    form: &Form,
) -> Result<(DefId, DefId), Diagnostic> {
    let Some(symbol) = form.symbol() else {
        let label = format!("this is {}", form.describe());
        return Err(Diagnostic::at(form.span, "expected a protocol", label));
    };
    let Some(protocol) = state.lookup_visible(scope, symbol, form.span)? else {
        let message = format!("unknown protocol `{symbol}`");
        return Err(Diagnostic::at(form.span, message, ""));
    };
    match state.dynamics.get(&protocol) {
        Some(Dynamic::Type(id, _)) => Ok((protocol, *id)),
        Some(Dynamic::Unable(span, reason)) => {
            let message = format!("`{symbol}` can't have dynamic values");
            Err(Diagnostic::at(form.span, message, "").label(*span, reason.clone()).note(
                "which method is called is only known when the program runs, but not its types",
            ))
        }
        None => Err(Diagnostic::at(form.span, format!("`{symbol}` isn't a protocol"), "")
            .label(state.def(protocol).span, "defined here")),
    }
}

pub(super) fn unknown_type(form: &Form, head: &Form) -> Diagnostic {
    let diagnostic = Diagnostic::at(form.span, format!("unknown type `{form}`"), "");
    match head.name() {
        Some("~>") => Diagnostic::at(form.span, "`~>` marks the result of a function", "")
            .note("such as `(defn f ^(~> s64) [x] ...)` or `(Fn [s64] (~> s64))`"),
        Some("Dyn") => diagnostic.note("a protocol's name is the type of its dynamic values"),
        Some(SELF) => diagnostic.note("`Self` is only for the methods of a protocol"),
        Some("int" | "long" | "i64") => {
            diagnostic.note("Abel's integers are named as in WIT, such as `s64`")
        }
        Some("double" | "float") => diagnostic.note("Abel's decimal types are `f64` and `f32`"),
        Some("String" | "str") => diagnostic.note("did you mean `string`?"),
        Some(
            name
            @ ("Option" | "Result" | "Vec" | "Map" | "Set" | "Array" | "Atom" | "Tuple" | "Fn"),
        ) => diagnostic.note(format!("`{name}` is applied to types, as in `({name} ...)`")),
        _ => diagnostic,
    }
}
