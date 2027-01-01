//! Describes a program that names no world: its exports with their inferred types, and
//! everything it imports.

use abel_compiler::{Class, Compiler, Con, DefId, Prim, State, Type, TypeKind};
use abel_syntax::Diagnostic;
use std::collections::{BTreeSet, HashMap};
use std::fmt::Write;
use wit_parser::Resolve;

struct Types<'a> {
    state: &'a State,
    /// The interfaces that types can come from.
    interfaces: BTreeSet<String>,
    /// Names in the world that are taken.
    names: BTreeSet<String>,
    /// The names given to types, or `None` for one that isn't finished.
    known: HashMap<Type, Option<String>>,
    text: String,
}

/// Turns a name such as `LineItem` into one that WIT allows.
pub(crate) fn wit_name(name: &str) -> Result<String, String> {
    let mut out = String::new();
    let mut previous = '-';
    for c in name.chars() {
        if c.is_ascii_uppercase() && (previous.is_ascii_lowercase() || previous.is_ascii_digit()) {
            out.push('-');
        }
        out.push(c.to_ascii_lowercase());
        previous = c;
    }
    match wit_parser::validate_id(&out) {
        Ok(()) => Ok(out),
        Err(_) => Err(format!("`{name}` isn't a valid WIT name")),
    }
}

impl Types<'_> {
    fn unique(&mut self, name: String) -> String {
        let mut all = std::iter::once(name.clone()).chain((2..).map(|i| format!("{name}-n{i}")));
        let name = all.find(|name| !self.names.contains(name)).unwrap();
        self.names.insert(name.clone());
        name
    }

    fn show(&mut self, ty: &Type) -> Result<String, String> {
        let Type::Con(con, parts) = ty else {
            return match ty.prim() {
                Prim::Unit => Err("WIT has no `unit` values except as results".into()),
                prim => Ok(prim.to_string()),
            };
        };
        let result_part = |this: &mut Self, ty: &Type| match ty {
            &Type::UNIT => Ok("_".to_owned()),
            ty => this.show(ty),
        };
        Ok(match con {
            Con::String => "string".into(),
            Con::Fn | Con::Suspension(_) => {
                return Err("functions can't be passed between components".into());
            }
            Con::Atom => return Err("atoms can't be passed between components".into()),
            Con::Weak => {
                return Err("weak references can't be passed between components".into());
            }
            Con::Array => format!("list<{}>", self.item(&parts[0])?),
            Con::Option => format!("option<{}>", self.show(&parts[0])?),
            Con::Tuple => self.tuple(parts)?,
            Con::Result => {
                let (ok, err) = (result_part(self, &parts[0])?, result_part(self, &parts[1])?);
                match (&*ok, &*err) {
                    ("_", "_") => "result".into(),
                    (_, "_") => format!("result<{ok}>"),
                    _ => format!("result<{ok}, {err}>"),
                }
            }
            Con::Named(_) if self.state.is_task(ty) => {
                return Err("tasks can't be passed between components; pass the result".into());
            }
            Con::Named(_) if let Some((is_future, item)) = self.state.channel(ty) => {
                let kind = if is_future { "future" } else { "stream" };
                match *item == Type::UNIT {
                    true => kind.into(),
                    false if is_future => format!("{kind}<{}>", self.show(item)?),
                    false => format!("{kind}<{}>", self.item(item)?),
                }
            }
            Con::Named(_) if self.state.is_library_type(ty, "Map") => {
                let is_key = match &parts[0] {
                    Type::Con(con, _) => *con == Con::String,
                    key => !matches!(key.prim(), Prim::Unit | Prim::F32 | Prim::F64),
                };
                if !is_key {
                    return Err(format!(
                        "WIT only allows maps whose keys are integers, booleans, characters or \
                         strings, not `{}`; pass an `Array` of tuples",
                        parts[0]
                    ));
                }
                format!("map<{}, {}>", self.show(&parts[0])?, self.show(&parts[1])?)
            }
            Con::Named(_) if self.state.is_library_type(ty, "Buffer") => {
                return Err("buffers can't be passed between components; use `freeze` and \
                            pass the `Array`"
                    .into());
            }
            Con::Named(_) if self.state.is_library_type(ty, "Shared") => {
                return Err("shared values can't be passed between components, except for \
                            resources in arrays and streams"
                    .into());
            }
            Con::Named(_) if self.state.dynamic_protocol(ty).is_some() => {
                return Err(format!(
                    "a `{ty}` can't be passed between components, because it holds functions; \
                     use a variant"
                ));
            }
            Con::Named(_)
                if self.state.unreadable(ty).is_some() && self.state.resource(ty).is_none() =>
            {
                return Err("the end that writes can't be passed between components; \
                            pass the one that reads"
                    .into());
            }
            Con::Named(named)
                if self.state.is_opaque(named) && self.state.resource(ty).is_none() =>
            {
                return Err(format!("`{ty}` can't be passed between components; use an `Array`"));
            }
            Con::Named(named) => {
                let def = self.state.type_def(named.id).def;
                match self.known.get(ty) {
                    Some(Some(name)) => return Ok(format!("%{name}")),
                    Some(None) => {
                        return Err(format!("`{ty}` contains itself, which WIT doesn't allow"));
                    }
                    None => {}
                }
                self.known.insert(ty.clone(), None);
                let name = self.define(def, &self.state.type_kind(ty).unwrap())?;
                self.known.insert(ty.clone(), Some(name.clone()));
                format!("%{name}")
            }
        })
    }

    /// The type of an item of a list or stream, where resources are shared.
    fn item(&mut self, ty: &Type) -> Result<String, String> {
        self.show(&self.state.unshared(ty))
    }

    fn tuple(&mut self, parts: &[Type]) -> Result<String, String> {
        let parts: Result<Vec<_>, _> = parts.iter().map(|ty| self.show(ty)).collect();
        Ok(format!("tuple<{}>", parts?.join(", ")))
    }

    /// Adds a type to the world, returning its name there.
    fn define(&mut self, id: DefId, kind: &TypeKind) -> Result<String, String> {
        let def = self.state.def(id);
        if self.interfaces.contains(&def.namespace) {
            let name = self.unique(def.name.clone());
            writeln!(self.text, "  use {}.{{%{} as %{name}}};", def.namespace, def.name).unwrap();
            return Ok(name);
        }
        let mut names = BTreeSet::new();
        let mut part_name = |name: &str| {
            let new = wit_name(name)?;
            match names.insert(new.clone()) {
                true => Ok(new),
                false => Err(format!("`{}` has two parts that WIT would name `{new}`", def.name)),
            }
        };
        let (mut keyword, mut parts) = ("record", Vec::new());
        match kind {
            TypeKind::Record(fields) => {
                for field in fields {
                    parts.push(format!("%{}: {}", part_name(&field.name)?, self.show(&field.ty)?));
                }
            }
            TypeKind::Variant(cases) => {
                let has_data = cases.iter().any(|case| !case.fields.is_empty());
                keyword = if has_data { "variant" } else { "enum" };
                for case in cases {
                    let name = part_name(&case.name)?;
                    parts.push(match &case.fields[..] {
                        [] => format!("%{name}"),
                        [field] => format!("%{name}({})", self.show(&field.ty)?),
                        // The layout is the same.
                        fields => {
                            let types: Vec<_> = fields.iter().map(|f| f.ty.clone()).collect();
                            format!("%{name}({})", self.tuple(&types)?)
                        }
                    });
                }
            }
        }
        if parts.is_empty() {
            return Err(format!("`{}` is empty, which WIT doesn't allow", def.name));
        }
        let name = self.unique(wit_name(&def.name)?);
        writeln!(self.text, "  {keyword} %{name} {{ {} }}", parts.join(", ")).unwrap();
        Ok(name)
    }
}

/// Writes the package of a program's world. `resolve` has the packages it can import.
pub fn describe(resolve: &Resolve, compiler: &Compiler) -> Result<String, Vec<Diagnostic>> {
    let state = compiler.state();
    let mut diagnostics = Vec::new();
    let mut exports = Vec::new();
    let mut interfaces = BTreeSet::new();
    for (id, def) in state.defs() {
        let Some(export) = &def.export else { continue };
        if state.is_wrapped(id) || def.class == Class::Type {
            continue;
        }
        let name = export.path.as_deref().unwrap_or(&def.name);
        let core_name = def.export_name.as_deref().map(crate::plain);
        if let Some((interface, _)) = core_name.and_then(|name| name.split_once('#')) {
            interfaces.insert(format!("  export {interface};\n"));
        } else if name.contains('#') {
            diagnostics.push(
                Diagnostic::at(export.span, "exporting to an interface needs a WIT world", "")
                    .note("name the project's world in `abel.edn`"),
            );
        } else if wit_parser::validate_id(name).is_err() {
            diagnostics.push(
                Diagnostic::at(export.span, format!("`{name}` isn't a valid WIT name"), "")
                    .note("WIT names are words of letters and digits joined by hyphens")
                    .note("choose another with `^{:export \"name\"}`"),
            );
        } else {
            exports.push((id, export.span, name));
        }
    }
    let mut types = Types {
        state,
        interfaces: resolve.interfaces.iter().filter_map(|(id, _)| resolve.id_of(id)).collect(),
        names: exports.iter().map(|(_, _, name)| name.to_string()).collect(),
        known: HashMap::new(),
        text: String::new(),
    };
    let mut functions = String::new();
    for (id, span, name) in exports {
        let signature = state.signature(id);
        let mut used = BTreeSet::new();
        let mut write = || -> Result<String, String> {
            let mut params = Vec::new();
            let spans = &state.def(id).param_spans;
            for (i, (ty, span)) in signature.params.iter().zip(spans).enumerate() {
                let own = compiler.sources.snippet(*span);
                let own = wit_parser::validate_id(own).is_ok().then(|| own.to_owned());
                let name = own.filter(|name| used.insert(name.clone()));
                let name = name.unwrap_or_else(|| format!("p{i}"));
                let shown = types.show(ty)?;
                // A function that only uses a resource leaves it to the caller.
                params.push(match state.resource(ty).is_some() && !state.takes(id, i) {
                    true => format!("%{name}: borrow<{shown}>"),
                    false => format!("%{name}: {shown}"),
                });
            }
            let ret = match &signature.ret {
                &Type::UNIT => String::new(),
                ty => format!(" -> {}", types.show(ty)?),
            };
            let func = if signature.suspends() { "async func" } else { "func" };
            Ok(format!("  export %{name}: {func}({}){ret};\n", params.join(", ")))
        };
        match write() {
            Ok(text) => functions.push_str(&text),
            Err(reason) => {
                diagnostics.push(Diagnostic::at(
                    span,
                    format!("`{name}` can't be exported: {reason}"),
                    "",
                ));
            }
        }
    }
    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }
    let mut imports = BTreeSet::new();
    for (_, def) in state.defs() {
        if types.interfaces.contains(&def.namespace) {
            imports.insert(format!("  import {};\n", def.namespace));
        }
    }
    let exported = state.defs().filter(|(_, def)| def.export.is_some());
    for id in exported.flat_map(|(id, _)| state.reachable(id)) {
        let streams = state.standard_streams(id).iter();
        imports.extend(streams.map(|name| format!("  import {name};\n")));
    }
    let imports: String = imports.into_iter().chain(interfaces).collect();
    Ok(format!("package abel:program;\nworld program {{\n{imports}{}{functions}}}\n", types.text))
}
