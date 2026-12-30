//! Describes WIT interfaces to the compiler.

use abel_compiler::Prim;
use abel_compiler::wit::{Import, Interface, Item, ItemKind, WitSignature, WitType};
use abel_syntax::Diagnostic;
use std::fmt::Write;
use wit_parser::{
    Docs, Function, FunctionKind, InterfaceId, Resolve, Type, TypeDefKind, TypeId, TypeOwner,
    WorldId, WorldItem,
};

/// The module that a world's own functions are imported from.
const ROOT: &str = "$root";

/// Something that can be a namespace.
#[derive(Clone, Copy)]
enum Source {
    Interface(InterfaceId),
    World(WorldId),
}

fn unsupported(what: &str) -> String {
    format!("{what} aren't supported yet")
}

/// Whether a type has a stream or future.
fn has_channel(resolve: &Resolve, ty: &Type) -> bool {
    let has = |ty: &Type| has_channel(resolve, ty);
    let Type::Id(id) = ty else { return false };
    match &resolve.types[*id].kind {
        TypeDefKind::Stream(_) | TypeDefKind::Future(_) => true,
        TypeDefKind::Type(ty) | TypeDefKind::List(ty) | TypeDefKind::Option(ty) => has(ty),
        TypeDefKind::Result(result) => [&result.ok, &result.err].into_iter().flatten().any(has),
        TypeDefKind::Tuple(tuple) => tuple.types.iter().any(has),
        TypeDefKind::Record(record) => record.fields.iter().any(|field| has(&field.ty)),
        TypeDefKind::Variant(all) => all.cases.iter().any(|case| case.ty.as_ref().is_some_and(has)),
        _ => false,
    }
}

/// The type of the items of a list, stream or future, which can't have owners of their own.
fn map_item(resolve: &Resolve, ty: &Type) -> Result<Box<WitType>, String> {
    match has_channel(resolve, ty) {
        true => Err(unsupported("lists, streams and futures of streams or futures")),
        false => map_type(resolve, ty).map(Box::new),
    }
}

pub fn map_type(resolve: &Resolve, ty: &Type) -> Result<WitType, String> {
    let optional = |ty: &Option<Type>| match ty {
        Some(ty) => map_type(resolve, ty).map(Box::new),
        None => Ok(Box::new(WitType::Prim(Prim::Unit))),
    };
    let item_or_unit = |ty: &Option<Type>| match ty {
        Some(ty) => map_item(resolve, ty),
        None => Ok(Box::new(WitType::Prim(Prim::Unit))),
    };
    Ok(match ty {
        Type::Bool => WitType::Prim(Prim::Bool),
        Type::U8 => WitType::Prim(Prim::U8),
        Type::U16 => WitType::Prim(Prim::U16),
        Type::U32 => WitType::Prim(Prim::U32),
        Type::U64 => WitType::Prim(Prim::U64),
        Type::S8 => WitType::Prim(Prim::S8),
        Type::S16 => WitType::Prim(Prim::S16),
        Type::S32 => WitType::Prim(Prim::S32),
        Type::S64 => WitType::Prim(Prim::S64),
        Type::F32 => WitType::Prim(Prim::F32),
        Type::F64 => WitType::Prim(Prim::F64),
        Type::Char => WitType::Prim(Prim::Char),
        Type::String => WitType::String,
        Type::ErrorContext => return Err(unsupported("`error-context` values")),
        Type::Id(id) => match &resolve.types[*id].kind {
            TypeDefKind::Type(ty) => map_type(resolve, ty)?,
            TypeDefKind::List(item) => WitType::List(map_item(resolve, item)?),
            TypeDefKind::Option(some) => WitType::Option(Box::new(map_type(resolve, some)?)),
            TypeDefKind::Result(result) => {
                WitType::Result(optional(&result.ok)?, optional(&result.err)?)
            }
            TypeDefKind::Tuple(tuple) => {
                let parts = tuple.types.iter().map(|ty| map_type(resolve, ty));
                WitType::Tuple(parts.collect::<Result<_, _>>()?)
            }
            TypeDefKind::Record(_) | TypeDefKind::Variant(_) | TypeDefKind::Enum(_) => {
                // Its parts must be supported too.
                map_definition(resolve, *id)?;
                let ty = &resolve.types[*id];
                let home = match ty.owner {
                    TypeOwner::Interface(id) => resolve.id_of(id),
                    TypeOwner::World(id) => world_name(resolve, id),
                    TypeOwner::None => None,
                };
                let home = home.ok_or_else(|| unsupported("types of interfaces without a name"))?;
                WitType::Named(home, ty.name.clone().unwrap())
            }
            TypeDefKind::Stream(item) => WitType::Stream(item_or_unit(item)?),
            TypeDefKind::Future(item) => WitType::Future(item_or_unit(item)?),
            TypeDefKind::Resource | TypeDefKind::Handle(_) => {
                return Err(unsupported("resources"));
            }
            kind => return Err(unsupported(&format!("{} types", kind.as_str()))),
        },
    })
}

/// The definition of a type that has a name.
fn map_definition(resolve: &Resolve, id: TypeId) -> Result<ItemKind, String> {
    Ok(match &resolve.types[id].kind {
        TypeDefKind::Record(record) => {
            let fields = record.fields.iter();
            let fields = fields.map(|f| Ok((f.name.clone(), map_type(resolve, &f.ty)?)));
            ItemKind::Record(fields.collect::<Result<_, String>>()?)
        }
        TypeDefKind::Variant(variant) => {
            let cases = variant.cases.iter().map(|case| {
                let ty = case.ty.as_ref().map(|ty| map_type(resolve, ty)).transpose()?;
                Ok((case.name.clone(), ty))
            });
            ItemKind::Variant(cases.collect::<Result<_, String>>()?)
        }
        TypeDefKind::Enum(all) => {
            ItemKind::Variant(all.cases.iter().map(|case| (case.name.clone(), None)).collect())
        }
        _ => ItemKind::Alias(map_type(resolve, &Type::Id(id))?),
    })
}

pub fn map_function(resolve: &Resolve, function: &Function) -> Result<WitSignature, String> {
    let suspends = match function.kind {
        FunctionKind::Freestanding => false,
        FunctionKind::AsyncFreestanding => true,
        _ => return Err(unsupported("resources")),
    };
    let params = function.params.iter().map(|p| map_type(resolve, &p.ty));
    Ok(WitSignature {
        params: params.collect::<Result<_, _>>()?,
        ret: match &function.result {
            Some(ty) => map_type(resolve, ty)?,
            None => WitType::Prim(Prim::Unit),
        },
        suspends,
    })
}

/// Writes a type as WIT does.
fn show(resolve: &Resolve, ty: &Type) -> String {
    let Type::Id(id) = ty else {
        return match ty {
            Type::ErrorContext => "error-context".into(),
            // The names of the others are the same in lower case.
            _ => format!("{ty:?}").to_lowercase(),
        };
    };
    let def = &resolve.types[*id];
    if let Some(name) = &def.name {
        return name.clone();
    }
    let show = |ty: &Type| show(resolve, ty);
    let list = |types: &[Type]| types.iter().map(show).collect::<Vec<_>>().join(", ");
    match &def.kind {
        TypeDefKind::List(item) => format!("list<{}>", show(item)),
        TypeDefKind::Option(some) => format!("option<{}>", show(some)),
        TypeDefKind::Tuple(tuple) => format!("tuple<{}>", list(&tuple.types)),
        TypeDefKind::Result(result) => match (&result.ok, &result.err) {
            (None, None) => "result".into(),
            (Some(ok), None) => format!("result<{}>", show(ok)),
            (None, Some(err)) => format!("result<_, {}>", show(err)),
            (Some(ok), Some(err)) => format!("result<{}, {}>", show(ok), show(err)),
        },
        TypeDefKind::Type(ty) => show(ty),
        TypeDefKind::Stream(Some(item)) => format!("stream<{}>", show(item)),
        TypeDefKind::Future(Some(item)) => format!("future<{}>", show(item)),
        kind => kind.as_str().into(),
    }
}

/// Writes out the full type of an imported function, for comparing it with what a
/// component has.
pub fn structure(resolve: &Resolve, import: &Import) -> Option<String> {
    let find = |world: WorldId| {
        let world = &resolve.worlds[world];
        world.imports.values().chain(world.exports.values()).find_map(|item| match item {
            WorldItem::Function(function) if function.name == import.name => Some(function),
            _ => None,
        })
    };
    let function = if import.module == ROOT {
        resolve.worlds.iter().find_map(|(id, _)| find(id))?
    } else {
        let is_same = |id| resolve.id_of(id).as_ref() == Some(&import.module);
        let (_, interface) = resolve.interfaces.iter().find(|(id, _)| is_same(*id))?;
        interface.functions.get(&import.name)?
    };
    let params: Vec<_> = (function.params.iter())
        .map(|p| format!("{}: {}", p.name, expand(resolve, &p.ty)))
        .collect();
    let ret = function.result.as_ref().map(|ty| format!(" -> {}", expand(resolve, ty)));
    let kind = match function.kind {
        FunctionKind::AsyncFreestanding => "async func",
        _ => "func",
    };
    Some(format!("{kind}({}){}", params.join(", "), ret.unwrap_or_default()))
}

fn expand(resolve: &Resolve, ty: &Type) -> String {
    let Type::Id(id) = ty else { return show(resolve, ty) };
    let expand = |ty: &Type| expand(resolve, ty);
    let part = |name: &str, ty: &Option<Type>| match ty {
        Some(ty) => format!("{name}({})", expand(ty)),
        None => name.to_owned(),
    };
    let join = |parts: Vec<String>| parts.join(", ");
    match &resolve.types[*id].kind {
        TypeDefKind::Type(ty) => expand(ty),
        TypeDefKind::List(item) => format!("list<{}>", expand(item)),
        TypeDefKind::Option(some) => format!("option<{}>", expand(some)),
        TypeDefKind::Stream(Some(item)) => format!("stream<{}>", expand(item)),
        TypeDefKind::Future(Some(item)) => format!("future<{}>", expand(item)),
        TypeDefKind::Tuple(tuple) => {
            format!("tuple<{}>", join(tuple.types.iter().map(expand).collect()))
        }
        TypeDefKind::Result(r) => format!("result<{}, {}>", part("ok", &r.ok), part("err", &r.err)),
        TypeDefKind::Record(record) => {
            let field = |f: &wit_parser::Field| format!("{}: {}", f.name, expand(&f.ty));
            format!("record {{ {} }}", join(record.fields.iter().map(field).collect()))
        }
        TypeDefKind::Variant(variant) => {
            let case = |case: &wit_parser::Case| part(&case.name, &case.ty);
            format!("variant {{ {} }}", join(variant.cases.iter().map(case).collect()))
        }
        TypeDefKind::Enum(all) => {
            format!("enum {{ {} }}", join(all.cases.iter().map(|case| case.name.clone()).collect()))
        }
        kind => kind.as_str().into(),
    }
}

/// Writes interface items as text, remembering where everything is.
struct Writer<'a> {
    resolve: &'a Resolve,
    text: String,
    items: Vec<Item>,
}

impl Writer<'_> {
    fn docs(&mut self, docs: &Docs) -> Option<String> {
        let docs = docs.contents.as_ref()?.trim();
        for line in docs.lines() {
            writeln!(self.text, "/// {line}").unwrap();
        }
        Some(docs.to_owned())
    }

    fn push(&mut self, text: &str) -> std::ops::Range<u32> {
        let start = self.text.len() as u32;
        self.text.push_str(text);
        start..self.text.len() as u32
    }

    fn ty(&mut self, name: &str, id: TypeId) {
        let resolve = self.resolve;
        let def = &resolve.types[id];
        let docs = self.docs(&def.docs);
        let parts = |parts: Vec<String>| format!(" {{ {} }}", parts.join(", "));
        let (keyword, rest) = match &def.kind {
            TypeDefKind::Record(record) => {
                let field = |f: &wit_parser::Field| format!("{}: {}", f.name, show(resolve, &f.ty));
                ("record", parts(record.fields.iter().map(field).collect()))
            }
            TypeDefKind::Variant(variant) => {
                let case = |case: &wit_parser::Case| match &case.ty {
                    Some(ty) => format!("{}({})", case.name, show(resolve, ty)),
                    None => case.name.clone(),
                };
                ("variant", parts(variant.cases.iter().map(case).collect()))
            }
            TypeDefKind::Enum(all) => {
                ("enum", parts(all.cases.iter().map(|case| case.name.clone()).collect()))
            }
            TypeDefKind::Type(ty) => ("type", format!(" = {};", show(resolve, ty))),
            kind => (kind.as_str(), ";".into()),
        };
        self.push(&format!("{keyword} "));
        let at = self.push(name);
        self.push(&format!("{rest}\n\n"));
        let kind = map_definition(resolve, id).unwrap_or_else(ItemKind::Unsupported);
        self.items.push(Item { name: name.to_owned(), at, docs, kind });
    }

    fn function(&mut self, module: &str, function: &Function) {
        let docs = self.docs(&function.docs);
        let at = self.push(&function.name);
        let suspends = function.kind.is_async();
        self.push(if suspends { ": async func(" } else { ": func(" });
        let mut params = Vec::new();
        for (i, param) in function.params.iter().enumerate() {
            self.push(if i > 0 { ", " } else { "" });
            params.push(self.push(&format!("{}: {}", param.name, show(self.resolve, &param.ty))));
        }
        self.push(")");
        if let Some(ty) = &function.result {
            self.push(&format!(" -> {}", show(self.resolve, ty)));
        }
        self.push(";\n\n");
        let import = import(module, function);
        let kind = match map_function(self.resolve, function) {
            Ok(signature) => ItemKind::Function { import, signature, params },
            Err(reason) => ItemKind::Unsupported(reason),
        };
        self.items.push(Item { name: function.name.clone(), at, docs, kind });
    }
}

fn import(module: &str, function: &Function) -> Import {
    let suspends = function.kind.is_async();
    Import { module: module.to_owned(), name: function.name.clone(), suspends }
}

fn world_name(resolve: &Resolve, id: WorldId) -> Option<String> {
    let world = &resolve.worlds[id];
    Some(resolve.id_of_name(world.package?, &world.name))
}

/// The name without its version.
pub fn unversioned(name: &str) -> &str {
    name.split_once('@').map_or(name, |(name, _)| name)
}

pub fn interface(resolve: &Resolve, name: &str) -> Result<Interface, Diagnostic> {
    let interfaces = resolve
        .interfaces
        .iter()
        .filter_map(|(id, _)| Some((resolve.id_of(id)?, Source::Interface(id))));
    let worlds = resolve
        .worlds
        .iter()
        .filter_map(|(id, _)| Some((world_name(resolve, id)?, Source::World(id))));
    let mut all: Vec<_> = interfaces.chain(worlds).collect();
    all.sort_by(|a, b| a.0.cmp(&b.0));
    let list = |names: &mut dyn Iterator<Item = &(String, Source)>| {
        names.map(|(name, _)| format!("\"{name}\"")).collect::<Vec<_>>().join(", ")
    };
    let found: Vec<_> =
        all.iter().filter(|(full, _)| full == name || unversioned(full) == name).collect();
    let (full, source) = match found[..] {
        [found] => found,
        [] => {
            let message = format!("can't find the WIT interface `{name}`");
            let known: Vec<_> =
                all.iter().filter(|(_, source)| matches!(source, Source::Interface(_))).collect();
            let base = unversioned(name);
            let same: Vec<_> =
                known.iter().copied().filter(|(full, _)| unversioned(full) == base).collect();
            let shown = if same.is_empty() { &known } else { &same };
            let more = shown.len().saturating_sub(10);
            let mut names = list(&mut shown.iter().take(10).copied());
            if more > 0 {
                write!(names, " and {more} more").unwrap();
            }
            return Err(Diagnostic::new(message).note(match names.is_empty() {
                true => "the project's WIT packages have no interfaces".to_owned(),
                false => format!("the project's WIT packages have {names}"),
            }));
        }
        _ => {
            let message = format!("the project has several versions of `{name}`");
            let versions = list(&mut found.into_iter());
            return Err(Diagnostic::new(message).note(format!("choose one of {versions}")));
        }
    };
    let mut writer = Writer { resolve, text: String::new(), items: Vec::new() };
    match source {
        Source::Interface(id) => {
            let interface = &resolve.interfaces[*id];
            for (name, id) in &interface.types {
                writer.ty(name, *id);
            }
            for function in interface.functions.values() {
                writer.function(full, function);
            }
        }
        Source::World(id) => {
            for (key, item) in &resolve.worlds[*id].imports {
                match item {
                    WorldItem::Type { id, .. } => writer.ty(&resolve.name_world_key(key), *id),
                    WorldItem::Function(function) => writer.function(ROOT, function),
                    WorldItem::Interface { .. } => {}
                }
            }
        }
    }
    Ok(Interface { name: full.clone(), text: writer.text, items: writer.items })
}

/// Everything that a world imports, by the names that core modules use.
pub fn world_imports(resolve: &Resolve, id: WorldId) -> Vec<Import> {
    let mut all = Vec::new();
    for (key, item) in &resolve.worlds[id].imports {
        match item {
            WorldItem::Function(function) => {
                all.push(import(ROOT, function));
            }
            WorldItem::Interface { id, .. } => {
                let module = resolve.name_world_key(key);
                let functions = resolve.interfaces[*id].functions.values();
                all.extend(functions.map(|function| import(&module, function)));
            }
            WorldItem::Type { .. } => {}
        }
    }
    all
}
