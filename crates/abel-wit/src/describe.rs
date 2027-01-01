//! Describes WIT interfaces to the compiler.

use abel_compiler::Prim;
use abel_compiler::wit::{Import, Interface, Item, ItemKind, WitSignature, WitType};
use abel_syntax::Diagnostic;
use std::fmt::Write;
use wit_parser::{
    Docs, Function, Handle, InterfaceId, Resolve, Type, TypeDefKind, TypeId, TypeOwner, WorldId,
    WorldItem,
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

/// Whether a type is or has something that `is_wanted` accepts.
fn has(resolve: &Resolve, ty: &Type, is_wanted: &dyn Fn(TypeId) -> bool) -> bool {
    let has = |ty: &Type| has(resolve, ty, is_wanted);
    let Type::Id(id) = ty else { return false };
    let is_part = match &resolve.types[*id].kind {
        TypeDefKind::Type(ty) | TypeDefKind::List(ty) | TypeDefKind::Option(ty) => has(ty),
        TypeDefKind::Stream(item) | TypeDefKind::Future(item) => item.as_ref().is_some_and(has),
        TypeDefKind::Handle(Handle::Own(id) | Handle::Borrow(id)) => has(&Type::Id(*id)),
        TypeDefKind::Result(result) => [&result.ok, &result.err].into_iter().flatten().any(has),
        TypeDefKind::Tuple(tuple) => tuple.types.iter().any(has),
        TypeDefKind::Map(key, value) => has(key) || has(value),
        TypeDefKind::Record(record) => record.fields.iter().any(|field| has(&field.ty)),
        TypeDefKind::Variant(all) => all.cases.iter().any(|case| case.ty.as_ref().is_some_and(has)),
        _ => false,
    };
    is_part || is_wanted(*id)
}

fn has_resource(resolve: &Resolve, ty: &Type) -> bool {
    has(resolve, ty, &|id| matches!(resolve.types[id].kind, TypeDefKind::Resource))
}

/// The type of the items of a list, stream or future. Those of a future have an owner if they
/// are or have resources. Those of the others share them.
fn map_item(resolve: &Resolve, ty: &Type, is_future: bool) -> Result<Box<WitType>, String> {
    let kind = |id| &resolve.types[id].kind;
    let is_channel = |id| matches!(kind(id), TypeDefKind::Stream(_) | TypeDefKind::Future(_));
    if has(resolve, ty, &is_channel) {
        return Err(unsupported("lists, streams and futures of streams or futures"));
    }
    match is_future {
        true => map_type(resolve, ty).map(Box::new),
        false => map_shared(resolve, ty).map(Box::new),
    }
}

/// The same as `map_type`, but the resources in it are shared.
fn map_shared(resolve: &Resolve, ty: &Type) -> Result<WitType, String> {
    let optional = |ty: &Option<Type>| match ty {
        Some(ty) => map_shared(resolve, ty).map(Box::new),
        None => Ok(Box::new(WitType::Prim(Prim::Unit))),
    };
    let Type::Id(id) = ty else { return map_type(resolve, ty) };
    if !has_resource(resolve, ty) {
        return map_type(resolve, ty);
    }
    Ok(match &resolve.types[*id].kind {
        TypeDefKind::Type(ty) => map_shared(resolve, ty)?,
        TypeDefKind::Resource | TypeDefKind::Handle(Handle::Own(_)) => {
            WitType::Shared(Box::new(map_type(resolve, ty)?))
        }
        TypeDefKind::Option(some) => WitType::Option(Box::new(map_shared(resolve, some)?)),
        TypeDefKind::Result(result) => {
            WitType::Result(optional(&result.ok)?, optional(&result.err)?)
        }
        TypeDefKind::Tuple(tuple) => {
            let parts = tuple.types.iter().map(|ty| map_shared(resolve, ty));
            WitType::Tuple(parts.collect::<Result<_, _>>()?)
        }
        // Its fields have the types that they have elsewhere.
        TypeDefKind::Record(_) | TypeDefKind::Variant(_) => {
            return Err(unsupported("lists and streams of records or variants with resources"));
        }
        _ => map_type(resolve, ty)?,
    })
}

/// The type of a parameter, and whether the function only borrows it.
fn map_param(resolve: &Resolve, ty: &Type) -> Result<(WitType, bool), String> {
    if let Type::Id(id) = ty {
        match &resolve.types[*id].kind {
            TypeDefKind::Type(ty) => return map_param(resolve, ty),
            TypeDefKind::Handle(Handle::Borrow(id)) => {
                return Ok((map_type(resolve, &Type::Id(*id))?, true));
            }
            _ => {}
        }
    }
    Ok((map_type(resolve, ty)?, false))
}

pub fn map_type(resolve: &Resolve, ty: &Type) -> Result<WitType, String> {
    let optional = |ty: &Option<Type>| match ty {
        Some(ty) => map_type(resolve, ty).map(Box::new),
        None => Ok(Box::new(WitType::Prim(Prim::Unit))),
    };
    let item_or_unit = |ty: &Option<Type>, is_future| match ty {
        Some(ty) => map_item(resolve, ty, is_future),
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
            TypeDefKind::List(item) => WitType::List(map_item(resolve, item, false)?),
            TypeDefKind::Option(some) => WitType::Option(Box::new(map_type(resolve, some)?)),
            TypeDefKind::Result(result) => {
                WitType::Result(optional(&result.ok)?, optional(&result.err)?)
            }
            TypeDefKind::Tuple(tuple) => {
                let parts = tuple.types.iter().map(|ty| map_type(resolve, ty));
                WitType::Tuple(parts.collect::<Result<_, _>>()?)
            }
            TypeDefKind::Record(_)
            | TypeDefKind::Variant(_)
            | TypeDefKind::Enum(_)
            | TypeDefKind::Flags(_)
            | TypeDefKind::Resource => {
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
            TypeDefKind::Map(key, value) => {
                // Values with one owner can't be in a map. Shared ones could, but a map that
                // is made anew from what was lent would have to give them back.
                let is_handle = |id| {
                    let kind = &resolve.types[id].kind;
                    matches!(
                        kind,
                        TypeDefKind::Resource | TypeDefKind::Stream(_) | TypeDefKind::Future(_)
                    )
                };
                if has(resolve, value, &is_handle) {
                    return Err(unsupported("maps of resources, streams or futures"));
                }
                let part = |ty| map_type(resolve, ty).map(Box::new);
                WitType::Map(part(key)?, part(value)?)
            }
            TypeDefKind::Stream(Some(item)) | TypeDefKind::Future(Some(item))
                if has(resolve, item, &|id| {
                    matches!(resolve.types[id].kind, TypeDefKind::List(_))
                        && has_resource(resolve, &Type::Id(id))
                }) =>
            {
                return Err(unsupported("streams and futures of lists with resources"));
            }
            TypeDefKind::Stream(item) => WitType::Stream(item_or_unit(item, false)?),
            TypeDefKind::Future(item) => WitType::Future(item_or_unit(item, true)?),
            TypeDefKind::Handle(Handle::Own(id)) => map_type(resolve, &Type::Id(*id))?,
            TypeDefKind::Handle(Handle::Borrow(_)) => {
                return Err(unsupported("`borrow` types inside of others"));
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
        TypeDefKind::Flags(all) if (1..=32).contains(&all.flags.len()) => {
            ItemKind::Flags(all.flags.iter().map(|flag| flag.name.clone()).collect())
        }
        TypeDefKind::Flags(_) => return Err(unsupported("types of more than 32 flags")),
        TypeDefKind::Resource => ItemKind::Resource(match resolve.types[id].owner {
            TypeOwner::Interface(id) => {
                let name = resolve.id_of(id);
                name.ok_or_else(|| unsupported("types of interfaces without a name"))?
            }
            _ => ROOT.to_owned(),
        }),
        _ => ItemKind::Alias(map_type(resolve, &Type::Id(id))?),
    })
}

pub fn map_function(resolve: &Resolve, function: &Function) -> Result<WitSignature, String> {
    let params = function.params.iter().map(|p| map_param(resolve, &p.ty));
    let (params, borrows) = params.collect::<Result<Vec<_>, _>>()?.into_iter().unzip();
    Ok(WitSignature {
        params,
        borrows,
        ret: match &function.result {
            Some(ty) => map_type(resolve, ty)?,
            None => WitType::Prim(Prim::Unit),
        },
        suspends: function.kind.is_async(),
    })
}

/// The same for a function that a world exports, where resources can be the program's own.
pub fn map_export(
    resolve: &Resolve,
    world: WorldId,
    function: &Function,
) -> Result<WitSignature, String> {
    let is_exported = |id: TypeId| exported_resource(resolve, world, id).is_some();
    for ty in function.params.iter().map(|p| &p.ty).chain(&function.result) {
        let has_named = |id: TypeId| {
            let kind = &resolve.types[id].kind;
            matches!(kind, TypeDefKind::Record(_) | TypeDefKind::Variant(_))
                && has(resolve, &Type::Id(id), &is_exported)
        };
        if has(resolve, ty, &has_named) {
            return Err(unsupported("records and variants with exported resources"));
        }
        let is_channel = |id: TypeId| {
            matches!(resolve.types[id].kind, TypeDefKind::Stream(_) | TypeDefKind::Future(_))
                && has(resolve, &Type::Id(id), &is_exported)
        };
        if has(resolve, ty, &is_channel) {
            return Err(unsupported("streams and futures of exported resources"));
        }
    }
    let mut signature = map_function(resolve, function)?;
    let all: Vec<_> = (resolve.types.iter())
        .filter_map(|(id, _)| exported_resource(resolve, world, id))
        .collect();
    for ty in signature.params.iter_mut().chain([&mut signature.ret]) {
        mark_exported(ty, &all);
    }
    Ok(signature)
}

/// The interface and name of a resource that a world exports.
pub fn exported_resource(
    resolve: &Resolve,
    world: WorldId,
    id: TypeId,
) -> Option<(String, String)> {
    let ty = &resolve.types[id];
    let (TypeDefKind::Resource, TypeOwner::Interface(owner)) = (&ty.kind, ty.owner) else {
        return None;
    };
    let is_exported =
        |item: &WorldItem| matches!(item, WorldItem::Interface { id, .. } if *id == owner);
    let mut exports = resolve.worlds[world].exports.values();
    exports.any(is_exported).then_some(())?;
    Some((resolve.id_of(owner)?, ty.name.clone()?))
}

/// Tells the resources that the program exports from those that it imports. Nothing shares
/// these, because their handles do that themselves.
fn mark_exported(ty: &mut WitType, all: &[(String, String)]) {
    match ty {
        WitType::Named(interface, name)
            if all.iter().any(|known| (&known.0, &known.1) == (&*interface, &*name)) =>
        {
            *ty = WitType::Exported(std::mem::take(interface), std::mem::take(name));
        }
        WitType::Shared(inner) => {
            mark_exported(inner, all);
            if matches!(**inner, WitType::Exported(..)) {
                *ty = std::mem::replace(&mut **inner, WitType::String);
            }
        }
        WitType::List(inner)
        | WitType::Option(inner)
        | WitType::Stream(inner)
        | WitType::Future(inner) => mark_exported(inner, all),
        WitType::Result(a, b) | WitType::Map(a, b) => {
            [a, b].into_iter().for_each(|ty| mark_exported(ty, all))
        }
        WitType::Tuple(parts) => parts.iter_mut().for_each(|ty| mark_exported(ty, all)),
        WitType::Prim(_) | WitType::String | WitType::Named(..) | WitType::Exported(..) => {}
    }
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
        TypeDefKind::Map(key, value) => format!("map<{}>", list(&[*key, *value])),
        TypeDefKind::Result(result) => match (&result.ok, &result.err) {
            (None, None) => "result".into(),
            (Some(ok), None) => format!("result<{}>", show(ok)),
            (None, Some(err)) => format!("result<_, {}>", show(err)),
            (Some(ok), Some(err)) => format!("result<{}, {}>", show(ok), show(err)),
        },
        TypeDefKind::Type(ty) => show(ty),
        TypeDefKind::Stream(Some(item)) => format!("stream<{}>", show(item)),
        TypeDefKind::Future(Some(item)) => format!("future<{}>", show(item)),
        TypeDefKind::Handle(Handle::Own(id)) => show(&Type::Id(*id)),
        TypeDefKind::Handle(Handle::Borrow(id)) => format!("borrow<{}>", show(&Type::Id(*id))),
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
    let kind = if function.kind.is_async() { "async func" } else { "func" };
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
        TypeDefKind::Map(key, value) => format!("map<{}, {}>", expand(key), expand(value)),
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
        TypeDefKind::Flags(all) => {
            format!("flags {{ {} }}", join(all.flags.iter().map(|f| f.name.clone()).collect()))
        }
        // Components don't say which resource it is.
        TypeDefKind::Handle(Handle::Own(_)) => "own".into(),
        TypeDefKind::Handle(Handle::Borrow(_)) => "borrow".into(),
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
            TypeDefKind::Flags(all) => {
                ("flags", parts(all.flags.iter().map(|flag| flag.name.clone()).collect()))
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
        let at = self.push(&own_name(function));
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
        self.items.push(Item { name: own_name(function), at, docs, kind });
    }
}

/// The name of a function in Abel. Those of a resource have its name too.
pub fn own_name(function: &Function) -> String {
    match function.name.strip_prefix('[').and_then(|name| name.split_once(']')) {
        Some(("constructor", name)) => format!("->{name}"),
        Some((_, name)) => name.to_owned(),
        None => function.name.clone(),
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
            // Those of WASI are always there, and don't help with others.
            let is_wasi = |name: &str| name.starts_with("wasi:");
            let known: Vec<_> =
                known.into_iter().filter(|(full, _)| is_wasi(full) == is_wasi(name)).collect();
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
