//! Namespaces for WIT interfaces.
//!
//! The compiler doesn't read WIT itself. The [`Wit`] trait describes interfaces, and
//! each one that is used becomes a namespace with its types and functions. An imported
//! function is a function whose code is only the call of the import.

use crate::calls::Calls;
use crate::compiler::{Compiler, one};
use crate::infer::Request;
use crate::ir::{Code, Expr, ExprKind, Function};
use crate::modes::Modes;
use crate::owned::Ownership;
use crate::state::{Case, Class, Def, DefKind, Export, Field, Namespace, State, TypeDef, TypeKind};
use crate::types::{Con, Prim, Signature, Type, TypeId};
use crate::{DefId, LocalId};
use abel_syntax::{Diagnostic, Form, Kind, Span};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::ops::Range;
use std::sync::Arc;

/// The start of the message about a resource that no type is exported as.
pub(crate) const UNIMPLEMENTED: &str = "nothing implements the resource";

/// A type in a WIT package.
#[derive(Clone, Debug, PartialEq)]
pub enum WitType {
    Prim(Prim),
    String,
    List(Box<WitType>),
    Option(Box<WitType>),
    /// A missing type is `unit`.
    Result(Box<WitType>, Box<WitType>),
    Tuple(Vec<WitType>),
    /// The type of the items is `unit` if there are none.
    Stream(Box<WitType>),
    Future(Box<WitType>),
    /// Something with an owner in a list or stream, where Abel shares it.
    Shared(Box<WitType>),
    /// A resource that the program itself exports, by its interface and name.
    Exported(String, String),
    /// A record, variant, enum or type of flags, by the full name of its interface and its own name.
    Named(String, String),
}

#[derive(Clone, Debug)]
pub struct WitSignature {
    pub params: Vec<WitType>,
    /// Which parameters are handles that the function gives back.
    pub borrows: Vec<bool>,
    pub ret: WitType,
    /// Whether it is an `async func`.
    pub suspends: bool,
}

/// What a WIT world says about an exported function.
pub struct ExportType {
    /// The name that `wit-component` expects the core function to have.
    pub core_name: String,
    /// The full name, which finds only this function.
    pub path: String,
    pub signature: WitSignature,
    /// Names the WIT function in messages.
    pub description: String,
}

/// An interface, or a world with the types and functions that it has outside of
/// interfaces.
pub struct Interface {
    /// The name with its version.
    pub name: String,
    /// The items as text, for messages to point at.
    pub text: String,
    pub items: Vec<Item>,
}

pub struct Item {
    pub name: String,
    /// Where the name is in the text.
    pub at: Range<u32>,
    pub docs: Option<String>,
    pub kind: ItemKind,
}

pub enum ItemKind {
    Record(Vec<(String, WitType)>),
    Flags(Vec<String>),
    /// Cases with what they hold. An enum is a variant whose cases hold nothing.
    Variant(Vec<(String, Option<WitType>)>),
    /// A resource, with the module that core modules import what drops it from.
    Resource(String),
    /// Another name for a type.
    Alias(WitType),
    Function {
        import: Import,
        signature: WitSignature,
        /// Where the parameters are in the text.
        params: Vec<Range<u32>>,
    },
    /// Something that Abel can't use yet, with the reason.
    Unsupported(String),
}

/// An imported function, by its names in a core module.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Import {
    pub module: String,
    pub name: String,
    /// Whether the caller may have to wait for the result.
    pub suspends: bool,
}

impl Import {
    /// Whether it is a function of the canonical ABI, and not one of an interface. Those of
    /// resources have names like these.
    pub fn is_builtin(&self) -> bool {
        let kind = self.name.strip_prefix('[').and_then(|name| name.split_once(']'));
        kind.is_some_and(|(kind, _)| !["method", "static", "constructor"].contains(&kind))
    }
}

/// The WIT packages that a program can use.
pub trait Wit {
    /// Matches an `^:export` mark with a function of the program's world. Without a
    /// world, the types of exports are inferred.
    fn export(
        &self,
        name: &str,
        export: &Export,
        arity: usize,
    ) -> Result<Option<ExportType>, Diagnostic>;

    /// Matches an `^:export` mark of a type with a resource of an interface that the program
    /// exports. Returns the full name of the interface and that of the resource.
    fn export_type(&self, name: &str, export: &Export) -> Result<(String, String), Diagnostic>;

    /// Describes an interface. Its version can be left out if there is only one. The
    /// error has no source position yet.
    fn interface(&self, name: &str) -> Result<Interface, Diagnostic>;

    /// Whether the interfaces of WASI are those that come with Abel.
    fn has_standard_wasi(&self) -> bool {
        false
    }
}

/// No WIT packages at all.
pub struct NoWit;

impl Wit for NoWit {
    fn export(&self, _: &str, _: &Export, _: usize) -> Result<Option<ExportType>, Diagnostic> {
        Ok(None)
    }

    fn export_type(&self, _: &str, export: &Export) -> Result<(String, String), Diagnostic> {
        Err(Diagnostic::at(export.span, "exporting a type needs a WIT world", "")
            .note("name the project's world in `abel.edn`"))
    }

    fn interface(&self, name: &str) -> Result<Interface, Diagnostic> {
        Err(Diagnostic::new(format!("can't find the WIT interface `{name}`"))
            .note("only a project can use WIT; name its packages with `:wit` in `abel.edn`"))
    }
}

/// The interfaces of the standard streams.
const OUTPUT: &[&str] = &["wasi:cli/stderr@0.3.0", "wasi:cli/stdout@0.3.0"];
const INPUT: &[&str] = &["wasi:cli/stdin@0.3.0"];

impl State {
    /// The interfaces of the standard streams that a function of the library calls itself.
    pub fn standard_streams(&self, id: DefId) -> &'static [&'static str] {
        let is = |name: &str| self.core_def(name) == Some(id);
        match () {
            () if is("start-output") => OUTPUT,
            () if is("read-input") => INPUT,
            () => &[],
        }
    }

    /// The session globals that hold what is called instead of imports. They are zero
    /// while that is nothing.
    pub fn replacements(&self) -> impl Iterator<Item = &DefKind> {
        self.replacements.values().map(|id| self.def(*id).kind())
    }

    /// The import that a value holds the replacement of.
    pub(crate) fn replaced_import(&self, value: DefId) -> Option<DefId> {
        self.replacements.iter().find(|(_, held)| **held == value).map(|(import, _)| *import)
    }

    /// The import that a definition stands for.
    pub fn import(&self, id: DefId) -> Option<&Import> {
        let Some(DefKind::Function { code, .. }) = &self.defs.get(id.0 as usize)?.kind else {
            return None;
        };
        // A broken function can have no code.
        match &code.functions.first()?.body.kind {
            ExprKind::Import(import, _) => Some(import),
            _ => None,
        }
    }
}

impl Compiler {
    /// Makes a namespace for an interface, unless there is one. Returns its full name.
    pub(crate) fn require_interface(
        &mut self,
        name: &str,
        span: Span,
    ) -> Result<String, Vec<Diagnostic>> {
        if self.state.namespaces.contains_key(name) && self.describing.is_empty() {
            return Ok(name.to_owned());
        }
        let interface = self.wit.interface(name).map_err(|mut diagnostic| {
            let label = abel_syntax::Label { span, text: String::new() };
            diagnostic.labels.insert(0, label);
            one(diagnostic)
        })?;
        let full = interface.name;
        if let Some(user) = self.describing.last() {
            self.needs.entry(user.clone()).or_default().insert(full.clone());
        }
        if self.state.namespaces.contains_key(&full) || self.wake(&full) {
            return Ok(full);
        }
        self.describing.push(full.clone());
        let result = self.define_interface(full, interface.text, interface.items, span);
        self.describing.pop();
        result
    }

    fn define_interface(
        &mut self,
        full: String,
        text: String,
        items: Vec<Item>,
        span: Span,
    ) -> Result<String, Vec<Diagnostic>> {
        self.state.namespaces.insert(full.clone(), Namespace::default());
        let file = self.sources.add(full.clone(), text);
        let place = |at: &Range<u32>| Span { file, start: at.start, end: at.end };

        // The names of cases must differ from all others in a namespace, but not in
        // WIT. Those that don't are written with the type's name as well.
        let (mut names, mut repeated) = (BTreeSet::new(), BTreeSet::new());
        for item in &items {
            let cases = match &item.kind {
                ItemKind::Variant(cases) => &cases[..],
                _ => &[],
            };
            for name in cases.iter().map(|(name, _)| name).chain([&item.name]) {
                if !names.insert(name.clone()) {
                    repeated.insert(name.clone());
                }
            }
        }
        for item in items {
            let at = place(&item.at);
            let mut resource = None;
            let is_flags = matches!(item.kind, ItemKind::Flags(_));
            let kind = match item.kind {
                ItemKind::Resource(module) => {
                    resource = Some(module.into());
                    // Only the compiler sees this. The number is gone once it is given away.
                    let ty = Type::new(Con::Atom, [Prim::U32.into()]);
                    TypeKind::Record(vec![Field {
                        name: "handle".into(),
                        ty,
                        modes: Modes::Plain,
                        span: at,
                    }])
                }
                ItemKind::Flags(names) => {
                    let ty = Type::from(Prim::Bool);
                    let field =
                        |name| Field { name, ty: ty.clone(), modes: Modes::Plain, span: at };
                    TypeKind::Record(names.into_iter().map(field).collect())
                }
                ItemKind::Record(fields) => {
                    let field = |(name, ty): (String, WitType)| {
                        self.wit_type(&ty, span).map(|ty| Field {
                            name,
                            ty,
                            modes: Modes::Plain,
                            span: at,
                        })
                    };
                    TypeKind::Record(fields.into_iter().map(field).collect::<Result<_, _>>()?)
                }
                ItemKind::Variant(cases) => {
                    let case = |(name, ty): (String, Option<WitType>)| {
                        let name = match repeated.contains(&name) {
                            true => format!("{}.{name}", item.name),
                            false => name,
                        };
                        let field = |ty: &WitType| {
                            let ty = self.wit_type(ty, span)?;
                            // WIT has no name for it.
                            Ok::<_, Vec<Diagnostic>>(Field {
                                name: "value".into(),
                                ty,
                                modes: Modes::Plain,
                                span: at,
                            })
                        };
                        let fields = ty.iter().map(field).collect::<Result<_, _>>()?;
                        Ok::<_, Vec<Diagnostic>>(Case { name, fields, span: at })
                    };
                    TypeKind::Variant(cases.into_iter().map(case).collect::<Result<_, _>>()?)
                }
                ItemKind::Alias(ty) => {
                    let ty = self.wit_type(&ty, span)?;
                    match ty.named().map(|named| self.state.type_def(named.id).def) {
                        Some(def) => {
                            self.add_cases(&full, def);
                            let namespace = self.state.namespaces.get_mut(&full).unwrap();
                            namespace.defs.insert(item.name, def);
                        }
                        None => {
                            let namespace = self.state.namespaces.get_mut(&full).unwrap();
                            namespace.type_names.insert(item.name, ty);
                        }
                    }
                    continue;
                }
                ItemKind::Unsupported(reason) => {
                    let namespace = self.state.namespaces.get_mut(&full).unwrap();
                    namespace.unsupported.insert(item.name, reason);
                    continue;
                }
                ItemKind::Function { import, signature, params } => {
                    let borrows = signature.borrows.clone();
                    let signature = self.wit_signature(&signature, span)?;
                    self.add_channels(&signature)?;
                    for (index, key) in self.state.channels_of(&signature).into_iter().enumerate() {
                        let all = self.state.channels.entry(key).or_default();
                        all.push((import.clone(), index as u32));
                    }
                    let owned = signature.params.iter().zip(&borrows);
                    let takes = owned.map(|(ty, borrows)| self.state.is_owned(ty) && !borrows);
                    let ownership = Ownership { takes: takes.collect(), ..Ownership::default() };
                    let kind = DefKind::Function {
                        slot: self.slots(),
                        code: Arc::new(import_code(import, borrows, &signature, at)),
                        signature,
                    };
                    self.reserve_slots(1);
                    let params = params.iter().map(place).collect();
                    let id = self.add_wit_def(&full, item.name, at, item.docs, kind, params);
                    self.state.def_mut(id).ownership = ownership.normal();
                    self.add_replacement(id);
                    continue;
                }
            };
            let type_id = TypeId(self.state.types.len() as u32);
            let kind_of_def = DefKind::Type(type_id);
            let name = item.name.clone();
            let def = self.add_wit_def(&full, item.name, at, item.docs, kind_of_def, Vec::new());
            self.state.types.push(Arc::new(TypeDef {
                name,
                def,
                params: 0,
                is_owned: resource.is_some(),
                resource,
                exported: None,
                is_flags,
                kind,
            }));
            self.add_cases(&full, def);
        }
        Ok(full)
    }

    fn add_wit_def(
        &mut self,
        namespace: &str,
        name: String,
        span: Span,
        docs: Option<String>,
        kind: DefKind,
        param_spans: Vec<Span>,
    ) -> DefId {
        let id = DefId(self.state.defs.len() as u32);
        let class = match kind {
            DefKind::Type(_) => Class::Type,
            _ => Class::Function,
        };
        self.state.namespaces.get_mut(namespace).unwrap().defs.insert(name.clone(), id);
        // It can't be redefined and uses no definitions, so its form is never read.
        let form = Form::new(Kind::Vector(Vec::new()), span);
        let def = Def {
            param_spans,
            docs: docs.map(Into::into),
            kind: Some(kind),
            ..Def::new(namespace, &name, span, form, class)
        };
        self.state.defs.push(def.into());
        id
    }

    /// Makes the value that holds what `with-redefs` replaces an import with.
    fn add_replacement(&mut self, import: DefId) {
        let def = self.state.def(import);
        let Some(DefKind::Function { signature, .. }) = &def.kind else { unreachable!() };
        let ty = Type::new(Con::Option, [signature.ty()]);
        let (namespace, name, span) = (def.namespace.clone(), def.name.clone(), def.span);
        let none = Function {
            name: name.clone(),
            captures: 0,
            params: Vec::new(),
            ret: ty.clone(),
            ret_modes: None,
            suspends: false,
            is_library: false,
            body: Expr::new(ty.clone(), span, ExprKind::Make(0, Vec::new())),
        };
        let code = Arc::new(Code::of(none, Vec::new()));
        let kind =
            DefKind::Value { ty, global: self.new_global(), code, order: 0, is_dynamic: false };
        let form = Form::new(Kind::Vector(Vec::new()), span);
        let def = Def { kind: Some(kind), ..Def::new(&namespace, &name, span, form, Class::Value) };
        let id = DefId(self.state.defs.len() as u32);
        self.state.defs.push(def.into());
        self.state.replacements.insert(import, id);
    }

    /// Makes the cases of a type available in a namespace, except for taken names.
    fn add_cases(&mut self, namespace: &str, def: DefId) {
        let Some(DefKind::Type(id)) = self.state.def(def).kind else { unreachable!() };
        let TypeKind::Variant(cases) = &self.state.type_def(id).kind else { return };
        let names: Vec<_> = cases.iter().map(|case| case.name.clone()).collect();
        let namespace = self.state.namespaces.get_mut(namespace).unwrap();
        for (index, name) in names.into_iter().enumerate() {
            namespace.cases.entry(name).or_insert((def, index));
        }
    }

    pub(crate) fn wit_signature(
        &mut self,
        signature: &WitSignature,
        span: Span,
    ) -> Result<Signature, Vec<Diagnostic>> {
        let params = signature.params.iter().map(|ty| self.wit_type(ty, span));
        let params = params.collect::<Result<_, _>>()?;
        let ret = self.wit_type(&signature.ret, span)?;
        Ok(Signature::new(params, ret, signature.suspends))
    }

    /// Makes what a program needs to pass the streams and futures of a function between
    /// components.
    pub(crate) fn add_channels(&mut self, signature: &Signature) -> Result<(), Vec<Diagnostic>> {
        let mut requests: Vec<Request> = Vec::new();
        for (is_future, item) in self.state.channels_of(signature) {
            let args: Arc<[Type]> = [item].into();
            for function in crate::library::converters(is_future) {
                let generic = self.state.core_def(function).expect("the library has it");
                let is_known = self.state.instances.contains_key(&(generic, args.clone()))
                    || requests.iter().any(|r| r.generic == generic && r.args == args);
                if !is_known {
                    requests.push(Request { generic, args: args.clone() });
                }
            }
        }
        self.add_instances(requests, None)?;
        self.finish_instances(false)
    }

    /// The Abel type for a WIT type, whose interface becomes a namespace if needed.
    fn wit_type(&mut self, ty: &WitType, span: Span) -> Result<Type, Vec<Diagnostic>> {
        Ok(match ty {
            WitType::Prim(prim) => (*prim).into(),
            WitType::String => Type::string(),
            WitType::List(item) => Type::new(Con::Array, [self.wit_type(item, span)?]),
            WitType::Option(some) => Type::new(Con::Option, [self.wit_type(some, span)?]),
            WitType::Result(ok, err) => {
                Type::new(Con::Result, [self.wit_type(ok, span)?, self.wit_type(err, span)?])
            }
            WitType::Tuple(parts) => {
                let parts = parts.iter().map(|part| self.wit_type(part, span));
                Type::new(Con::Tuple, parts.collect::<Result<Vec<_>, _>>()?)
            }
            WitType::Stream(item) | WitType::Future(item) => {
                let is_future = matches!(ty, WitType::Future(_));
                let con = self.state.core_con(if is_future { "Future" } else { "Reader" });
                Type::new(con, [self.wit_type(item, span)?])
            }
            WitType::Shared(owned) => {
                Type::new(self.state.core_con("Shared"), [self.wit_type(owned, span)?])
            }
            WitType::Exported(interface, name) => {
                let found = self
                    .state
                    .exported_types()
                    .find(|(_, exported)| exported.0 == *interface && exported.1 == *name);
                match found {
                    Some((id, _)) => self.state.type_of_def(self.state.type_def(id).def),
                    None => {
                        let message = format!("{UNIMPLEMENTED} `{name}`");
                        return Err(one(Diagnostic::at(span, message, "this function needs it")
                            .note("mark a record or variant with `^:export`")));
                    }
                }
            }
            WitType::Named(interface, name) => {
                let interface = self.require_interface(interface, span)?;
                self.state.type_of_def(self.state.namespaces[&interface].defs[name])
            }
        })
    }

    /// Adds what a change uses for the first time to what must take effect: imports, and
    /// functions that were compiled with the library.
    pub(crate) fn install_used(&mut self) {
        // One that is compiled again must replace the one in its module, not the reverse.
        let homes = self.unit.functions.iter().filter_map(|id| self.homes.get(id));
        self.unit.modules.extend(homes);
        let mut open: Vec<_> =
            self.unit.functions.iter().chain(&self.unit.values).copied().collect();
        let mut used = Vec::new();
        if let Some((_, code)) = &self.unit.entry {
            code.uses(&mut used);
        }
        loop {
            for id in std::mem::take(&mut used) {
                let is_ready = |id: DefId| {
                    id.0 < self.state.compiled
                        || self.state.import(id).is_some()
                        || self.state.is_library(id)
                };
                if let Some(import) = self.state.replaced_import(id) {
                    if self.state.installed.insert(id) {
                        self.unit.values.push(id);
                        // From now on, it must check for a replacement.
                        self.state.installed.insert(import);
                        self.unit.functions.push(import);
                    }
                } else if is_ready(id) && self.state.installed.insert(id) {
                    match self.state.def(id).class {
                        // A value that a namespace of Abel has just defined is there already.
                        Class::Value if self.unit.values.contains(&id) => {}
                        // Others may need it.
                        Class::Value => self.unit.values.insert(0, id),
                        _ => match self.homes.get(&id) {
                            Some(module) => {
                                self.unit.modules.insert(*module);
                            }
                            None => self.unit.functions.push(id),
                        },
                    }
                    open.push(id);
                }
            }
            let Some(id) = open.pop() else { return };
            used = self.state.uses(id);
            if self.state.import(id).is_some() {
                used.extend(self.state.converters_of(self.state.signature(id)));
            }
        }
    }

    /// A value in a file is computed before the program can call other components. It can hold
    /// functions that do.
    pub(crate) fn check_initializer(&self, value: DefId) -> Option<Diagnostic> {
        let calls = Calls::of(&self.state, value);
        let found = calls.definitions().find(|(id, _)| self.is_outside(*id));
        let Some((id, through)) = found else { return self.waits_too_early(value) };
        Some(
            self.cant_use(value, "the value of", id, &through)
                .note("values in files are computed before imports can be called")
                .note("call it in a function, or define this at the REPL prompt"),
        )
    }

    /// Reports a value in a file that may have to wait, even if not for an import.
    fn waits_too_early(&self, value: DefId) -> Option<Diagnostic> {
        let def = self.state.def(value);
        let Some(DefKind::Value { code, .. }) = &def.kind else { return None };
        if !code.functions[0].suspends {
            return None;
        }
        let message = format!("computing the value of `{}` may suspend", def.name);
        let diagnostic = Diagnostic::at(def.span, message, "");
        let chain = def.suspension.iter();
        let diagnostic = chain.fold(diagnostic, |d, (span, text)| d.label(*span, text));
        Some(
            diagnostic
                .note("values in files are computed before a program can wait")
                .note("call it in a function, or define this at the REPL prompt"),
        )
    }

    /// Reports that a definition uses imports, even if it may not call them. `what` comes before its
    /// name.
    pub(crate) fn uses_import(&self, value: DefId, what: &str) -> Option<Diagnostic> {
        // Each definition that was reached, with the position of the one that uses it.
        let mut reached = vec![(value, 0)];
        let mut next = 0;
        while next < reached.len() {
            let id = reached[next].0;
            if self.is_outside(id) {
                let mut through = Vec::new();
                let mut at = reached[next].1;
                while at != 0 {
                    through.push(reached[at].0);
                    at = reached[at].1;
                }
                return Some(self.cant_use(value, what, id, &through));
            }
            for dep in self.state.uses(id) {
                if !reached.iter().any(|(known, _)| *known == dep) {
                    reached.push((dep, next));
                }
            }
            next += 1;
        }
        None
    }

    /// Whether calling a definition itself reaches what is outside of the component.
    fn is_outside(&self, id: DefId) -> bool {
        self.state.import(id).is_some() || !self.state.standard_streams(id).is_empty()
    }

    /// Says that a definition can't use what is outside, which it does through others.
    fn cant_use(&self, value: DefId, what: &str, id: DefId, through: &[DefId]) -> Diagnostic {
        let import = self.state.import(id);
        let (def, name) = (self.state.def(value), &self.state.def(id).name);
        let use_what = match self.state.standard_streams(id) {
            [] => "use an import",
            streams if streams == INPUT => "read standard input",
            _ => "print",
        };
        let message = format!("{what} `{}` can't {use_what}", def.name);
        let users = through.iter().map(|id| self.state.def(*id));
        let users = users.filter(|user| !self.state.is_library_file(user.span));
        let diagnostic = users.fold(Diagnostic::at(def.span, message, ""), |diagnostic, user| {
            diagnostic.label(user.span, format!("through `{}`", user.name))
        });
        match import {
            Some(import) => {
                diagnostic.note(format!("`{name}` is imported from `{}`", import.module))
            }
            None => diagnostic,
        }
    }
}

fn import_code(import: Import, borrows: Vec<bool>, signature: &Signature, span: Span) -> Code {
    let name = import.name.clone();
    let ret = signature.ret.clone();
    let function = Function {
        name,
        captures: 0,
        params: (0..signature.params.len() as u32).map(LocalId).collect(),
        ret: ret.clone(),
        ret_modes: None,
        suspends: import.suspends,
        is_library: false,
        body: Expr::new(ret, span, ExprKind::Import(Arc::new(import), borrows.into())),
    };
    Code::of(function, signature.params.clone())
}
