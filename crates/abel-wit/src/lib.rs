//! WIT resolution, type mapping and component output.

use abel_compiler::emit::{self, Site};
use abel_compiler::{
    Compiler, DefId, Export, ExportType, Exports, Prim, Signature, State, Type as AbelType,
};
use abel_syntax::Diagnostic;
use std::fmt::Write;
use std::path::Path;
use std::sync::Arc;
use wit_component::{ComponentEncoder, StringEncoding, embed_component_metadata};
use wit_parser::{
    Function, FunctionKind, Mangling, Resolve, Type, TypeDefKind, WorldId, WorldItem,
};

/// The WIT world that a project targets.
#[derive(Clone)]
pub struct World {
    inner: Arc<Inner>,
}

struct Inner {
    resolve: Resolve,
    id: WorldId,
    exports: Vec<WitFunction>,
}

struct WitFunction {
    /// The interface with its version, or `None` for a function of the world itself.
    interface: Option<String>,
    name: String,
    core_name: String,
    /// The mapped type, or what isn't supported about it.
    signature: Result<Signature, String>,
}

impl WitFunction {
    fn path(&self) -> String {
        match &self.interface {
            Some(interface) => format!("{interface}#{}", self.name),
            None => self.name.clone(),
        }
    }

    /// Whether `path` names this function. The version can be left out.
    fn matches(&self, path: &str) -> bool {
        let (interface, name) = match path.split_once('#') {
            Some((interface, name)) => (Some(interface), name),
            None => (None, path),
        };
        let own = self.interface.as_deref();
        let unversioned = own.map(|i| i.split_once('@').map_or(i, |(i, _)| i));
        name == self.name && (interface == own || interface == unversioned)
    }
}

pub struct Component {
    pub bytes: Vec<u8>,
    /// Size of the core module inside.
    pub core_size: usize,
    /// Where the core module's code can trap.
    pub sites: Vec<Site>,
}

fn map_type(resolve: &Resolve, ty: &Type) -> Result<Prim, String> {
    Ok(match ty {
        Type::Bool => Prim::Bool,
        Type::U8 => Prim::U8,
        Type::U16 => Prim::U16,
        Type::U32 => Prim::U32,
        Type::U64 => Prim::U64,
        Type::S8 => Prim::S8,
        Type::S16 => Prim::S16,
        Type::S32 => Prim::S32,
        Type::S64 => Prim::S64,
        Type::F32 => Prim::F32,
        Type::F64 => Prim::F64,
        Type::Char => Prim::Char,
        Type::String => return Err("`string` isn't supported yet".into()),
        Type::ErrorContext => return Err("`error-context` isn't supported yet".into()),
        Type::Id(id) => match &resolve.types[*id].kind {
            TypeDefKind::Type(ty) => return map_type(resolve, ty),
            kind => return Err(format!("{} types aren't supported yet", kind.as_str())),
        },
    })
}

fn map_function(resolve: &Resolve, function: &Function) -> Result<Signature, String> {
    match function.kind {
        FunctionKind::Freestanding => {}
        FunctionKind::AsyncFreestanding => {
            return Err("async functions aren't supported yet".into());
        }
        _ => return Err("resources aren't supported yet".into()),
    }
    Ok(Signature {
        params: (function.params.iter())
            .map(|p| map_type(resolve, &p.ty).map(AbelType::from))
            .collect::<Result<_, _>>()?,
        ret: match &function.result {
            Some(ty) => map_type(resolve, ty)?.into(),
            None => AbelType::UNIT,
        },
    })
}

impl World {
    /// Reads WIT packages and selects a world, which can be left out if there is only
    /// one.
    pub fn load(packages: &[impl AsRef<Path>], world: Option<&str>) -> Result<Self, String> {
        let mut resolve = Resolve::default();
        let mut ids = Vec::new();
        for path in packages {
            let path = path.as_ref();
            let (id, _) = resolve
                .push_path(path)
                .map_err(|e| format!("reading {}: {e:?}", path.display()))?;
            ids.push(id);
        }
        let id = resolve.select_world(&ids, world).map_err(|e| format!("{e:#}"))?;
        Ok(Self::new(resolve, id))
    }

    /// Reads a world from WIT text.
    pub fn parse(text: &str, world: &str) -> Result<Self, String> {
        let mut resolve = Resolve::default();
        let package = resolve.push_source("world.wit", text).map_err(|e| format!("{e:?}"))?;
        let id = resolve.select_world(&[package], Some(world)).map_err(|e| format!("{e:#}"))?;
        Ok(Self::new(resolve, id))
    }

    fn new(resolve: Resolve, id: WorldId) -> Self {
        let mut exports = Vec::new();
        let mut add = |interface: Option<String>, function: &Function| {
            let core_name = function.core_export_name(interface.as_deref(), Mangling::Legacy);
            exports.push(WitFunction {
                name: function.name.clone(),
                core_name: core_name.into_owned(),
                signature: map_function(&resolve, function),
                interface,
            });
        };
        for (key, item) in &resolve.worlds[id].exports {
            match item {
                WorldItem::Function(function) => add(None, function),
                WorldItem::Interface { id, .. } => {
                    for function in resolve.interfaces[*id].functions.values() {
                        add(Some(resolve.name_world_key(key)), function);
                    }
                }
                WorldItem::Type { .. } => {}
            }
        }
        Self { inner: Arc::new(Inner { resolve, id, exports }) }
    }

    /// Describes the exported functions of a program that has no WIT of its own.
    pub fn for_exports(state: &State) -> Result<Self, Vec<Diagnostic>> {
        let mut text = "package abel:program;\nworld program {\n".to_owned();
        let mut diagnostics = Vec::new();
        for (id, def) in state.defs() {
            let Some(export) = &def.export else { continue };
            let name = export.path.as_deref().unwrap_or(&def.name);
            if name.contains('#') {
                diagnostics.push(
                    Diagnostic::at(export.span, "exporting to an interface needs a WIT world", "")
                        .note("name the project's world in `abel.edn`"),
                );
                continue;
            }
            if wit_parser::validate_id(name).is_err() {
                diagnostics.push(
                    Diagnostic::at(export.span, format!("`{name}` isn't a valid WIT name"), "")
                        .note("WIT names are words of letters and digits joined by hyphens")
                        .note("choose another with `^{:export \"name\"}`"),
                );
                continue;
            }
            let signature = state.signature(id);
            let params: Vec<_> = (signature.params.iter().enumerate())
                .map(|(i, ty)| format!("p{i}: {ty}"))
                .collect();
            if signature.params.contains(&AbelType::UNIT) {
                let message = "WIT has no `unit` parameters";
                diagnostics.push(Diagnostic::at(export.span, message, ""));
                continue;
            }
            write!(text, "  export %{name}: func({})", params.join(", ")).unwrap();
            if signature.ret != AbelType::UNIT {
                write!(text, " -> {}", signature.ret).unwrap();
            }
            text.push_str(";\n");
        }
        text.push_str("}\n");
        if !diagnostics.is_empty() {
            return Err(diagnostics);
        }
        Self::parse(&text, "program").map_err(|e| vec![Diagnostic::new(e)])
    }

    fn name(&self) -> &str {
        &self.inner.resolve.worlds[self.inner.id].name
    }

    /// Compiles the program's exports and wraps them as a component.
    pub fn build(&self, compiler: &Compiler) -> Result<Component, Vec<Diagnostic>> {
        let state = compiler.state();
        let mut exports: Vec<(String, DefId)> = Vec::new();
        let mut diagnostics = Vec::new();
        for (id, def) in state.defs() {
            let Some(export) = &def.export else { continue };
            // A world made by `for_exports` has the functions' own names.
            let name = (def.export_name.clone())
                .unwrap_or_else(|| export.path.clone().unwrap_or(def.name.clone()));
            if let Some((_, first)) = exports.iter().find(|(n, _)| *n == name) {
                let first = state.def(*first);
                diagnostics.push(
                    Diagnostic::at(def.span, format!("`{name}` is exported twice"), "")
                        .label(first.span, "first exported here"),
                );
                continue;
            }
            exports.push((name, id));
        }
        for function in &self.inner.exports {
            if exports.iter().any(|(name, _)| *name == function.core_name) {
                continue;
            }
            let path = function.path();
            let mut diagnostic = Diagnostic::new(format!(
                "nothing implements `{path}` of the world `{}`",
                self.name()
            ));
            if let Err(reason) = &function.signature {
                diagnostic = diagnostic.note(reason);
            }
            if let Some((_, def)) =
                state.defs().find(|(_, d)| d.name == function.name && d.export.is_none())
            {
                diagnostic = diagnostic.label(def.span, "add `^:export` to export this");
            }
            diagnostics.push(diagnostic);
        }
        if !diagnostics.is_empty() {
            return Err(diagnostics);
        }
        let output = emit::component(state, &exports, emit::Options::default());
        let core_size = output.wasm.len();
        let bytes = self
            .encode(output.wasm)
            .map_err(|e| vec![Diagnostic::new(format!("can't encode the component: {e:?}"))])?;
        Ok(Component { bytes, core_size, sites: output.sites })
    }

    fn encode(&self, mut module: Vec<u8>) -> Result<Vec<u8>, impl std::fmt::Debug> {
        let Inner { resolve, id, .. } = &*self.inner;
        embed_component_metadata(&mut module, resolve, *id, StringEncoding::UTF8)?;
        ComponentEncoder::default().validate(true).module(&module)?.encode()
    }
}

impl Exports for World {
    fn find(
        &self,
        name: &str,
        export: &Export,
        arity: usize,
    ) -> Result<Option<ExportType>, Diagnostic> {
        let wanted = export.path.as_deref().unwrap_or(name);
        let found: Vec<_> = match &export.path {
            Some(path) => self.inner.exports.iter().filter(|f| f.matches(path)).collect(),
            None => self.inner.exports.iter().filter(|f| f.name == name).collect(),
        };
        let list = |functions: &mut dyn Iterator<Item = &WitFunction>| {
            functions.map(|f| format!("`{}`", f.path())).collect::<Vec<_>>().join(", ")
        };
        match found[..] {
            [function] => {
                let description = format!("the WIT function `{}`", function.path());
                let signature = function.signature.clone().map_err(|e| {
                    Diagnostic::at(export.span, format!("can't export `{wanted}`: {e}"), "")
                })?;
                if signature.params.len() != arity {
                    let message = format!(
                        "{description} has {} parameters, but this function has {arity}",
                        signature.params.len()
                    );
                    return Err(Diagnostic::at(export.span, message, ""));
                }
                Ok(Some(ExportType {
                    core_name: function.core_name.clone(),
                    signature,
                    description,
                }))
            }
            [] => {
                let message = format!("the world `{}` doesn't export `{wanted}`", self.name());
                let all = list(&mut self.inner.exports.iter());
                Err(Diagnostic::at(export.span, message, "").note(match all.is_empty() {
                    true => "it exports no functions".to_owned(),
                    false => format!("it exports {all}"),
                }))
            }
            _ => {
                let message = format!("several exported interfaces have a function `{wanted}`");
                Err(Diagnostic::at(export.span, message, "").note(format!(
                    "choose one with `^{{:export \"...\"}}`: {}",
                    list(&mut found.into_iter())
                )))
            }
        }
    }
}
