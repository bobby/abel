//! WIT resolution, type mapping and component output.

mod describe;
mod program;

use abel_compiler::emit::{self, Site};
use abel_compiler::suspend::LIFT;
use abel_compiler::wit::{ExportType, Import, Interface, Wit, WitSignature};
use abel_compiler::{Compiler, DefId, Export, NoLoader, State};
use abel_syntax::{Diagnostic, read_one};
use std::path::Path;
use std::sync::Arc;
use wit_component::{ComponentEncoder, DecodedWasm, StringEncoding, embed_component_metadata};
use wit_parser::{Function, Mangling, Resolve, WorldId, WorldItem};

pub use describe::structure;

/// The WIT packages that a program uses, and the world that it targets if it names one.
#[derive(Clone, Default)]
pub struct Packages {
    inner: Arc<Inner>,
}

#[derive(Default)]
struct Inner {
    resolve: Resolve,
    world: Option<WorldId>,
    exports: Vec<WitFunction>,
}

struct WitFunction {
    /// The interface with its version, or `None` for a function of the world itself.
    interface: Option<String>,
    name: String,
    core_name: String,
    /// The mapped type, or what isn't supported about it.
    signature: Result<WitSignature, String>,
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

impl Packages {
    /// Reads WIT packages, and the WIT of components, which are given with their names.
    /// The world can be left out if there is only one, or none at all.
    pub fn load(
        packages: &[impl AsRef<Path>],
        components: &[(String, Vec<u8>)],
        world: Option<&str>,
    ) -> Result<Self, String> {
        let mut resolve = Resolve::default();
        let mut ids = Vec::new();
        for path in packages {
            let path = path.as_ref();
            let (id, _) = resolve
                .push_path(path)
                .map_err(|e| format!("reading {}: {e:?}", path.display()))?;
            ids.push(id);
        }
        let has_world = ids.iter().any(|id| !resolve.packages[*id].worlds.is_empty());
        let id = match world.is_some() || has_world {
            true => Some(resolve.select_world(&ids, world).map_err(|e| format!("{e:#}"))?),
            false => None,
        };
        for (i, (name, bytes)) in components.iter().enumerate() {
            let error = |e| format!("reading the WIT of {name}: {e:?}");
            match wit_component::decode(bytes).map_err(error)? {
                DecodedWasm::Component(mut other, world) => {
                    // The packages for the components' own worlds all have the same name.
                    let package = other.worlds[world].package.expect("a world has a package");
                    let own = &mut other.packages[package].name;
                    other.package_names.shift_remove(own);
                    own.name = format!("component{i}");
                    other.package_names.insert(own.clone(), package);
                    resolve.merge(other).map_err(error)?
                }
                DecodedWasm::WitPackage(..) => return Err(format!("{name} isn't a component")),
            };
        }
        Ok(Self::new(resolve, id))
    }

    /// Reads a package from WIT text.
    pub fn parse(text: &str, world: Option<&str>) -> Result<Self, String> {
        Self::add(Resolve::default(), text, world)
    }

    fn add(mut resolve: Resolve, text: &str, world: Option<&str>) -> Result<Self, String> {
        let package = resolve.push_source("world.wit", text).map_err(|e| format!("{e:?}"))?;
        let select = |world| resolve.select_world(&[package], Some(world));
        let id = world.map(select).transpose().map_err(|e| format!("{e:#}"))?;
        Ok(Self::new(resolve, id))
    }

    pub fn resolve(&self) -> &Resolve {
        &self.inner.resolve
    }

    fn new(resolve: Resolve, world: Option<WorldId>) -> Self {
        let mut exports = Vec::new();
        let mut add = |interface: Option<String>, function: &Function| {
            let core_name = function.core_export_name(interface.as_deref(), Mangling::Legacy);
            let prefix = if function.kind.is_async() { LIFT } else { "" };
            exports.push(WitFunction {
                name: function.name.clone(),
                core_name: format!("{prefix}{core_name}"),
                signature: describe::map_function(&resolve, function),
                interface,
            });
        };
        for (key, item) in world.iter().flat_map(|id| &resolve.worlds[*id].exports) {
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
        Self { inner: Arc::new(Inner { resolve, world, exports }) }
    }

    /// The world's name.
    fn name(&self) -> &str {
        self.inner.world.map_or("", |id| &self.inner.resolve.worlds[id].name)
    }

    /// Compiles the program's exports and wraps them as a component. A program without
    /// a world gets one with the inferred types of its exports.
    pub fn build(&self, compiler: &Compiler) -> Result<Component, Vec<Diagnostic>> {
        if self.inner.world.is_none() {
            let text = program::describe(self.resolve(), compiler)?;
            let program = Self::add(self.resolve().clone(), &text, Some("program"));
            return program.map_err(|e| vec![Diagnostic::new(e)])?.build(compiler);
        }
        let state = compiler.state();
        let mut exports: Vec<(String, DefId)> = Vec::new();
        let mut diagnostics = Vec::new();
        for (id, def) in state.defs() {
            let Some(export) = &def.export else { continue };
            // An inferred world has the functions' own names.
            let name = def.export_name.clone().unwrap_or_else(|| {
                let prefix = if state.signature(id).suspends() { LIFT } else { "" };
                format!("{prefix}{}", export.path.as_ref().unwrap_or(&def.name))
            });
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
        self.emit(state, &exports)
    }

    fn emit(
        &self,
        state: &State,
        exports: &[(String, DefId)],
    ) -> Result<Component, Vec<Diagnostic>> {
        let output = emit::component(state, exports, emit::Options::default());
        let world = self.inner.world.expect("a component has a world");
        let known = describe::world_imports(self.resolve(), world);
        let missing = output.imports.iter().filter(|import| !known.contains(import));
        let missing: Vec<_> = missing.map(|import| self.missing_import(state, import)).collect();
        if !missing.is_empty() {
            return Err(missing);
        }
        let core_size = output.wasm.len();
        let bytes = self
            .encode(output.wasm, world)
            .map_err(|e| vec![Diagnostic::new(format!("can't encode the component: {e:?}"))])?;
        Ok(Component { bytes, core_size, sites: output.sites })
    }

    fn missing_import(&self, state: &State, import: &Import) -> Diagnostic {
        let Import { module, name, .. } = import;
        let message = format!("the world `{}` doesn't import `{module}#{name}`", self.name());
        let diagnostic = Diagnostic::new(message);
        let is_user = |id: DefId| {
            let mut deps = state.dependencies(id);
            deps.any(|dep| state.import(dep) == Some(import))
        };
        let diagnostic = match state.defs().find(|(id, _)| is_user(*id)) {
            Some((_, def)) => diagnostic.label(def.span, "used here"),
            None => diagnostic,
        };
        diagnostic.note(format!("add `import {module};` to the world"))
    }

    fn encode(
        &self,
        mut module: Vec<u8>,
        world: WorldId,
    ) -> Result<Vec<u8>, impl std::fmt::Debug + use<>> {
        embed_component_metadata(&mut module, self.resolve(), world, StringEncoding::UTF8)?;
        ComponentEncoder::default().validate(true).module(&module)?.encode()
    }

    /// Makes a component that imports an interface and exports it again. Wasmtime can
    /// call the functions of a component, but not those that a host defines for one.
    pub fn forwarder(&self, interface: &str) -> Result<Vec<u8>, Vec<Diagnostic>> {
        let text = format!(
            "package abel:forwarder;\nworld forwarder {{ import {interface}; export {interface}; }}"
        );
        let packages = Self::add(self.resolve().clone(), &text, Some("forwarder"))
            .map_err(|e| vec![Diagnostic::new(e)])?;
        let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(packages.clone()));
        let text = format!("(ns forwarder (:require [\"{interface}\"]))");
        let file = compiler.sources.add("forwarder", &*text);
        let (form, _) = read_one(file, &text, 0).unwrap().unwrap();
        compiler.eval(&form)?;
        let state = compiler.state();
        let mut exports = Vec::new();
        for function in &packages.inner.exports {
            let reason = match &function.signature {
                Err(reason) => Some(&reason[..]),
                Ok(signature) => signature.suspends.then_some("it may suspend"),
            };
            if let Some(reason) = reason {
                let message = format!("can't call `{}`: {reason}", function.path());
                return Err(vec![Diagnostic::new(message)]);
            }
            let is_same = |id| state.import(id).is_some_and(|import| import.name == function.name);
            let (id, _) = state.defs().find(|(id, _)| is_same(*id)).unwrap();
            exports.push((function.core_name.clone(), id));
        }
        packages.emit(state, &exports).map(|component| component.bytes)
    }
}

impl Wit for Packages {
    fn export(
        &self,
        name: &str,
        export: &Export,
        arity: usize,
    ) -> Result<Option<ExportType>, Diagnostic> {
        if self.inner.world.is_none() {
            return Ok(None);
        }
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
    fn interface(&self, name: &str) -> Result<Interface, Diagnostic> {
        describe::interface(self.resolve(), name)
    }
}
