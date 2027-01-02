//! WIT resolution, type mapping and component output.

mod describe;
mod program;
mod wasi;

use abel_compiler::emit::{self, Part, Site};
use abel_compiler::suspend::LIFT;
use abel_compiler::wit::{ExportType, Import, Interface, Wit, WitSignature};
use abel_compiler::{Class, Compiler, DefId, Export, State};
use abel_syntax::Diagnostic;
use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use wit_component::{ComponentEncoder, DecodedWasm, StringEncoding, embed_component_metadata};
use wit_parser::{Function, Mangling, PackageName, Resolve, WorldId, WorldItem};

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
    /// The resources that it exports, with their interfaces.
    resources: Vec<(String, String)>,
    /// Whether none of the packages replaces one of WASI that comes with Abel.
    has_standard_wasi: bool,
}

struct WitFunction {
    /// The interface with its version, or `None` for a function of the world itself.
    interface: Option<String>,
    name: String,
    core_name: String,
    /// The mapped type, or what isn't supported about it.
    signature: Result<WitSignature, String>,
}

/// A core name without what only the canonical ABI needs.
pub(crate) fn plain(core_name: &str) -> &str {
    core_name.strip_prefix(LIFT).unwrap_or(core_name)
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
    /// The core module's functions.
    pub parts: Vec<Part>,
    /// Where the core module's code can trap.
    pub sites: Vec<Site>,
    /// Whether anyone can find keys that make its maps slow, because its world doesn't import
    /// a seed for hashes.
    pub known_hashes: bool,
}

/// A function of the same interface in both that has different types. Merging packages only
/// compares names.
fn difference(ours: &Resolve, others: &Resolve) -> Option<String> {
    let known: HashSet<_> = ours.interfaces.iter().filter_map(|(id, _)| ours.id_of(id)).collect();
    let shared = others.interfaces.iter().filter_map(|(id, interface)| {
        Some((others.id_of(id).filter(|name| known.contains(name))?, interface))
    });
    let mut functions = shared.flat_map(|(module, interface)| {
        interface.functions.values().map(move |function| Import {
            module: module.clone(),
            name: function.name.clone(),
            suspends: function.kind.is_async(),
        })
    });
    let differs = |import: &Import| {
        // Merging reports one that is missing.
        structure(ours, import).is_some_and(|own| Some(own) != structure(others, import))
    };
    functions.find(differs).map(|import| format!("{}#{}", import.module, import.name))
}

/// Checks that projects need the same versions of WIT packages. This one can have several, and
/// then those are the ones that others can need.
fn check_versions(
    own: &[impl AsRef<Path>],
    dependencies: &[(String, Vec<PathBuf>)],
) -> Result<(), String> {
    let names = |paths: &mut dyn Iterator<Item = &Path>| paths.flat_map(wasi::names).collect();
    let own: Vec<PackageName> = names(&mut own.iter().map(AsRef::as_ref));
    let mut known: Vec<_> =
        own.iter().map(|package| ("this project".to_owned(), package.clone())).collect();
    for (name, paths) in dependencies {
        let project = format!("`{name}`");
        let found: Vec<PackageName> = names(&mut paths.iter().map(PathBuf::as_path));
        for package in found.into_iter().filter(|package| !own.contains(package)) {
            let is_other = |(other, first): &&(String, PackageName)| {
                *other != project
                    && (&first.namespace, &first.name) == (&package.namespace, &package.name)
                    && first.version != package.version
            };
            if let Some((other, first)) = known.iter().find(is_other) {
                return Err(format!(
                    "{other} and {project} need different versions of a WIT package: `{first}` \
                     and `{package}`"
                ));
            }
            known.push((project.clone(), package));
        }
    }
    Ok(())
}

impl Packages {
    /// Reads WIT packages, those of other projects, which are given with their names, and in the
    /// same way the WIT of components.
    /// The world can be left out if there is only one, or none at all. The packages of WASI are
    /// always there.
    pub fn load(
        packages: &[impl AsRef<Path>],
        dependencies: &[(String, Vec<PathBuf>)],
        components: &[(String, Vec<u8>)],
        world: Option<&str>,
    ) -> Result<Self, String> {
        let mut resolve = wasi::before(packages);
        let mut ids = Vec::new();
        for path in packages {
            let path = path.as_ref();
            let (id, _) = resolve
                .push_path(path)
                .map_err(|e| format!("reading {}: {e:?}", path.display()))?;
            ids.push(id);
        }
        check_versions(packages, dependencies)?;
        for (name, paths) in dependencies.iter().filter(|(_, paths)| !paths.is_empty()) {
            let mut other = wasi::before(paths);
            for path in paths {
                other.push_path(path).map_err(|e| format!("reading {}: {e:?}", path.display()))?;
            }
            let failed = |reason: String| {
                format!("the WIT packages of `{name}` don't fit those of this project: {reason}")
            };
            if let Some(function) = difference(&resolve, &other) {
                return Err(failed(format!("`{function}` has another type")));
            }
            resolve.merge(other).map_err(|e| failed(format!("{e:#}")))?;
        }
        wasi::after(&mut resolve);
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
        let others = dependencies.iter().flat_map(|(_, paths)| paths).map(PathBuf::as_path);
        let mut own = packages.iter().map(AsRef::as_ref).chain(others).flat_map(wasi::names);
        let has_own = own.any(|package| package.namespace == "wasi");
        let all = Self::new(resolve, id);
        Ok(if has_own { all } else { all.with_standard_wasi() })
    }

    /// Those of WASI, for programs without a project.
    pub fn wasi() -> Self {
        Self::new(wasi::before(&[] as &[&Path]), None).with_standard_wasi()
    }

    fn with_standard_wasi(mut self) -> Self {
        Arc::get_mut(&mut self.inner).expect("nothing else has it yet").has_standard_wasi = true;
        self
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
        let mut add = |world, interface: Option<String>, function: &Function| {
            let core_name = function.core_export_name(interface.as_deref(), Mangling::Legacy);
            let prefix = if function.kind.is_async() { LIFT } else { "" };
            exports.push(WitFunction {
                name: describe::own_name(function),
                core_name: format!("{prefix}{core_name}"),
                signature: describe::map_export(&resolve, world, function),
                interface,
            });
        };
        let all = world.iter().flat_map(|id| {
            let exports = resolve.worlds[*id].exports.iter();
            exports.map(|(key, item)| (*id, key, item))
        });
        for (world, key, item) in all {
            match item {
                WorldItem::Function(function) => add(world, None, function),
                WorldItem::Interface { id, .. } => {
                    for function in resolve.interfaces[*id].functions.values() {
                        add(world, Some(resolve.name_world_key(key)), function);
                    }
                }
                WorldItem::Type { .. } => {}
            }
        }
        let resource = |id| describe::exported_resource(&resolve, world?, id);
        let resources = resolve.types.iter().filter_map(|(id, _)| resource(id)).collect();
        let has_standard_wasi = false;
        Self { inner: Arc::new(Inner { resolve, world, exports, resources, has_standard_wasi }) }
    }

    /// The world's name.
    fn name(&self) -> &str {
        self.inner.world.map_or("", |id| &self.inner.resolve.worlds[id].name)
    }

    /// Whether something says what must be exported, so that it isn't inferred.
    pub fn has_world(&self) -> bool {
        self.inner.world.is_some()
    }

    /// Compiles the program's exports and wraps them as a component. A program without
    /// a world gets one with the inferred types of its exports.
    pub fn build(&self, compiler: &Compiler) -> Result<Component, Vec<Diagnostic>> {
        if self.inner.world.is_none() {
            let text = program::describe(self.resolve(), compiler)?;
            return self.program(&text)?.build_for(compiler, Some((self, &text)));
        }
        self.build_for(compiler, None)
    }

    /// These packages with an inferred world.
    fn program(&self, text: &str) -> Result<Self, Vec<Diagnostic>> {
        let program = Self::add(self.resolve().clone(), text, Some("program"));
        program.map_err(|e| vec![Diagnostic::new(e)])
    }

    /// Builds a component for the world, which can get more imports if it was inferred.
    fn build_for(
        &self,
        compiler: &Compiler,
        inferred: Option<(&Self, &str)>,
    ) -> Result<Component, Vec<Diagnostic>> {
        let state = compiler.state();
        let mut exports: Vec<(String, DefId)> = Vec::new();
        let mut diagnostics = Vec::new();
        for (id, def) in state.defs() {
            let Some(export) = &def.export else { continue };
            if state.is_wrapped(id) || def.class == Class::Type {
                continue;
            }
            // An inferred world has the functions' own names.
            let name = def.export_name.clone().unwrap_or_else(|| {
                let prefix = if state.signature(id).suspends() { LIFT } else { "" };
                format!("{prefix}{}", export.path.as_ref().unwrap_or(&def.name))
            });
            if let Some((_, first)) = exports.iter().find(|(n, _)| *n == name) {
                let first = state.def(*first);
                diagnostics.push(
                    Diagnostic::at(def.span, format!("`{}` is exported twice", plain(&name)), "")
                        .label(first.span, "first exported here"),
                );
                continue;
            }
            exports.push((name, id));
        }
        for (interface, name) in &self.inner.resources {
            let mut all = state.exported_types().map(|(_, names)| names);
            if !all.any(|names| (&names.0, &names.1) == (interface, name)) {
                let world = self.name();
                let message = format!(
                    "nothing implements the resource `{interface}#{name}` of the world `{world}`"
                );
                diagnostics.push(
                    Diagnostic::new(message).note("mark a record or variant with `^:export`"),
                );
            }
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
        self.emit(state, &exports, inferred)
    }

    fn emit(
        &self,
        state: &State,
        exports: &[(String, DefId)],
        inferred: Option<(&Self, &str)>,
    ) -> Result<Component, Vec<Diagnostic>> {
        let world = self.inner.world.expect("a component has a world");
        let mut known = describe::world_imports(self.resolve(), world);
        let seed = emit::hash_seed();
        let mut wider = None;
        if let Some((packages, text)) = inferred
            && !known.contains(&seed)
            && packages.interface(&seed.module).is_ok()
        {
            // Whether it is needed is only known afterwards.
            wider = Some((packages, text));
            known.push(seed.clone());
        }
        let output = emit::component(state, exports, &known, emit::Options::default());
        let missing = output.imports.iter().filter(|import| !known.contains(import));
        let missing: Vec<_> = missing.map(|import| self.missing_import(state, import)).collect();
        if !missing.is_empty() {
            return Err(missing);
        }
        let core_size = output.wasm.len();
        let encoded = match wider.filter(|_| output.imports.contains(&seed)) {
            Some((packages, text)) => {
                let end = text.rfind('}').expect("the world is last");
                let text = format!("{}  import {};\n}}\n", &text[..end], seed.module);
                let program = packages.program(&text)?;
                let world = program.inner.world.expect("it was selected");
                program.encode(output.wasm, world)
            }
            None => self.encode(output.wasm, world),
        };
        let bytes = encoded
            .map_err(|e| vec![Diagnostic::new(format!("can't encode the component: {e:?}"))])?;
        let known_hashes = output.hashes && !output.imports.contains(&seed);
        Ok(Component { bytes, core_size, parts: output.parts, sites: output.sites, known_hashes })
    }

    fn missing_import(&self, state: &State, import: &Import) -> Diagnostic {
        let Import { module, name, .. } = import;
        let message = format!("the world `{}` doesn't import `{module}#{name}`", self.name());
        let diagnostic = Diagnostic::new(message);
        let is_user = |id: DefId| {
            let mut deps = state.dependencies(id);
            deps.any(|dep| state.import(dep) == Some(import))
        };
        let prints = |id: DefId| {
            !state.is_library(id)
                && state.reachable(id).any(|id| state.standard_streams(id).contains(&&**module))
        };
        let user = state.defs().find(|(id, _)| is_user(*id));
        let diagnostic = match user.or_else(|| state.defs().find(|(id, _)| prints(*id))) {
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
}

impl Wit for Packages {
    fn has_standard_wasi(&self) -> bool {
        self.inner.has_standard_wasi
    }

    fn export(
        &self,
        name: &str,
        export: &Export,
        arity: usize,
    ) -> Result<Option<ExportType>, Diagnostic> {
        if self.inner.world.is_none() {
            // Exports to an interface have its types.
            let Some((interface, function)) =
                export.path.as_ref().and_then(|path| path.split_once('#'))
            else {
                return Ok(None);
            };
            let known = describe::interface(self.resolve(), interface);
            let known = known.map_err(|error| {
                error
                    .notes
                    .iter()
                    .fold(Diagnostic::at(export.span, error.message, ""), |d, n| d.note(n))
            })?;
            let interface = &known.name;
            let text = format!("package abel:program;\nworld program {{ export {interface}; }}\n");
            let program = Self::add(self.resolve().clone(), &text, Some("program"))
                .map_err(|e| Diagnostic::at(export.span, e, ""))?;
            if !program.inner.exports.iter().any(|f| f.name == function) {
                let message = format!("the interface `{interface}` has no function `{function}`");
                return Err(Diagnostic::at(export.span, message, ""));
            }
            return program.export(name, export, arity);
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
                    path: function.path(),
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

    fn export_type(&self, name: &str, export: &Export) -> Result<(String, String), Diagnostic> {
        let fail = |message: String| Diagnostic::at(export.span, message, "");
        if self.inner.world.is_none() {
            return Err(fail("exporting a type needs a WIT world".into())
                .note("name the project's world in `abel.edn`"));
        }
        let own = program::wit_name(name).unwrap_or_default();
        let wanted = export.path.as_deref().unwrap_or(&own);
        let is_wanted = |(interface, name): &&(String, String)| match wanted.split_once('#') {
            Some((from, wanted)) => {
                name == wanted && (from == interface || from == describe::unversioned(interface))
            }
            None => name == wanted,
        };
        let list = |all: &mut dyn Iterator<Item = &(String, String)>| {
            all.map(|(interface, name)| format!("`{interface}#{name}`"))
                .collect::<Vec<_>>()
                .join(", ")
        };
        let found: Vec<_> = self.inner.resources.iter().filter(is_wanted).collect();
        match found[..] {
            [found] => Ok(found.clone()),
            [] => {
                let world = self.name();
                let message = format!("the world `{world}` doesn't export a resource `{wanted}`");
                let all = list(&mut self.inner.resources.iter());
                Err(fail(message).note(match all.is_empty() {
                    true => "it exports no resources; other types need no mark".to_owned(),
                    false => format!("it exports {all}"),
                }))
            }
            _ => {
                let message = format!("several exported interfaces have a resource `{wanted}`");
                Err(fail(message).note(format!(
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
