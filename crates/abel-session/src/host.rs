//! Runs the components that a session or a program imports.

use crate::bridge::{Signature, structure};
use abel_compiler::wit::Import;
use abel_wit::Packages;
use std::collections::{BTreeSet, HashMap};
use std::sync::Arc;
use wasmtime::component::types::ComponentItem;
use wasmtime::component::{Component, Func, Instance, Linker, Val};
use wasmtime::{Engine, Result, Store, format_err};

/// Components, and functions of the host, that others can import.
pub struct Host {
    engine: Engine,
    /// Functions that the host provides itself.
    pub linker: Linker<()>,
    components: Vec<(String, Component)>,
    /// Components that make the host's functions callable, by interface.
    forwarders: HashMap<String, Component>,
}

/// Instances of all components. A trap in one makes Wasmtime disable them all, and then
/// they must be started again.
pub struct Running {
    pub store: Store<()>,
    /// Has everything that a component can import.
    pub linker: Linker<()>,
    instances: Vec<(Component, Instance)>,
    found: HashMap<Import, (Func, Arc<Signature>)>,
}

/// A failure of an imported function.
#[derive(Debug)]
pub struct ImportFailed {
    pub message: String,
    pub notes: Vec<String>,
}

impl std::fmt::Display for ImportFailed {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for ImportFailed {}

/// The module name of what a world imports outside of interfaces.
const ROOT: &str = "$root";

impl Host {
    pub fn new(engine: &Engine) -> Self {
        Self {
            engine: engine.clone(),
            linker: Linker::new(engine),
            components: Vec::new(),
            forwarders: HashMap::new(),
        }
    }

    /// Adds a component whose exports can be imported. The name is for messages.
    pub fn add(&mut self, name: &str, bytes: &[u8]) -> Result<()> {
        let component = Component::new(&self.engine, bytes)?;
        self.components.push((name.to_owned(), component));
        Ok(())
    }

    /// Starts every component, after those that it imports.
    pub fn start(&self) -> Result<Running> {
        let mut store = Store::new(&self.engine, ());
        store.set_epoch_deadline(1);
        // This limits how much data one call can copy, to protect hosts of many programs.
        store.set_hostcall_fuel(usize::MAX);
        let mut linker = self.linker.clone();
        linker.allow_shadowing(true);
        let mut running = Running { store, linker, instances: Vec::new(), found: HashMap::new() };
        let names = |items: &mut dyn Iterator<Item = (&str, _)>| -> BTreeSet<String> {
            items.map(|(name, _): (&str, ComponentItem)| name.to_owned()).collect()
        };
        let mut waiting: Vec<_> = (self.components.iter())
            .map(|(name, component)| {
                let ty = component.component_type();
                let imports = names(&mut ty.imports(&self.engine).map(|(n, i)| (n, i.ty)));
                let exports = names(&mut ty.exports(&self.engine).map(|(n, i)| (n, i.ty)));
                (name, component, imports, exports)
            })
            .collect();
        while !waiting.is_empty() {
            let is_ready = |imports: &BTreeSet<String>| {
                waiting.iter().all(|(.., exports)| imports.is_disjoint(exports))
            };
            let Some(next) = waiting.iter().position(|(_, _, imports, _)| is_ready(imports)) else {
                let names: Vec<_> = waiting.iter().map(|(name, ..)| format!("`{name}`")).collect();
                return Err(format_err!("components import each other: {}", names.join(", ")));
            };
            let (name, component, ..) = waiting.remove(next);
            running.add(component).map_err(|e| e.context(format!("starting {name}")))?;
        }
        Ok(running)
    }

    /// Finds the function that implements an import.
    pub fn find(
        &mut self,
        running: &mut Running,
        import: &Import,
        packages: &Packages,
    ) -> Result<(Func, Arc<Signature>)> {
        if let Some(found) = running.found.get(import) {
            return Ok(found.clone());
        }
        let Import { module, name, .. } = import;
        let instances = running.instances.clone();
        let mut func =
            (instances.iter()).find_map(|(_, instance)| running.function(instance, import));
        if func.is_none() && module != ROOT {
            // The host may have it.
            if let Some(forwarder) = self.forwarder(module, packages)
                && let Ok(instance) = running.linker.instantiate(&mut running.store, &forwarder)
            {
                func = running.function(&instance, import);
            }
        }
        let Some(func) = func else {
            let what = if module == ROOT { name } else { &format!("{module}#{name}") };
            return Err(ImportFailed {
                message: format!("nothing implements `{what}`"),
                notes: vec![
                    "list a component that exports it in `:components` in `abel.edn`".into(),
                ],
            }
            .into());
        };
        let ty = func.ty(&running.store);
        let actual = structure(&ty);
        let expected = abel_wit::structure(packages.resolve(), import);
        if expected.as_ref().is_some_and(|expected| *expected != actual) {
            return Err(ImportFailed {
                message: format!("`{module}#{name}` has another type than the project's WIT says"),
                notes: vec![
                    format!("the WIT says {}", expected.unwrap()),
                    format!("the component has {actual}"),
                ],
            }
            .into());
        }
        let found = (func, Arc::new(Signature::new(&ty)?));
        running.found.insert(import.clone(), found.clone());
        Ok(found)
    }

    fn forwarder(&mut self, interface: &str, packages: &Packages) -> Option<Component> {
        if let Some(known) = self.forwarders.get(interface) {
            return Some(known.clone());
        }
        let bytes = packages.forwarder(interface).ok()?;
        let component = Component::new(&self.engine, bytes).ok()?;
        self.forwarders.insert(interface.to_owned(), component.clone());
        Some(component)
    }
}

impl Running {
    /// Starts a component and makes its exports available to others.
    fn add(&mut self, component: &Component) -> Result<()> {
        let instance = self.linker.instantiate(&mut self.store, component)?;
        let engine = self.store.engine().clone();
        for (name, item) in component.component_type().exports(&engine) {
            match item.ty {
                ComponentItem::ComponentFunc(_) => {
                    let func = instance.get_func(&mut self.store, name).unwrap();
                    self.linker.root().func_new(name, call(func))?;
                }
                ComponentItem::ComponentInstance(interface) => {
                    let mut linker = self.linker.instance(name)?;
                    let index = instance.get_export_index(&mut self.store, None, name);
                    for (name, item) in interface.exports(&engine) {
                        if let ComponentItem::ComponentFunc(_) = item.ty {
                            let index =
                                instance.get_export_index(&mut self.store, index.as_ref(), name);
                            let func = instance.get_func(&mut self.store, index.unwrap()).unwrap();
                            linker.func_new(name, call(func))?;
                        }
                    }
                }
                _ => {}
            }
        }
        self.instances.push((component.clone(), instance));
        Ok(())
    }

    /// Finds a function in the interfaces that the components export.
    pub fn export(&mut self, interface: &str, name: &str) -> Option<Func> {
        let import =
            Import { module: interface.to_owned(), name: name.to_owned(), suspends: false };
        let instances = self.instances.clone();
        instances.iter().find_map(|(_, instance)| self.function(instance, &import))
    }

    fn function(&mut self, instance: &Instance, import: &Import) -> Option<Func> {
        if import.module == ROOT {
            return instance.get_func(&mut self.store, &import.name);
        }
        let interface = instance.get_export_index(&mut self.store, None, &import.module)?;
        let index = instance.get_export_index(&mut self.store, Some(&interface), &import.name)?;
        instance.get_func(&mut self.store, index)
    }
}

/// A host function that calls a function of another component.
fn call(
    func: Func,
) -> impl Fn(
    wasmtime::StoreContextMut<'_, ()>,
    wasmtime::component::types::ComponentFunc,
    &[Val],
    &mut [Val],
) -> Result<()>
+ Send
+ Sync
+ 'static {
    move |mut store, _, args, results| func.call(&mut store, args, results)
}
