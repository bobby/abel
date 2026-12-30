//! Runs the components that a session or a program imports.

use crate::bridge::{Signature, structure};
use crate::join::{check, join};
use abel_compiler::wit::Import;
use abel_wit::Packages;
use std::collections::HashMap;
use std::sync::Arc;
use tokio::runtime::{Builder, Runtime};
use wasmtime::component::{Component, Func, Instance, Linker, Val};
use wasmtime::{Engine, Result, Store};

/// Components, and functions of the host, that others can import.
pub struct Host {
    engine: Engine,
    /// Functions that the host provides itself.
    pub linker: Linker<()>,
    /// Runs what the host provides while components wait for it.
    pub runtime: Runtime,
    components: Vec<(String, Vec<u8>)>,
    /// All of them as one.
    joined: Option<Component>,
    /// Components that make the host's functions callable, by interface.
    forwarders: HashMap<String, Component>,
}

/// An instance of all components. A trap in one makes Wasmtime disable them all, and then
/// they must be started again.
pub struct Running {
    pub store: Store<()>,
    instance: Option<Instance>,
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
            runtime: Builder::new_current_thread()
                .enable_time()
                .build()
                .expect("time is available"),
            components: Vec::new(),
            joined: None,
            forwarders: HashMap::new(),
        }
    }

    /// Adds a component whose exports can be imported. The name is for messages.
    pub fn add(&mut self, name: &str, bytes: &[u8]) -> Result<()> {
        check(name, bytes)?;
        self.components.push((name.to_owned(), bytes.to_owned()));
        self.joined = None;
        Ok(())
    }

    /// How many components were added. None is ever removed.
    pub fn count(&self) -> usize {
        self.components.len()
    }

    /// A component and all those that can implement its imports, as one.
    pub fn join(&self, main: &[u8]) -> Result<Component> {
        Component::new(&self.engine, join(&self.components, Some(main))?)
    }

    pub fn store(&self) -> Store<()> {
        let mut store = Store::new(&self.engine, ());
        store.set_epoch_deadline(1);
        // This limits how much data one call can copy, to protect hosts of many programs.
        store.set_hostcall_fuel(usize::MAX);
        store
    }

    /// Starts all components.
    pub fn start(&mut self) -> Result<Running> {
        let mut store = self.store();
        if self.joined.is_none() && !self.components.is_empty() {
            self.joined = Some(Component::new(&self.engine, join(&self.components, None)?)?);
        }
        let instance = match &self.joined {
            Some(component) => Some(self.instantiate(&mut store, component)?),
            None => None,
        };
        Ok(Running { store, instance, found: HashMap::new() })
    }

    pub fn instantiate(&self, store: &mut Store<()>, component: &Component) -> Result<Instance> {
        self.runtime.block_on(self.linker.instantiate_async(store, component))
    }

    /// Calls a function and waits until it is done.
    pub fn call(
        &self,
        store: &mut Store<()>,
        func: Func,
        args: &[Val],
        results: &mut [Val],
    ) -> Result<()> {
        self.runtime.block_on(func.call_async(store, args, results))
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
        let instance = running.instance;
        let mut func = instance.and_then(|instance| running.function(&instance, import));
        if func.is_none() && module != ROOT {
            // The host may have it.
            if let Some(forwarder) = self.forwarder(module, packages)
                && let Ok(instance) = self.instantiate(&mut running.store, &forwarder)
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
    /// Finds a function in the interfaces that the components export.
    pub fn export(&mut self, interface: &str, name: &str) -> Option<Func> {
        let import =
            Import { module: interface.to_owned(), name: name.to_owned(), suspends: false };
        self.function(&self.instance?, &import)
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
