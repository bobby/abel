//! Runs the components that a session or a program imports.

use crate::bridge::{Signature, structure};
use crate::caller::{self, Caller};
use crate::calls::{self, Call, Stops};
use crate::flow::{self, End, Flow, Lost, Source};
use crate::join::join;
use crate::prelude;
use crate::serve::{self, Exchanges};
use crate::wasi::{self, Grants, Wasi};
use abel_compiler::wit::Import;
use abel_wit::Packages;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::Arc;
use tokio::runtime::{Builder, Runtime};
use wasmtime::component::{Component, Func, Instance, InstancePre, Linker, ResourceAny, Val};
use wasmtime::{Engine, Result, Store, format_err};
use wit_component::DecodedWasm;
use wit_parser::Resolve;

/// Components, and functions of the host, that others can import.
pub struct Host {
    pub(crate) engine: Engine,
    /// Functions that the host provides itself.
    pub linker: Linker<Wasi>,
    /// What components get when they are started.
    pub grants: Grants,
    /// The HTTP requests for a session.
    pub(crate) exchanges: Arc<Exchanges>,
    /// Runs what the host provides while components wait for it.
    pub runtime: Runtime,
    components: Vec<(String, Vec<u8>)>,
    /// What each of them has.
    contents: Vec<Contents>,
    /// All of them as one.
    pub(crate) joined: Option<Joined>,
    /// Callers of the host's other functions, by interface.
    forwarders: HashMap<String, (Component, Caller)>,
    /// Callers of the host's async functions.
    callers: HashMap<Import, (Component, Caller)>,
    pub(crate) stops: Stops,
    /// Components for streams and futures, with what they were made from.
    pub(crate) flows: HashMap<Source, (Component, Vec<u8>)>,
    /// The highest number that anything of an earlier instance had.
    last_id: u32,
}

/// The components with what the session needs to use them.
pub(crate) struct Joined {
    component: Component,
    /// The callers of their async functions.
    callers: Vec<(String, Caller)>,
    /// The interfaces for the streams and futures whose items have their resources.
    pub flows: Vec<(Source, String)>,
}

/// The WIT of a component, with the names of what it exports.
struct Contents {
    resolve: Resolve,
    exports: Vec<String>,
}

/// An instance of all components. A trap in one makes Wasmtime disable them all, and then
/// they must be started again.
pub struct Running {
    pub store: Store<Wasi>,
    pub(crate) instance: Option<Instance>,
    found: HashMap<Import, (Func, Arc<Signature>)>,
    /// Async calls that haven't ended, by number.
    pub calls: BTreeMap<u32, Call>,
    last_call: u32,
    /// The call that had its turn last.
    pub(crate) last_ended: u32,
    pub(crate) flows: HashMap<Source, Arc<Flow>>,
    /// The ends of streams and futures that the session has, by numbers that no call has.
    pub ends: BTreeMap<u32, End>,
    /// The same for resources. One that is being written to a future isn't there.
    pub(crate) resources: BTreeMap<u32, Option<ResourceAny>>,
    /// The session can still have ends of an earlier instance. Those have lower numbers.
    first_id: u32,
    last_id: u32,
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

fn missing(import: &Import) -> wasmtime::Error {
    let Import { module, name, .. } = import;
    let what = if module == ROOT { name } else { &format!("{module}#{name}") };
    let notes = vec!["list a component that exports it in `:components` in `abel.edn`".into()];
    ImportFailed { message: format!("nothing implements `{what}`"), notes }.into()
}

fn mismatch(import: &Import, expected: &str, actual: &str) -> wasmtime::Error {
    let Import { module, name, .. } = import;
    let message = format!("`{module}#{name}` has another type than the project's WIT says");
    let notes = vec![format!("the WIT says {expected}"), format!("the component has {actual}")];
    ImportFailed { message, notes }.into()
}

/// The module name of what a world imports outside of interfaces.
const ROOT: &str = "$root";

impl Host {
    pub fn new(engine: &Engine) -> Self {
        let mut linker = wasi::linker(engine).expect("the names of its functions differ");
        let exchanges = Arc::<Exchanges>::default();
        serve::add_exchanges(&mut linker, &exchanges).expect("nothing else has this name");
        let stops = Stops::default();
        let known = stops.clone();
        linker
            .instance(caller::SIGNAL)
            .and_then(|mut signal| {
                signal.func_wrap_concurrent("stop", move |_, (ticket,): (u32,)| {
                    Box::pin(calls::stop(&known, ticket))
                })
            })
            .expect("nothing else has this name");
        Self {
            engine: engine.clone(),
            linker,
            grants: Grants::default(),
            exchanges,
            runtime: Builder::new_current_thread().enable_all().build().expect("time is available"),
            components: Vec::new(),
            contents: Vec::new(),
            joined: None,
            forwarders: HashMap::new(),
            callers: HashMap::new(),
            stops,
            flows: HashMap::new(),
            last_id: crate::standard::INPUT,
        }
    }

    /// Adds a component whose exports can be imported. The name is for messages.
    pub fn add(&mut self, name: &str, bytes: &[u8]) -> Result<()> {
        let failed = |e| format_err!("reading {name}: {e:#}");
        let DecodedWasm::Component(resolve, world) =
            wit_component::decode(bytes).map_err(failed)?
        else {
            return Err(format_err!("{name} isn't a component"));
        };
        let exports = resolve.worlds[world].exports.keys();
        let exports = exports.map(|key| resolve.name_world_key(key)).collect();
        self.contents.push(Contents { resolve, exports });
        self.components.push((name.to_owned(), bytes.to_owned()));
        self.joined = None;
        Ok(())
    }

    /// The components that were made for functions and streams of the host.
    pub(crate) fn helpers(&self) -> impl Iterator<Item = &[u8]> {
        let callers = self.forwarders.values().chain(self.callers.values());
        let callers = callers.map(|(_, caller)| &caller.bytes[..]);
        callers.chain(self.flows.values().map(|(_, bytes)| &bytes[..]))
    }

    /// A component that is ready to be started many times.
    pub(crate) fn prepare(&self, component: &Component) -> Result<InstancePre<Wasi>> {
        self.linker.instantiate_pre(component)
    }

    /// Runs something that waits.
    pub(crate) fn block_on<T>(&self, future: impl Future<Output = T>) -> T {
        self.runtime.block_on(future)
    }

    /// How many components were added. None is ever removed.
    pub fn count(&self) -> usize {
        self.components.len()
    }

    /// A component and all those that can implement its imports, as one.
    pub fn join(&self, main: &[u8]) -> Result<Component> {
        Component::new(&self.engine, join(&self.components, Some(main))?)
    }

    pub fn store(&self) -> Store<Wasi> {
        let mut store = Store::new(&self.engine, self.grants.wasi());
        store.set_epoch_deadline(1);
        // This limits how much data one call can copy, to protect hosts of many programs.
        store.set_hostcall_fuel(usize::MAX);
        store
    }

    /// The component that has an export.
    fn provider(&self, export: &str) -> Option<&Contents> {
        self.contents.iter().find(|contents| contents.exports.iter().any(|e| e == export))
    }

    /// The type of an import in the component that has it.
    fn actual(&self, import: &Import) -> Option<String> {
        let export = if import.module == ROOT { &import.name } else { &import.module };
        abel_wit::structure(&self.provider(export)?.resolve, import)
    }

    /// Joins all components with callers for their async functions. Those of the wrong type
    /// are left out, which matters only once they are called.
    fn join_all(&self, packages: &Packages) -> Result<Joined> {
        let exports = self.contents.iter().flat_map(|contents| &contents.exports);
        let modules: BTreeSet<_> =
            exports.map(|e| if e.contains('/') { &e[..] } else { ROOT }).collect();
        let (mut all, mut callers) = (self.components.clone(), Vec::new());
        let mut flows: Vec<(Source, String)> = Vec::new();
        for (number, module) in modules.into_iter().enumerate() {
            let is_right = |name: &str| {
                let import = Import { module: module.into(), name: name.into(), suspends: true };
                let actual = self.actual(&import);
                actual.is_some() && actual == abel_wit::structure(packages.resolve(), &import)
            };
            for function in caller::functions_of(packages.resolve(), module) {
                let import = Import {
                    module: module.into(),
                    name: function.name.clone(),
                    suspends: function.kind.is_async(),
                };
                let sources = flow::sources(packages, &import);
                for source in sources.into_iter().filter(|source| source.has_resources) {
                    if flows.iter().any(|(known, _)| *known == source) || !is_right(&import.name) {
                        continue;
                    }
                    let interface = format!("abel:caller/joined{}", flows.len());
                    let bytes = flow::component(packages, &source, &interface)?;
                    all.push((format!("the streams of {module}"), bytes));
                    flows.push((source, interface));
                }
            }
            if let Some(caller) = caller::caller(packages, module, number, true, is_right)? {
                all.push((format!("the caller of {module}"), caller.bytes.clone()));
                callers.push((module.to_owned(), caller));
            }
        }
        let component = Component::new(&self.engine, join(&all, None)?)?;
        Ok(Joined { component, callers, flows })
    }

    /// Starts all components.
    pub fn start(&mut self, packages: &Packages) -> Result<Running> {
        // Calls of an earlier instance are gone.
        self.stops.lock().unwrap().clear();
        let mut store = self.store();
        if self.joined.is_none() && !self.components.is_empty() {
            self.joined = Some(self.join_all(packages)?);
        }
        let instance = match &self.joined {
            Some(joined) => Some(self.instantiate(&mut store, &joined.component)?),
            None => None,
        };
        Ok(Running {
            store,
            instance,
            found: HashMap::new(),
            calls: BTreeMap::new(),
            last_call: 0,
            last_ended: 0,
            flows: HashMap::new(),
            ends: BTreeMap::new(),
            resources: BTreeMap::new(),
            first_id: self.last_id + 1,
            last_id: self.last_id,
        })
    }

    /// Forgets an instance, but not which numbers the session can still have.
    pub fn retire(&mut self, running: &Running) {
        self.last_id = self.last_id.max(running.last_id);
    }

    pub fn instantiate(&self, store: &mut Store<Wasi>, component: &Component) -> Result<Instance> {
        self.runtime.block_on(self.linker.instantiate_async(store, component))
    }

    /// Calls a function and waits until it is done.
    pub fn call(
        &self,
        store: &mut Store<Wasi>,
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
        if import.suspends {
            let (func, mut signature) = self.find_async(running, import, packages)?;
            signature.flows = self.flows(running, import, packages)?;
            let found = (func, Arc::new(signature));
            running.found.insert(import.clone(), found.clone());
            return Ok(found);
        }
        let instance = running.instance;
        let func = instance.and_then(|instance| running.function(&instance, import));
        let ty = func.map(|func| func.ty(&running.store));
        if let Some(ty) = &ty
            && let Some(expected) = abel_wit::structure(packages.resolve(), import)
        {
            let actual = structure(ty);
            if expected != actual {
                return Err(mismatch(import, &expected, &actual));
            }
        }
        let func = match func {
            Some(func) => func,
            // The host may have it.
            None => self.forwarded(running, import, packages)?.ok_or_else(|| missing(import))?,
        };
        let ty = func.ty(&running.store);
        let mut signature = Signature::new(&ty)?;
        signature.flows = self.flows(running, import, packages)?;
        let found = (func, Arc::new(signature));
        running.found.insert(import.clone(), found.clone());
        Ok(found)
    }

    /// Starts a component that uses functions of the host, or returns `None` if there are none.
    fn of_host(&self, store: &mut Store<Wasi>, component: &Component) -> Result<Option<Instance>> {
        match self.instantiate(store, component) {
            Ok(instance) => Ok(Some(instance)),
            Err(error) if error.downcast_ref() == Some(&wasmtime::Trap::Interrupt) => Err(error),
            Err(_) => Ok(None),
        }
    }

    /// Finds the function that calls an async import.
    fn find_async(
        &mut self,
        running: &mut Running,
        import: &Import,
        packages: &Packages,
    ) -> Result<(Func, Signature)> {
        let mut of_components = self.joined.iter().flat_map(|joined| &joined.callers);
        let found = of_components.find_map(|(module, caller)| {
            let shape = *caller.functions.get(&import.name).filter(|_| *module == import.module)?;
            Some((running.instance?, caller.interface.clone(), shape))
        });
        let (instance, interface, shape) = if let Some(found) = found {
            found
        } else if let Some(actual) = self.actual(import) {
            let expected = abel_wit::structure(packages.resolve(), import);
            return Err(mismatch(import, &expected.unwrap_or_default(), &actual));
        } else {
            // The host may have it.
            if !self.callers.contains_key(import) {
                let is_same = |name: &str| name == import.name;
                let caller = caller::caller(packages, &import.module, 0, true, is_same)?;
                let caller = caller.ok_or_else(|| missing(import))?;
                let component = prelude::component(&self.engine, &caller.bytes)?;
                self.callers.insert(import.clone(), (component, caller));
            }
            let (component, caller) = &self.callers[import];
            let instance = self.of_host(&mut running.store, component)?;
            let instance = instance.ok_or_else(|| missing(import))?;
            (instance, caller.interface.clone(), caller.functions[&import.name])
        };
        let own = Import { module: interface, name: shape.name(), suspends: false };
        let func = running.function(&instance, &own).expect("callers export it");
        let signature = Signature::of_caller(&func.ty(&running.store), shape)?;
        Ok((func, signature))
    }

    /// Finds the function that calls one of the host that isn't async.
    fn forwarded(
        &mut self,
        running: &mut Running,
        import: &Import,
        packages: &Packages,
    ) -> Result<Option<Func>> {
        let Import { module, name, .. } = import;
        if !self.forwarders.contains_key(module) {
            let Some(caller) = caller::caller(packages, module, 0, false, |_| true)? else {
                return Ok(None);
            };
            let component = prelude::component(&self.engine, &caller.bytes)?;
            self.forwarders.insert(module.clone(), (component, caller));
        }
        let (component, caller) = &self.forwarders[module];
        let Some(shape) = caller.functions.get(name) else { return Ok(None) };
        let own = Import { module: caller.interface.clone(), name: shape.name(), suspends: false };
        let instance = self.of_host(&mut running.store, component)?;
        Ok(instance.and_then(|instance| running.function(&instance, &own)))
    }
}

impl Running {
    /// Finds a function in the interfaces that the components export.
    pub fn export(&mut self, interface: &str, name: &str) -> Option<Func> {
        let import =
            Import { module: interface.to_owned(), name: name.to_owned(), suspends: false };
        self.function(&self.instance?, &import)
    }

    pub fn flow_of(&self, id: u32) -> Option<Arc<Flow>> {
        self.ends.get(&id).map(|end| end.flow.clone())
    }

    /// The ends that aren't among the given ones. The writer of a future isn't mentioned: it
    /// can't be dropped without a value, so one that a cancelled task had stays open.
    pub fn unused_ends(&self, links: &HashSet<u32>) -> impl Iterator<Item = u32> {
        let ends = self.ends.iter().filter(|(id, _)| !links.contains(id));
        ends.filter(|(_, end)| !(end.is_writer && end.flow.is_future)).map(|(id, _)| *id)
    }

    /// The resources that aren't among the given numbers.
    pub fn unused_resources(&self, links: &HashSet<u32>) -> impl Iterator<Item = u32> {
        self.resources.keys().filter(|id| !links.contains(id)).copied()
    }

    /// The resource with the number in a value.
    pub(crate) fn resource(&self, value: &Val) -> Result<ResourceAny> {
        let Val::U32(id) = value else { unreachable!("numbers were read") };
        Ok(self.resources.get(id).copied().flatten().ok_or(Lost::Resource)?)
    }

    /// Replaces a resource by a number.
    pub(crate) fn add_resource(&mut self, value: &mut Val) {
        let Val::Resource(resource) = *value else { unreachable!("its type says so") };
        let id = self.new_id();
        self.last_id = self.last_id.max(id);
        self.resources.insert(id, Some(resource));
        *value = Val::U32(id);
    }

    /// A number that nothing has.
    pub(crate) fn new_id(&self) -> u32 {
        let is_free = |id: &u32| {
            !(self.calls.contains_key(id)
                || self.ends.contains_key(id)
                || self.resources.contains_key(id))
        };
        (self.first_id..).find(is_free).unwrap()
    }

    /// A number that no other call has.
    pub(crate) fn next_ticket(&mut self) -> u32 {
        self.last_call += 1;
        self.last_call
    }

    pub(crate) fn add_end(&mut self, flow: &Arc<Flow>, handle: u32, is_writer: bool) -> u32 {
        let id = self.new_id();
        self.last_id = self.last_id.max(id);
        self.ends.insert(id, End { flow: flow.clone(), handle, is_writer });
        id
    }

    pub(crate) fn function(&mut self, instance: &Instance, import: &Import) -> Option<Func> {
        if import.module == ROOT {
            return instance.get_func(&mut self.store, &import.name);
        }
        let interface = instance.get_export_index(&mut self.store, None, &import.module)?;
        let index = instance.get_export_index(&mut self.store, Some(&interface), &import.name)?;
        instance.get_func(&mut self.store, index)
    }
}
