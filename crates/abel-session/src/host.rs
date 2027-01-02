//! Runs the components that a session or a program imports.

use crate::adapter::{self, Adapter, Called};
use crate::calls::{self, Call, Stops};
use crate::copy::number;
use crate::flow::{Channel, End, Resource};
use crate::groups::{Contents, Groups, actual};
use crate::join::join;
use crate::prelude;
use crate::serve::{self, Exchanges};
use crate::wasi::{self, Grants, Wasi};
use abel_compiler::wit::Import;
use abel_wit::Packages;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Arc;
use std::time::{Duration, Instant};
use tokio::runtime::{Builder, Runtime};
use wasmtime::component::{
    Component, ComponentNamedList, Func, Instance, InstancePre, Lift, Linker, Lower, TypedFunc,
    WasmList,
};
use wasmtime::{Engine, Result, Store, StoreHookState, UpdateDeadline};
use wasmtime_wasi::I32Exit;
use wit_parser::Function;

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
    /// How a session can use them, once it has called one.
    plan: Option<Plan>,
    pub(crate) stops: Stops,
    /// The highest number that anything of an earlier instance had.
    last_id: u32,
}

/// Which adapters there are, and those that were made.
struct Plan {
    groups: Groups,
    made: HashMap<usize, Arc<Made>>,
    /// What nothing implements.
    missing: HashSet<Import>,
}

/// An adapter with its components as one, ready to be started many times.
pub struct Made {
    pub adapter: Adapter,
    /// Whether it is only for functions of the host.
    is_of_host: bool,
    component: InstancePre<Wasi>,
}

/// The components that run. Each store has some of them, and is there once one of them was needed.
/// A trap makes Wasmtime disable a store, and then what was in it must be started again.
pub struct Running {
    pub stores: BTreeMap<usize, Store<Wasi>>,
    /// The adapters that run, by their groups.
    pub live: HashMap<usize, Live>,
    found: HashMap<Import, Found>,
    /// Async calls that haven't ended, by number.
    pub calls: BTreeMap<u32, Call>,
    /// Calls that nothing waits for any more. What they return must still be dropped.
    pub forgotten: Vec<Call>,
    pub last_call: u32,
    /// The call that had its turn last.
    pub last_ended: u32,
    /// The ends of streams and futures that the session has, by numbers that no call has.
    pub ends: BTreeMap<u32, End>,
    /// The same for resources.
    pub resources: BTreeMap<u32, Resource>,
    /// The session can still have numbers of what was lost. Those are lower.
    first_id: u32,
    pub last_id: u32,
    /// What was lost since somebody asked.
    pub lost: Losses,
}

/// What a session had in stores that were disabled.
#[derive(Default)]
pub struct Losses {
    /// The import that failed.
    pub module: Option<String>,
    pub calls: HashSet<u32>,
    pub handles: BTreeMap<u32, Kind>,
}

/// What a handle was for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Stream,
    Future,
    Resource,
}

/// An adapter that runs.
pub struct Live {
    pub store: usize,
    instance: Instance,
    pub made: Arc<Made>,
    /// Returns it, after giving up some blocks.
    memory: TypedFunc<(u32, u32), (WasmList<u8>,)>,
    /// Its memory when it was asked for last. This stays a view of it, but only of as much as there
    /// was.
    pub view: WasmList<u8>,
    /// What was copied since the last call, as the addresses of arenas and the numbers of blocks.
    pub freed: Vec<(u32, u32)>,
    pub channels: HashMap<usize, Channel>,
    pub drops: HashMap<usize, TypedFunc<(u32,), ()>>,
}

/// A function that a session has called.
#[derive(Clone)]
pub struct Found {
    pub group: usize,
    pub func: Callee,
    made: Arc<Made>,
    import: Import,
}

impl Found {
    pub fn called(&self) -> &Called {
        &self.made.adapter.functions[&self.import]
    }
}

pub type SyncArgs = (Vec<u8>, u32, u32, u32, u32);
pub type AsyncArgs = (u32, Vec<u8>, u32, u32, u32, u32);

#[derive(Clone, Copy)]
pub enum Callee {
    Sync(TypedFunc<SyncArgs, (u64,)>),
    Async(TypedFunc<AsyncArgs, (u64,)>),
}

/// Stands for the module of what the host does that is no import.
pub const OPERATION: &str = "abel";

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
    let what = if module == adapter::ROOT { name } else { &format!("{module}#{name}") };
    let notes = vec!["list a component that exports it in `:components` in `abel.edn`".into()];
    ImportFailed { message: format!("nothing implements `{what}`"), notes }.into()
}

fn mismatch(import: &Import, expected: &str, actual: &str) -> wasmtime::Error {
    let Import { module, name, .. } = import;
    let message = format!("`{module}#{name}` has another type than the project's WIT says");
    let notes = vec![format!("the WIT says {expected}"), format!("the component has {actual}")];
    ImportFailed { message, notes }.into()
}

/// Explains a failure in another component, unless it is an interrupt.
pub(crate) fn failed(import: &Import, error: wasmtime::Error) -> wasmtime::Error {
    if matches!(error.downcast_ref(), Some(wasmtime::Trap::Interrupt)) {
        return wasmtime::Trap::Interrupt.into();
    }
    if let Some(I32Exit(status)) = error.downcast_ref() {
        let message = format!("the program asked to end with status {status}");
        let notes = vec!["a session goes on".to_owned()];
        return ImportFailed { message, notes }.into();
    }
    let message = format!("the import `{}` failed: {}", import.name, error.root_cause());
    let notes = match &import.module[..] {
        OPERATION => vec!["components were started again".to_owned()],
        module => vec![format!("it belongs to `{module}`, which will be started again")],
    };
    ImportFailed { message, notes }.into()
}

impl Host {
    pub fn new(engine: &Engine) -> Self {
        let mut linker = wasi::linker(engine).expect("the names of its functions differ");
        let exchanges = Arc::<Exchanges>::default();
        serve::add_exchanges(&mut linker, &exchanges).expect("nothing else has this name");
        let stops = Stops::default();
        let known = stops.clone();
        linker
            .instance(adapter::SIGNAL)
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
            plan: None,
            stops,
            last_id: crate::standard::INPUT,
        }
    }

    /// Adds a component whose exports can be imported. The name is for messages.
    pub fn add(&mut self, name: &str, bytes: &[u8]) -> Result<()> {
        self.contents.push(Contents::read(name, bytes)?);
        self.components.push((name.to_owned(), bytes.to_owned()));
        self.plan = None;
        Ok(())
    }

    /// Forgets the adapters, because components or functions of the host may be added.
    pub(crate) fn forget_adapters(&mut self) {
        self.plan = None;
    }

    /// The adapters that were made only for functions of the host.
    pub(crate) fn helpers(&self) -> impl Iterator<Item = &[u8]> {
        let made = self.plan.iter().flat_map(|plan| {
            let is_of_host = |group: &usize| plan.groups.all[*group].components.is_empty();
            plan.made.iter().filter(move |(group, _)| is_of_host(group))
        });
        made.map(|(_, made)| &made.adapter.bytes[..])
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

    /// A component and all those that can implement its imports, as one. Without it, this is all of
    /// them, with everything that they export.
    pub fn join(&self, main: Option<&[u8]>) -> Result<Component> {
        Component::new(&self.engine, join(&self.components, main)?)
    }

    pub fn store(&self) -> Store<Wasi> {
        let mut store = Store::new(&self.engine, self.grants.wasi());
        store.set_epoch_deadline(1);
        // This limits how much data one call can copy, to protect hosts of many programs.
        store.set_hostcall_fuel(usize::MAX);
        store
    }

    /// What runs when nothing was called yet.
    pub(crate) fn start(&self) -> Running {
        Running {
            stores: BTreeMap::new(),
            live: HashMap::new(),
            found: HashMap::new(),
            calls: BTreeMap::new(),
            forgotten: Vec::new(),
            last_call: 0,
            last_ended: 0,
            ends: BTreeMap::new(),
            resources: BTreeMap::new(),
            first_id: self.last_id + 1,
            last_id: self.last_id,
            lost: Losses::default(),
        }
    }

    /// Forgets what ran, but not which numbers the session can still have.
    pub(crate) fn retire(&mut self, running: &Running) {
        self.last_id = self.last_id.max(running.last_id);
    }

    pub fn instantiate(&self, store: &mut Store<Wasi>, component: &Component) -> Result<Instance> {
        self.runtime.block_on(self.linker.instantiate_async(store, component))
    }

    /// Finds the function that implements an import, and starts what it needs.
    pub(crate) fn find(
        &mut self,
        running: &mut Running,
        import: &Import,
        packages: &Packages,
    ) -> Result<Found> {
        if let Some(found) = running.found.get(import) {
            return Ok(found.clone());
        }
        let resolve = packages.resolve();
        if let Some(actual) = actual(&self.contents, import)
            && let Some(expected) = abel_wit::structure(resolve, import)
            && actual != expected
        {
            return Err(mismatch(import, &expected, &actual));
        }
        let plan = self.plan.get_or_insert_with(|| Plan {
            groups: Groups::new(resolve, &self.linker, &self.contents),
            made: HashMap::new(),
            missing: HashSet::new(),
        });
        let group = plan.groups.find(import).filter(|_| !plan.missing.contains(import));
        let group = group.ok_or_else(|| missing(import))?;
        if !plan.made.contains_key(&group) {
            let made = self.make(group, import, packages)?;
            let plan = self.plan.as_mut().expect("it was made above");
            match made {
                Some(made) => _ = plan.made.insert(group, Arc::new(made)),
                None => {
                    plan.missing.insert(import.clone());
                    return Err(missing(import));
                }
            }
        }
        self.start_group(running, group, import)?;
        let live = &running.live[&group];
        let (store, instance) = (running.stores.get_mut(&live.store).unwrap(), live.instance);
        let called = live.made.adapter.functions.get(import).ok_or_else(|| missing(import))?;
        let func = match import.suspends {
            true => Callee::Async(typed(store, &instance, &called.name())?),
            false => Callee::Sync(typed(store, &instance, &called.name())?),
        };
        let found = Found { group, func, made: live.made.clone(), import: import.clone() };
        running.found.insert(import.clone(), found.clone());
        Ok(found)
    }

    /// Makes the adapter of a group, or returns `None` if nothing implements what was wanted.
    fn make(&self, group: usize, wanted: &Import, packages: &Packages) -> Result<Option<Made>> {
        let plan = self.plan.as_ref().expect("it has the group");
        let groups = &plan.groups;
        let group = &groups.all[group];
        let components = group.components.iter().map(|one| self.components[*one].clone());
        let components: Vec<_> = components.collect();
        let try_make = |components: &[(String, Vec<u8>)], functions: &[(String, &Function)]| {
            // The same functions make the same adapter in every project.
            let mut functions = functions.to_vec();
            functions.sort_by(|a, b| (&a.0, &a.1.name).cmp(&(&b.0, &b.1.name)));
            let Some(adapter) = adapter::adapter(packages, &functions)? else { return Ok(None) };
            let component = match components {
                [] => prelude::component(&self.engine, &adapter.bytes)?,
                _ => {
                    let mut all = components.to_vec();
                    all.push(("the adapter".into(), adapter.bytes.clone()));
                    Component::new(&self.engine, join(&all, None)?)?
                }
            };
            let is_of_host = components.is_empty();
            Ok(Some(Made { component: self.prepare(&component)?, adapter, is_of_host }))
        };
        let [own, of_host] = groups.functions(group, packages.resolve(), &self.contents);
        let error = match try_make(&components, &[&own[..], &of_host].concat()) {
            Ok(made) => return Ok(made),
            Err(error) if of_host.is_empty() => return Err(error),
            Err(error) => error,
        };
        // The host lacks some of them, or has other types for them.
        let is_there = |function: &(String, &Function)| {
            matches!(try_make(&[], std::slice::from_ref(function)), Ok(Some(_)))
        };
        let is_wanted = |function: &&(String, &Function)| {
            function.0 == wanted.module && function.1.name == wanted.name
        };
        if of_host.iter().find(is_wanted).is_some_and(|function| !is_there(function)) {
            return Ok(None);
        }
        let all = own.iter().chain(of_host.iter().filter(|function| is_there(function)));
        // If that doesn't help, it is because of a component.
        try_make(&components, &all.cloned().collect::<Vec<_>>()).map_err(|_| error)
    }

    /// Starts an adapter with its components, unless it runs already.
    fn start_group(&self, running: &mut Running, group: usize, import: &Import) -> Result<()> {
        if running.live.contains_key(&group) {
            return Ok(());
        }
        let plan = self.plan.as_ref().expect("it has the group");
        let (made, number) = (plan.made[&group].clone(), plan.groups.all[group].store);
        let store = running.store(self, number);
        let started = self.runtime.block_on(async {
            let instance = made.component.instantiate_async(&mut *store).await?;
            let memory: TypedFunc<(u32, u32), (WasmList<u8>,)> = typed(store, &instance, "memory")?;
            let (view,) = memory.call_async(&mut *store, (0, 0)).await?;
            wasmtime::error::Ok((instance, memory, view))
        });
        let started = started.inspect_err(|_| running.lose(self, number, import));
        let (instance, memory, view) = started?;
        let live = Live {
            store: number,
            instance,
            made,
            memory,
            view,
            freed: Vec::new(),
            channels: HashMap::new(),
            drops: HashMap::new(),
        };
        running.live.insert(group, live);
        Ok(())
    }

    /// Calls a function and waits until it is done. If this fails, its store is lost.
    pub(crate) fn call<P, R>(
        &self,
        running: &mut Running,
        group: usize,
        (import, func): (&Import, TypedFunc<P, R>),
        args: P,
    ) -> Result<R>
    where
        P: ComponentNamedList + Lower + Send + Sync,
        R: ComponentNamedList + Lift + Send + Sync + 'static,
    {
        let number = running.live[&group].store;
        let store = running.store(self, number);
        self.runtime.block_on(func.call_async(store, args)).map_err(|error| {
            running.lose(self, number, import);
            failed(import, error)
        })
    }

    /// Makes sure that the view of an adapter's memory has this many pages and all arenas.
    pub(crate) fn look(&self, running: &mut Running, group: usize, pages: u32) -> Result<()> {
        let live = &running.live[&group];
        let size = live.view.len();
        // Other calls can have added some since. The newest is the first one, and has the highest
        // address.
        let memory = live.view.as_le_slice(&running.stores[&live.store]);
        let newest = number(memory, adapter::arena::FIRST, 4)? as usize;
        match size < (pages as usize) << 16 || size <= newest {
            true => self.view(running, group, (0, 0)),
            false => Ok(()),
        }
    }

    fn view(&self, running: &mut Running, group: usize, freed: (u32, u32)) -> Result<()> {
        let Live { store, memory, .. } = running.live[&group];
        let (view,) =
            self.runtime.block_on(memory.call_async(running.store(self, store), freed))?;
        running.live.get_mut(&group).unwrap().view = view;
        Ok(())
    }

    /// The blocks that the next call gives up, as the address of their arena and their number. Small
    /// values are in one arena. Blocks in others are given up before the call.
    pub(crate) fn take_freed(&self, running: &mut Running, group: usize) -> Result<(u32, u32)> {
        let mut freed = std::mem::take(&mut running.live.get_mut(&group).unwrap().freed);
        let last = freed.pop().unwrap_or_default();
        freed.into_iter().try_for_each(|freed| self.view(running, group, freed))?;
        Ok(last)
    }
}

/// How long components can go on after an interrupt. This is for those that only wait: without it,
/// the next one that gets something would fail, and lose what its store has.
const GRACE: Duration = Duration::from_millis(100);

/// Decides what happens to code that runs after an interrupt.
fn interrupted(mut store: StoreHookState<'_, Wasi>) -> Result<UpdateDeadline> {
    let since = store.data_mut().interrupted.get_or_insert_with(Instant::now);
    // It asks again soon.
    Ok(if since.elapsed() < GRACE {
        UpdateDeadline::Continue(0)
    } else {
        UpdateDeadline::Interrupt
    })
}

/// Lets a store run until the next interrupt.
pub(crate) fn allow(store: &mut Store<Wasi>) {
    store.set_epoch_deadline(1);
    store.data_mut().interrupted = None;
}

/// Finds a function of an adapter.
pub(crate) fn typed<P, R>(
    store: &mut Store<Wasi>,
    instance: &Instance,
    name: &str,
) -> Result<TypedFunc<P, R>>
where
    P: ComponentNamedList + Lower,
    R: ComponentNamedList + Lift,
{
    function(store, instance, name).typed(store)
}

pub(crate) fn function(store: &mut Store<Wasi>, instance: &Instance, name: &str) -> Func {
    let interface = instance.get_export_index(&mut *store, None, adapter::INTERFACE);
    let index = instance.get_export_index(&mut *store, interface.as_ref(), name);
    let func = index.and_then(|index| instance.get_func(store, index));
    func.unwrap_or_else(|| panic!("adapters export `{name}`"))
}

impl Live {
    /// The instance, to find other functions.
    pub fn instance(&self) -> Instance {
        self.instance
    }

    /// Where the arenas of its memory are.
    pub fn arenas(memory: &[u8]) -> Result<Vec<(u32, u32)>> {
        use adapter::arena::{END, FIRST, NEXT};
        let mut all = Vec::new();
        let mut next = number(memory, FIRST, 4)?;
        while next != 0 {
            all.push((next, number(memory, next + END, 4)?));
            next = number(memory, next + NEXT, 4)?;
        }
        Ok(all)
    }
}

impl Running {
    /// One of the stores, which is made if it isn't there. An interrupt from before must not stop what
    /// starts now.
    pub fn store(&mut self, host: &Host, number: usize) -> &mut Store<Wasi> {
        let store = self.stores.entry(number).or_insert_with(|| {
            let mut store = host.store();
            store.epoch_deadline_callback(interrupted);
            store
        });
        allow(store);
        store
    }

    /// Forgets a store that can't be used again.
    pub fn lose<'i>(&mut self, host: &Host, number: usize, import: impl Into<Option<&'i Import>>) {
        let import = import.into();
        self.stores.remove(&number);
        let live = std::mem::take(&mut self.live);
        let (lost, kept): (HashMap<_, _>, _) =
            live.into_iter().partition(|(_, live)| live.store == number);
        self.live = kept;
        let groups: HashSet<_> = lost.into_keys().collect();
        self.found.retain(|_, found| !groups.contains(&found.group));
        // Operations of streams belong to no import.
        if let Some(import) = import.filter(|import| import.module != OPERATION) {
            self.lost.module.get_or_insert_with(|| import.module.clone());
        }
        for (id, end) in self.ends.extract_if(.., |_, end| groups.contains(&end.group)) {
            let kind = if end.is_future { Kind::Future } else { Kind::Stream };
            self.lost.handles.insert(id, kind);
        }
        let resources = self.resources.extract_if(.., |_, one| groups.contains(&one.group));
        self.lost.handles.extend(resources.map(|(id, _)| (id, Kind::Resource)));
        let mut stops = host.stops.lock().unwrap();
        for (id, call) in self.calls.extract_if(.., |_, call| call.store == number) {
            stops.remove(&call.ticket);
            self.lost.calls.insert(id);
            self.last_id = self.last_id.max(id);
        }
        drop(stops);
        self.forgotten.retain(|call| call.store != number);
        // None of these numbers may mean something else.
        self.reserve_ids();
    }

    /// Counts everything as lost.
    pub fn lose_all(&mut self, host: &Host) {
        for number in self.stores.keys().copied().collect::<Vec<_>>() {
            self.lose(host, number, None);
        }
    }

    /// Splits this for a session that goes back to when it had only some handles. Returns what goes with
    /// it: the components, since they have a state, and what has one of the handles. The host's
    /// functions have none, so their store stays if possible, with the calls of tasks that are paused.
    pub fn split(&mut self, host: &Host, handles: &HashMap<u32, (u64, Kind)>) -> Self {
        self.reserve_ids();
        let store = |group| self.live[&group].store;
        let is_kept = |id: &u32, serial| handles.get(id).is_some_and(|(known, _)| *known == serial);
        let ends = self.ends.iter().map(|(id, end)| (id, end.serial, end.group));
        let mut all =
            ends.chain(self.resources.iter().map(|(id, one)| (id, one.serial, one.group)));
        let goes = all.any(|(id, serial, group)| store(group) == 0 && is_kept(id, serial))
            || self.live.values().any(|live| live.store == 0 && !live.made.is_of_host);
        let goes = |number: usize| goes || number != 0;
        let mut new = Self { last_id: self.last_id, first_id: self.first_id, ..host.start() };
        new.last_call = self.last_call;
        new.ends.extend(self.ends.extract_if(.., |_, end| goes(self.live[&end.group].store)));
        let resources = self.resources.extract_if(.., |_, one| goes(self.live[&one.group].store));
        new.resources.extend(resources);
        new.calls.extend(self.calls.extract_if(.., |_, call| goes(call.store)));
        new.forgotten.extend(self.forgotten.extract_if(.., |call| goes(call.store)));
        new.stores.extend(self.stores.extract_if(.., |number, _| goes(*number)));
        new.found.extend(self.found.extract_if(|_, found| goes(self.live[&found.group].store)));
        new.live.extend(self.live.extract_if(|_, live| goes(live.store)));
        new
    }

    /// Makes sure that new numbers are higher than all that there were.
    pub fn reserve_ids(&mut self) {
        let calls = self.calls.keys().next_back();
        self.last_id = self.last_id.max(calls.copied().unwrap_or_default());
        self.first_id = self.last_id + 1;
    }

    /// What is lost with all of it.
    pub fn losses(&self) -> Losses {
        let handles = self.handles().into_iter().map(|(id, (_, kind))| (id, kind)).collect();
        Losses { module: None, calls: self.calls.keys().copied().collect(), handles }
    }

    /// A number that nothing has.
    pub fn new_id(&self) -> u32 {
        let is_free = |id: &u32| {
            !(self.calls.contains_key(id)
                || self.ends.contains_key(id)
                || self.resources.contains_key(id))
        };
        (self.first_id..).find(is_free).unwrap()
    }

    /// A number that no other call has.
    pub fn next_ticket(&mut self) -> u32 {
        self.last_call += 1;
        self.last_call
    }

    /// The ends that aren't among the given ones. The writer of a future isn't mentioned: it
    /// can't be dropped without a value, so one that a cancelled task had stays open.
    pub fn unused_ends(&self, links: &HashSet<u32>) -> impl Iterator<Item = u32> {
        let ends = self.ends.iter().filter(|(id, _)| !links.contains(id));
        ends.filter(|(_, end)| !(end.is_writer && end.is_future)).map(|(id, _)| *id)
    }

    /// The resources that aren't among the given numbers.
    pub fn unused_resources(&self, links: &HashSet<u32>) -> impl Iterator<Item = u32> {
        self.resources.keys().filter(|id| !links.contains(id)).copied()
    }
}
