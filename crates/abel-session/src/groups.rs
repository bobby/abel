//! Which functions need the same adapter, and which components the same store.
//!
//! A handle can't leave its store, and a resource should stay in its adapter, because it can't move
//! while a call borrows it. On the other hand, a trap ends everything that is in a store. So
//! whatever can share handles is together, and everything else isn't.

use crate::adapter::{ROOT, functions_of, resource};
use crate::wasi::Wasi;
use abel_compiler::wit::Import;
use std::collections::{BTreeSet, HashMap};
use wasmtime::component::Linker;
use wit_component::DecodedWasm;
use wit_parser::{Function, Handle, Resolve, Type, TypeDefKind};

/// What is known about a component that others can import.
pub struct Contents {
    resolve: Resolve,
    imports: Vec<String>,
    exports: Vec<String>,
}

/// Some components with functions, whose adapter also has those functions of the host that use the
/// same resources. Or only functions of the host.
#[derive(Default)]
pub struct Group {
    /// The components by their numbers, in order.
    pub components: Vec<usize>,
    /// The interfaces and the functions of worlds.
    units: Vec<Unit>,
    /// The number of its store. All that can have handles of the host are in the first one.
    pub store: usize,
}

/// An interface, or a function that belongs to a world.
#[derive(Clone, PartialEq, Eq, Hash)]
struct Unit {
    module: String,
    function: Option<String>,
}

impl Unit {
    fn of(module: &str, name: &str) -> Self {
        Self { module: module.into(), function: (module == ROOT).then(|| name.into()) }
    }

    /// The name of the export that implements it.
    fn export(&self) -> &str {
        self.function.as_ref().unwrap_or(&self.module)
    }

    fn functions<'r>(&self, resolve: &'r Resolve) -> Vec<&'r Function> {
        let all = functions_of(resolve, &self.module).into_iter();
        all.filter(|f| self.function.as_ref().is_none_or(|name| *name == f.name)).collect()
    }
}

impl Contents {
    pub fn read(name: &str, bytes: &[u8]) -> wasmtime::Result<Self> {
        let failed = |e| wasmtime::format_err!("reading {name}: {e:#}");
        let DecodedWasm::Component(resolve, world) =
            wit_component::decode(bytes).map_err(failed)?
        else {
            return Err(wasmtime::format_err!("{name} isn't a component"));
        };
        let world = &resolve.worlds[world];
        let imports = world.imports.keys().map(|key| resolve.name_world_key(key)).collect();
        let exports = world.exports.keys().map(|key| resolve.name_world_key(key)).collect();
        Ok(Self { resolve, imports, exports })
    }
}

/// The name of an interface without its version.
pub fn plain(name: &str) -> &str {
    name.split_once('@').map_or(name, |(name, _)| name)
}

/// The functions that the host has, as far as their exact names say so. Another version of an
/// interface could also do.
pub struct Present(HashMap<Unit, BTreeSet<String>>);

impl Present {
    fn new(linker: &Linker<Wasi>, resolve: &Resolve, units: &[Unit]) -> Self {
        // A linker tells this only by refusing to have a function twice.
        let mut linker = linker.clone();
        let mut has = |unit: &Unit, name: &str| {
            let mut instance = match unit.function {
                Some(_) => linker.root(),
                None => match linker.instance(&unit.module) {
                    Ok(instance) => instance,
                    Err(_) => return false,
                },
            };
            instance.func_new(name, |_, _, _, _| Ok(())).is_err()
        };
        let find = |unit: &Unit| {
            let names = unit.functions(resolve).into_iter().map(|f| f.name.clone());
            (unit.clone(), names.filter(|name| has(unit, name)).collect())
        };
        Self(units.iter().map(find).collect())
    }

    fn has(&self, unit: &Unit, name: &str) -> bool {
        self.0.get(unit).is_some_and(|names| names.contains(name))
    }

    fn has_any(&self, unit: &Unit) -> bool {
        self.0.get(unit).is_some_and(|names| !names.is_empty())
    }
}

/// The groups for everything that a session can import.
pub struct Groups {
    pub all: Vec<Group>,
    of: HashMap<Unit, usize>,
    present: Present,
}

/// Sets that can be joined. The number of a set is that of one of its members.
struct Sets(Vec<usize>);

impl Sets {
    fn find(&self, mut member: usize) -> usize {
        while self.0[member] != member {
            member = self.0[member];
        }
        member
    }

    fn join(&mut self, a: usize, b: usize) {
        let (a, b) = (self.find(a), self.find(b));
        self.0[a.max(b)] = a.min(b);
    }
}

/// Adds the interfaces of all resources in a type. Returns whether it has a stream or future.
fn mentions(resolve: &Resolve, ty: &Type, owners: &mut BTreeSet<String>) -> bool {
    let Type::Id(id) = ty else { return false };
    // Each must be looked at, so this can't stop at the first.
    let mut all =
        |types: &[Type]| types.iter().filter(|ty| mentions(resolve, ty, owners)).count() > 0;
    match &resolve.types[*id].kind {
        TypeDefKind::Type(ty) | TypeDefKind::List(ty) | TypeDefKind::Option(ty) => all(&[*ty]),
        TypeDefKind::Record(record) => all(&record.fields.iter().map(|f| f.ty).collect::<Vec<_>>()),
        TypeDefKind::Tuple(tuple) => all(&tuple.types),
        TypeDefKind::Map(key, value) => all(&[*key, *value]),
        TypeDefKind::Variant(variant) => {
            all(&variant.cases.iter().filter_map(|case| case.ty).collect::<Vec<_>>())
        }
        TypeDefKind::Result(result) => {
            all(&result.ok.into_iter().chain(result.err).collect::<Vec<_>>())
        }
        TypeDefKind::Stream(item) | TypeDefKind::Future(item) => {
            all(item.as_slice());
            true
        }
        TypeDefKind::Handle(Handle::Own(id) | Handle::Borrow(id)) => {
            owners.extend(resource(resolve, *id).map(|(interface, _)| interface));
            false
        }
        _ => false,
    }
}

impl Groups {
    pub fn new(resolve: &Resolve, linker: &Linker<Wasi>, contents: &[Contents]) -> Self {
        let interfaces = resolve.interfaces.iter().filter_map(|(id, _)| resolve.id_of(id));
        let interfaces = interfaces.map(|module| Unit { module, function: None });
        let of_worlds = functions_of(resolve, ROOT).into_iter();
        let of_worlds = of_worlds.map(|function| Unit::of(ROOT, &function.name));
        let units: Vec<_> = interfaces.chain(of_worlds).collect();
        let provider =
            |export: &str| contents.iter().position(|c| c.exports.iter().any(|e| e == export));
        let of_host: Vec<_> =
            units.iter().filter(|u| provider(u.export()).is_none()).cloned().collect();
        let present = Present::new(linker, resolve, &of_host);

        // The components come first, and then the units.
        let count = contents.len();
        let mut sets = Sets((0..count + units.len()).collect());
        let mut shares = vec![false; sets.0.len()];
        for (i, one) in contents.iter().enumerate() {
            for import in &one.imports {
                // Another version is a mistake, which joining them explains.
                let is_same = |export: &String| {
                    import == export || (import.contains('/') && plain(import) == plain(export))
                };
                let others = contents.iter().enumerate();
                others
                    .filter(|(_, other)| other.exports.iter().any(is_same))
                    .for_each(|(other, _)| sets.join(i, other));
            }
        }
        for (i, unit) in units.iter().enumerate() {
            let own = provider(unit.export());
            if let Some(own) = own {
                sets.join(count + i, own);
            }
            let (mut owners, mut has_channels) = (BTreeSet::new(), false);
            for function in unit.functions(resolve) {
                for ty in function.params.iter().map(|p| &p.ty).chain(&function.result) {
                    has_channels |= mentions(resolve, ty, &mut owners);
                }
            }
            shares[count + i] |= has_channels;
            for owner in owners {
                let owner = Unit { module: owner, function: None };
                let index = units.iter().position(|unit| *unit == owner).expect("it is there");
                let is_of_host = provider(owner.export()).is_none();
                shares[count + i] |= is_of_host;
                // Nothing implements some interfaces, such as those that only the project exports.
                let fits = own.is_some()
                    || !is_of_host
                    || owner.functions(resolve).is_empty()
                    || present.has_any(unit) == present.has_any(&owner);
                if fits {
                    sets.join(count + i, count + index);
                }
            }
        }

        let (mut all, mut of): (Vec<Group>, _) = (Vec::new(), HashMap::new());
        let mut numbers = HashMap::new();
        let mut shared = BTreeSet::new();
        for (member, shares) in shares.into_iter().enumerate() {
            let group = *numbers.entry(sets.find(member)).or_insert_with(|| {
                all.push(Group::default());
                all.len() - 1
            });
            if shares {
                shared.insert(group);
            }
            match units.get(member.wrapping_sub(count)) {
                Some(unit) => {
                    of.insert(unit.clone(), group);
                    all[group].units.push(unit.clone());
                }
                None => all[group].components.push(member),
            }
        }
        let mut last = 0;
        for (number, group) in all.iter_mut().enumerate() {
            if !group.components.is_empty() && !shared.contains(&number) {
                last += 1;
                group.store = last;
            }
        }
        Self { all, of, present }
    }

    pub fn find(&self, import: &Import) -> Option<usize> {
        self.of.get(&Unit::of(&import.module, &import.name)).copied()
    }

    /// The functions that the adapter of a group should have, those of components first. The
    /// others may be missing.
    pub fn functions<'r>(
        &self,
        group: &Group,
        resolve: &'r Resolve,
        contents: &[Contents],
    ) -> [Vec<(String, &'r Function)>; 2] {
        let mut all = [Vec::new(), Vec::new()];
        for unit in &group.units {
            let functions = unit.functions(resolve).into_iter();
            let is_of_host = provider(contents, unit.export()).is_none();
            let has_any = self.present.has_any(unit);
            let functions = functions.filter(|function| match is_of_host {
                true => !has_any || self.present.has(unit, &function.name),
                false => {
                    let (module, name) = (unit.module.clone(), function.name.clone());
                    let import = Import { module, name, suspends: function.kind.is_async() };
                    let actual = actual(contents, &import);
                    actual.is_some() && actual == abel_wit::structure(resolve, &import)
                }
            });
            all[usize::from(is_of_host)].extend(functions.map(|f| (unit.module.clone(), f)));
        }
        all
    }
}

/// The component that has an export.
fn provider<'c>(contents: &'c [Contents], export: &str) -> Option<&'c Contents> {
    contents.iter().find(|contents| contents.exports.iter().any(|e| e == export))
}

/// The type of an import in the component that has it.
pub fn actual(contents: &[Contents], import: &Import) -> Option<String> {
    let unit = Unit::of(&import.module, &import.name);
    abel_wit::structure(&provider(contents, unit.export())?.resolve, import)
}
