//! What a change does to a running session, as data.
//!
//! [`Compiler::prepare`] makes a [`Patch`] with everything that whoever runs the session needs.
//! That doesn't know the compiler's state, so a patch can be stored, sent and applied elsewhere.
//! The compiler is ahead of the session until it hears with [`Compiler::commit`] or
//! [`Compiler::abort`] what became of the patch.

use crate::compiler::{Result, Saved};
use crate::emit::{self, Details};
use crate::layout::{Layouts, Shape, Types};
use crate::state::{Class, DefKind, State, TypeDef};
use crate::types::{Collection, Con, Named, Type, TypeId};
use crate::wit::Import;
use crate::{Compiler, DefId, Unit};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

/// Numbers the patches of a session. None is used twice, also if a patch fails.
pub type Revision = u32;

/// One change to a session, given the patches before it.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Patch {
    /// The last patch that was committed. This one can be applied only after that.
    pub base: Revision,
    pub revision: Revision,
    /// The module to add, or nothing if there is no new code.
    #[serde(with = "bytes")]
    pub wasm: Vec<u8>,
    /// The modules that were compiled with the library that it needs. Some can be there already.
    pub library: BTreeSet<u32>,
    /// How many slots the table must have.
    pub table: u32,
    /// The slots of definitions that the module fills.
    pub functions: Vec<Filled>,
    /// The values that the module computes.
    pub values: Vec<Held>,
    /// The globals whose values are replaced or given up, with the types of the old values.
    pub replaced: Vec<(u32, Type)>,
    /// The values that are computed in turn, if one of them can wait or if old values must be
    /// dropped. Otherwise, `INIT` computes all.
    pub steps: Vec<(DefId, Type)>,
    /// The globals with the old values. `INIT` must be given these to drop once nothing can fail.
    pub old: Vec<String>,
    pub run: Run,
    /// The types that earlier patches didn't describe.
    pub types: Vec<(TypeId, TypeInfo)>,
    /// For each kind of stream and future, an import that has it, and which of its streams and
    /// futures it is. Nothing if these are the same as before.
    pub channels: Option<Vec<(String, (Import, u32))>>,
    pub details: Details,
}

/// A slot of the table that gets a function.
#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub struct Filled {
    pub slot: u32,
    /// Whether the function is still right if the patch fails, because only its module is new.
    pub stays: bool,
}

/// A value of a definition.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Held {
    pub id: DefId,
    /// The number in the names of the globals that hold it.
    pub global: u32,
    pub ty: Type,
    /// Whether it is what is called instead of an import, if anything. Nothing is once no code runs
    /// that wants this.
    pub is_replacement: bool,
    /// Whether it stays if the patch fails after computing it. Tasks that go on can use the
    /// library's values.
    pub stays: bool,
}

/// What a patch returns.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub enum Run {
    #[default]
    Nothing,
    /// One of the values that it computed, by its global.
    Value(u32, Type),
    /// The result of `EVAL`.
    Expression(Type),
}

/// What must be known about a type to find values of it in memory.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct TypeInfo {
    pub shape: Shape,
    pub role: Role,
    /// The types of the fields in each case. Type variables stand for its arguments.
    pub fields: Vec<Vec<Type>>,
}

/// What the host of a session knows some types of the library for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Role {
    Other,
    /// A resource of another component.
    Resource,
    /// What the end of a stream refers to its other end with, if a component has that.
    Link,
    /// What `binding` gives a definition.
    Bound,
    Syntax,
    Collection(Collection),
}

/// The types that patches have described.
#[derive(Default)]
pub struct TypeTable {
    types: HashMap<TypeId, TypeInfo>,
    /// The type of what a task keeps in `fiber::BOUND`.
    bound: Option<Type>,
}

impl TypeTable {
    pub fn add(&mut self, types: &[(TypeId, TypeInfo)]) {
        for (id, info) in types {
            if info.role == Role::Bound {
                self.bound = Some(bound_type(Con::Named(Arc::new(Named::new(*id, "Bound")))));
            }
            self.types.insert(*id, info.clone());
        }
    }

    fn info(&self, ty: &Type) -> Option<&TypeInfo> {
        let id = ty.named()?.id;
        Some(self.types.get(&id).unwrap_or_else(|| panic!("no patch described `{ty}`")))
    }

    pub fn role(&self, ty: &Type) -> Role {
        self.info(ty).map_or(Role::Other, |info| info.role)
    }

    pub fn bound_type(&self) -> &Type {
        self.bound.as_ref().expect("the first patch describes it")
    }

    /// The types of the fields of a record.
    pub fn record(&self, ty: &Type) -> Vec<Type> {
        let mut all = Vec::new();
        self.fields(ty, &mut |_, field| all.push(field.clone()));
        all
    }
}

impl Types for TypeTable {
    fn is_map(&self, ty: &Type) -> bool {
        self.role(ty) == Role::Collection(Collection::Map)
    }

    fn shape(&self, ty: &Type) -> Option<Shape> {
        Some(self.info(ty)?.shape)
    }

    fn fields(&self, ty: &Type, visit: &mut dyn FnMut(usize, &Type)) {
        let (Some(info), Type::Con(_, args)) = (self.info(ty), ty) else { return };
        for (case, fields) in info.fields.iter().enumerate() {
            for field in fields {
                match args.is_empty() {
                    true => visit(case, field),
                    false => visit(case, &field.substitute(args)),
                }
            }
        }
    }
}

/// The type of what a task keeps in `fiber::BOUND`, given that of each thing that is bound.
pub(crate) fn bound_type(bound: Con) -> Type {
    Type::new(Con::Atom, [Type::new(Con::Array, [Type::new(bound, [])])])
}

/// Writes bytes as such, and not as a list of numbers.
mod bytes {
    use serde::{Deserializer, Serializer};

    pub fn serialize<S: Serializer>(bytes: &[u8], serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_bytes(bytes)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(deserializer: D) -> Result<Vec<u8>, D::Error> {
        struct Visitor;

        impl serde::de::Visitor<'_> for Visitor {
            type Value = Vec<u8>;

            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("bytes")
            }

            fn visit_bytes<E>(self, bytes: &[u8]) -> Result<Vec<u8>, E> {
                Ok(bytes.to_owned())
            }
        }

        deserializer.deserialize_bytes(Visitor)
    }
}

impl Patch {
    /// The name that the module of a patch has in backtraces. Those of the library are numbers.
    pub fn module_name(revision: Revision) -> String {
        format!("patch-{revision}")
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        crate::snapshot::write(self)
    }

    /// Reads what `to_bytes` returned, or returns nothing if it isn't that.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        crate::snapshot::read(bytes)
    }
}

impl State {
    fn type_info(&self, id: TypeId) -> TypeInfo {
        let def = self.type_def(id);
        let params = (0..def.params as u32).map(Type::Var);
        let con = Con::Named(Arc::new(Named::new(id, &def.name)));
        let ty = Type::new(con.clone(), params);
        let role = match self.collection(&con) {
            Some(kind) => Role::Collection(kind),
            _ if def.resource.is_some() => Role::Resource,
            _ if self.is_link(&ty) => Role::Link,
            _ if self.is_library_type(&ty, "Bound") => Role::Bound,
            _ if self.is_syntax(&ty) => Role::Syntax,
            _ => Role::Other,
        };
        let shape = self.shape(&ty).expect("it has a definition");
        let mut fields = vec![
            Vec::new();
            match shape {
                Shape::Variant(count) => count,
                Shape::Record => 1,
                // What these consist of is known.
                Shape::Dynamic | Shape::Flags(_) => 0,
            }
        ];
        if !fields.is_empty() {
            self.fields(&ty, &mut |case, field| fields[case].push(field.clone()));
        }
        TypeInfo { shape, role, fields }
    }

    /// Describes all types that some types lead to, except for those in `known`.
    pub fn describe_types<'t>(
        &self,
        types: impl IntoIterator<Item = &'t Type>,
        known: &BTreeSet<TypeId>,
    ) -> Vec<(TypeId, TypeInfo)> {
        let mut open: Vec<Type> = types.into_iter().cloned().collect();
        let mut found = BTreeMap::new();
        while let Some(ty) = open.pop() {
            let Type::Con(con, parts) = &ty else { continue };
            open.extend(parts.iter().cloned());
            if let Con::Named(named) = con
                && !known.contains(&named.id)
                && !found.contains_key(&named.id)
            {
                let info = self.type_info(named.id);
                open.extend(info.fields.iter().flatten().cloned());
                found.insert(named.id, info);
            }
        }
        found.into_iter().collect()
    }
}

/// What the patches so far have told the session.
#[derive(Clone, Default)]
pub(crate) struct History {
    /// The last patch that was committed.
    committed: Revision,
    /// The last one that was made.
    last: Revision,
    is_pending: bool,
    types: BTreeSet<TypeId>,
    channels: Vec<(String, (Import, u32))>,
}

/// What the compiler knew at some time, except for the texts that it has read.
#[derive(Clone)]
pub struct Checkpoint {
    saved: Saved,
    slots: u32,
    globals: u32,
    order: u32,
    needs: BTreeMap<String, BTreeSet<String>>,
    history: History,
}

impl Checkpoint {
    /// About how many bytes it has for itself. Definitions are shared, but not the lists of them.
    pub fn size(&self) -> usize {
        // An entry in the list, and often a name with its place in a namespace. This is measured, with
        // what the allocator adds to small blocks.
        const DEFINITION: usize = 96;
        self.saved.state.defs.len() * DEFINITION
    }
}

/// A change that the compiler has made and the session hasn't yet.
pub struct Pending {
    pub patch: Patch,
    pub unit: Unit,
    saved: Saved,
}

impl Compiler {
    /// Makes a change, and the patch that makes it in a session. If this fails, nothing has changed.
    /// Otherwise, `commit` or `abort` must come before the next one.
    pub fn prepare(&mut self, change: impl FnOnce(&mut Self) -> Result<Unit>) -> Result<Pending> {
        assert!(!self.history.is_pending, "only one change can be pending");
        let (saved, globals) = (self.save(), self.globals);
        let mut unit = change(self)?;
        // A form can define a value more than once. Only the last definition is computed, and only
        // what was there before is replaced.
        let (mut values, mut replaced) = (BTreeSet::new(), BTreeSet::new());
        unit.values.retain(|id| values.insert(*id));
        unit.replaced.retain(|(global, _)| *global < globals && replaced.insert(*global));
        self.history.last += 1;
        self.history.is_pending = true;
        let (base, revision) = (self.history.committed, self.history.last);
        let patch = match unit.is_empty() {
            true => Patch { base, revision, ..Patch::default() },
            false => self.patch(base, revision, &unit, &saved.state),
        };
        Ok(Pending { patch, unit, saved })
    }

    fn patch(&mut self, base: Revision, revision: Revision, unit: &Unit, saved: &State) -> Patch {
        let name = Patch::module_name(revision);
        let mut output = emit::session(&self.state, unit, &name, self.slots, self.options);
        self.reserve_slots(output.slots);
        let details = output.take_details();
        let state = &self.state;

        let functions = unit.functions.iter().copied().collect::<BTreeSet<_>>();
        let functions = functions.into_iter().filter_map(|id| {
            let Some(DefKind::Function { slot, .. }) = &state.def(id).kind else { return None };
            let before = saved.defs.get(id.0 as usize);
            let stays = before.is_some_and(|def| Arc::ptr_eq(def, &state.defs[id.0 as usize]));
            Some(Filled { slot: *slot, stays })
        });
        let value = |id: DefId| {
            let DefKind::Value { ty, global, .. } = state.def(id).kind() else {
                unreachable!("it is a value")
            };
            (*global, ty.clone())
        };
        let values = unit.values.iter().map(|id| {
            let (global, ty) = value(*id);
            let is_replacement = state.replaced_import(*id).is_some();
            let stays = (id.0 as usize) < saved.defs.len() && state.is_library(*id);
            Held { id: *id, global, ty, is_replacement, stays }
        });
        let values: Vec<_> = values.collect();
        let run = match (unit.last, &unit.entry) {
            (Some(id), _) => {
                let (global, ty) = value(id);
                Run::Value(global, ty)
            }
            (None, Some((ty, _))) => Run::Expression(ty.clone()),
            (None, None) => Run::Nothing,
        };

        let of_run = match &run {
            Run::Value(_, ty) | Run::Expression(ty) => Some(ty),
            Run::Nothing => None,
        };
        let bound = state.bound_type();
        let types = values.iter().map(|value| &value.ty);
        let types = types.chain(unit.replaced.iter().map(|(_, ty)| ty)).chain(of_run);
        let types = types.chain(output.steps.iter().map(|(_, ty)| ty)).chain([&bound]);
        let types = types.chain(details.holders.iter().flat_map(|(_, holder)| holder.types()));
        let types = state.describe_types(types, &self.history.types);

        let channels = state.channel_sources().map(|(name, from)| (name, from.clone()));
        let mut channels: Vec<_> = channels.collect();
        channels.sort();
        Patch {
            base,
            revision,
            wasm: output.wasm,
            library: unit.modules.clone(),
            table: self.slots,
            functions: functions.collect(),
            values,
            replaced: unit.replaced.clone(),
            steps: output.steps,
            old: output.old,
            run,
            types,
            channels: (channels != self.history.channels).then_some(channels),
            details,
        }
    }

    /// What is needed to go on from here later, in a session that is as this one is now.
    pub fn checkpoint(&self) -> Checkpoint {
        assert!(!self.history.is_pending, "nobody knows yet whether the last change stays");
        Checkpoint {
            saved: self.save(),
            slots: self.slots,
            globals: self.globals,
            order: self.order,
            needs: self.needs.clone(),
            history: self.history.clone(),
        }
    }

    /// Goes on from a checkpoint. Revisions since then aren't used again.
    pub fn go_to(&mut self, checkpoint: Checkpoint) {
        let Checkpoint { saved, slots, globals, order, needs, history } = checkpoint;
        let last = self.history.last;
        self.restore(saved);
        (self.slots, self.globals, self.order) = (slots, globals, order);
        (self.needs, self.history) = (needs, history);
        self.history.last = self.history.last.max(last);
    }

    /// The last change that was kept.
    pub fn revision(&self) -> Revision {
        self.history.committed
    }

    /// Keeps a change whose patch was applied.
    pub fn commit(&mut self, pending: Pending) -> Unit {
        let Pending { patch, unit, .. } = pending;
        let history = &mut self.history;
        history.is_pending = false;
        history.committed = patch.revision;
        history.types.extend(patch.types.iter().map(|(id, _)| *id));
        if let Some(channels) = patch.channels {
            history.channels = channels;
        }
        unit
    }

    /// Undoes a change whose patch failed. `kept` has the values that the session keeps anyway.
    pub fn abort(&mut self, pending: Pending, kept: &[DefId]) {
        let Pending { saved, .. } = pending;
        self.history.is_pending = false;
        let new = self.state.types.split_off(saved.state.types.len());
        self.restore(saved);
        // Tasks that go on can have values of the new types, so later types need other numbers.
        // These are never current, because their definition isn't a type.
        let other = self.state.defs.iter().position(|def| def.class == Class::Function);
        let def = DefId(other.expect("the library has functions") as u32);
        let gone = |ty: &Arc<TypeDef>| TypeDef { def, exported: None, ..TypeDef::clone(ty) };
        self.state.types.extend(new.iter().map(|ty| Arc::new(gone(ty))));
        self.state.installed.extend(kept);
    }

    /// The global that holds the value of a definition, with its type.
    pub fn value(&self, id: DefId) -> (u32, &Type) {
        let DefKind::Value { ty, global, .. } = self.state.def(id).kind() else {
            panic!("`{}` isn't a value", self.state.def(id).name)
        };
        (*global, ty)
    }
}

/// How many core values hold a value.
pub fn flat_count(types: &TypeTable, ty: &Type) -> usize {
    Layouts::new(types).flat(ty).len()
}
