use crate::DefId;
use crate::infer::Input;
use crate::ir::Code;
use crate::library::{CLI, HTTP, always_visible};
use crate::modes::{Declared, Modes};
use crate::protocol::{Head, Implementation, Part};
use crate::types::{Con, Generic, Named, Prim, Signature, Type, TypeId};
use crate::wit::Import;
use abel_syntax::{Diagnostic, Form, Span, Symbol};
use serde::{Deserialize, Serialize};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

/// Every namespace and definition. Cloning is cheap enough to undo a failed change.
#[derive(Clone, Default, Serialize, Deserialize)]
pub struct State {
    pub(crate) namespaces: BTreeMap<String, Namespace>,
    pub(crate) defs: Vec<Arc<Def>>,
    pub(crate) types: Vec<Arc<TypeDef>>,
    /// Imports and library functions that a session has code for already.
    pub(crate) installed: BTreeSet<DefId>,
    /// For each import that isn't async, the value that holds what is called instead of it,
    /// if anything. No namespace contains these values.
    pub(crate) replacements: BTreeMap<DefId, DefId>,
    /// How many of the definitions belong to the library. They come first.
    pub(crate) library: u32,
    /// How many definitions the snapshot has that this started with, or the library if there is
    /// none. They are installed when something uses them.
    pub(crate) compiled: u32,
    /// Generic functions compiled for concrete types. Each is a definition of its own,
    /// which no namespace contains.
    pub(crate) instances: HashMap<(DefId, Arc<[Type]>), DefId>,
    /// How types implement protocols.
    pub(crate) implementations: HashMap<(DefId, Head), Implementation>,
    /// For each protocol, the type of its dynamic values.
    pub(crate) dynamics: HashMap<DefId, Dynamic>,
    /// The imports that have a stream with items of a type or, if the first part is true, such
    /// a future, and which of their streams and futures it is.
    pub(crate) channels: HashMap<(bool, Type), Vec<(Import, u32)>>,
    /// The files of Abel's namespaces that were required.
    pub(crate) bundled_files: Vec<abel_syntax::FileId>,
    /// Namespaces that were compiled with the library but that nothing has required.
    pub(crate) asleep: BTreeMap<String, Arc<Asleep>>,
    /// The value of the last expression, which `*1` names, if a session keeps it.
    pub(crate) last: Option<DefId>,
    /// Where tools learn how names are used.
    #[serde(skip)]
    pub(crate) watch: crate::watch::Watch,
}

/// A namespace that nobody can see until it is required.
#[derive(Clone, Serialize, Deserialize)]
pub(crate) struct Asleep {
    pub namespace: Namespace,
    /// Its definitions, also those that it has no names for.
    pub defs: Vec<DefId>,
    /// The namespaces that must be awake with it.
    pub needs: BTreeSet<String>,
}

/// The type of a protocol's dynamic values, which has its name.
#[derive(Clone, Serialize, Deserialize)]
pub(crate) enum Dynamic {
    /// A hidden record with a function for each method, and the function that makes one of a
    /// value, for places that expect one.
    Type(DefId, DefId),
    /// There is none, because of the method at the span.
    Unable(Span, String),
}

/// A record or variant type. It never changes: redefining a name makes a new type.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TypeDef {
    pub name: String,
    pub def: DefId,
    /// How many type parameters it has. They are variables in the types of its fields.
    pub params: usize,
    /// Whether `^:owned` marks it: each value has one owner.
    pub is_owned: bool,
    /// For a resource of another component, the module that has the function to drop it.
    pub resource: Option<Arc<str>>,
    /// For a resource that the program exports, its interface and its name there.
    pub exported: Option<Arc<(String, String)>>,
    /// Whether it is a WIT type of flags. The compiler treats it as a record of booleans, but
    /// each takes only one bit.
    pub is_flags: bool,
    pub kind: TypeKind,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum TypeKind {
    Record(Vec<Field>),
    Variant(Vec<Case>),
}

impl TypeKind {
    /// The types of all fields, in every case.
    pub fn field_types(&self) -> impl Iterator<Item = Type> {
        let (fields, cases) = match self {
            TypeKind::Record(fields) => (&fields[..], &[][..]),
            TypeKind::Variant(cases) => (&[][..], &cases[..]),
        };
        fields.iter().chain(cases.iter().flat_map(|case| &case.fields)).map(|f| f.ty.clone())
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Field {
    pub name: String,
    pub ty: Type,
    /// What the type says about which arguments functions borrow.
    pub modes: Modes,
    pub span: Span,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Case {
    pub name: String,
    pub fields: Vec<Field>,
    pub span: Span,
}

/// What a name is defined as.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Class {
    Function,
    Value,
    Type,
    Protocol,
}

#[derive(Clone, Default, Serialize, Deserialize)]
pub(crate) struct Namespace {
    pub aliases: BTreeMap<String, String>,
    pub refers: BTreeMap<String, DefId>,
    pub defs: BTreeMap<String, DefId>,
    /// The cases of its variants, with the variant and the position in it.
    pub cases: BTreeMap<String, (DefId, usize)>,
    /// Names that a WIT interface gives to types that aren't its own definitions.
    pub type_names: BTreeMap<String, Type>,
    /// Parts of a WIT interface that can't be used, with the reasons.
    pub unsupported: BTreeMap<String, String>,
}

impl Namespace {
    /// Whether nothing was defined or required in it.
    pub fn is_empty(&self) -> bool {
        self.defs.is_empty() && self.aliases.is_empty() && self.refers.is_empty()
    }
}

/// An `^:export` mark.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Export {
    /// `interface#function`, if it was given.
    pub path: Option<String>,
    pub span: Span,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct Def {
    pub namespace: String,
    pub name: String,
    /// Where the name is.
    pub span: Span,
    /// The whole definition, for checking it again.
    #[serde(with = "crate::snapshot::shared")]
    pub(crate) form: Arc<Form>,
    pub param_spans: Vec<Span>,
    /// What a WIT package says about it.
    pub docs: Option<Arc<str>>,
    pub export: Option<Export>,
    /// The core export name that a WIT world gives it.
    pub export_name: Option<String>,
    pub(crate) is_wrapped: bool,
    /// Which parameters a WIT world only lends it.
    pub(crate) borrows: Vec<bool>,
    pub(crate) deps: BTreeSet<DefId>,
    /// Missing only while the definition is being compiled for the first time.
    pub(crate) kind: Option<DefKind>,
    pub class: Class,
    pub broken: Option<Broken>,
    /// Why it may suspend: the first such call, why its callee may, and so on.
    pub(crate) suspension: Arc<[(Span, String)]>,
    pub(crate) instance: Option<Instance>,
    /// What it does with values that have one owner.
    pub(crate) ownership: crate::owned::Ownership,
    /// What it is a part of, if it isn't a definition of its own.
    pub(crate) part: Option<Part>,
    /// Present for macros.
    pub(crate) macro_params: Option<MacroParams>,
    /// Whether a macro made the definition.
    pub(crate) expanded: bool,
    /// Whether only its own namespace can name it. The library uses this.
    pub(crate) is_private: bool,
    /// Whether it is part of one of Abel's namespaces that must be required.
    pub(crate) is_bundled: bool,
    /// Whether its namespace is one that nothing has required.
    pub(crate) is_asleep: bool,
    /// Whether `^:test` marks it as a test.
    pub is_test: bool,
    /// Whether `binding` can give it another value.
    pub(crate) is_dynamic: bool,
    /// Whether a session gave up its value, which nothing uses any more.
    pub is_released: bool,
}

/// How many arguments a macro takes.
#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub(crate) struct MacroParams {
    pub required: usize,
    pub has_rest: bool,
}

/// Where names are looked up.
#[derive(Clone, Copy)]
pub struct Scope<'a> {
    pub ns: &'a str,
    /// Whether a macro made the code. Such code can also name the namespaces that required
    /// ones require, because its names are qualified where the macro is.
    pub expanded: bool,
}

impl<'a> From<&'a str> for Scope<'a> {
    fn from(ns: &'a str) -> Self {
        Self { ns, expanded: false }
    }
}

/// What a specialized function was made from.
#[derive(Clone, Serialize, Deserialize)]
pub(crate) struct Instance {
    pub generic: DefId,
    pub args: Arc<[Type]>,
    /// The instance that needed it first, if one did.
    pub parent: Option<DefId>,
}

impl Def {
    /// A definition that hasn't been compiled.
    pub(crate) fn new(ns: &str, name: &str, span: Span, form: Form, class: Class) -> Self {
        Self {
            namespace: ns.to_owned(),
            name: name.to_owned(),
            span,
            form: Arc::new(form),
            param_spans: Vec::new(),
            docs: None,
            export: None,
            export_name: None,
            is_wrapped: false,
            borrows: Vec::new(),
            deps: BTreeSet::new(),
            kind: None,
            class,
            broken: None,
            suspension: Arc::new([]),
            instance: None,
            ownership: Default::default(),
            part: None,
            macro_params: None,
            expanded: false,
            is_private: false,
            is_bundled: crate::library::is_bundled(ns),
            is_asleep: false,
            is_test: false,
            is_dynamic: false,
            is_released: false,
        }
    }

    /// Whether it is computed when it is first needed. Its value is then a `Lazy`, which is a
    /// type of the library that programs don't see.
    pub fn is_lazy(&self) -> bool {
        crate::compiler::head(&self.form) == Some("deflazy")
    }

    /// The type that a program sees, for a value.
    pub fn value_type(&self) -> Option<&Type> {
        let Some(DefKind::Value { ty, .. }) = &self.kind else { return None };
        match ty {
            // The function that computes it says whether that can wait.
            Type::Con(_, parts) if self.is_lazy() => match &parts[1] {
                Type::Con(Con::Fn, parts) => parts.first(),
                _ => unreachable!("a lazy value has a function"),
            },
            ty => Some(ty),
        }
    }

    pub fn is_macro(&self) -> bool {
        self.macro_params.is_some()
    }

    /// Whether only its namespace should use it.
    pub fn is_private(&self) -> bool {
        self.is_private
    }

    /// Whether it is a definition of its own, as it is written in the source.
    pub fn is_written(&self) -> bool {
        self.part.as_ref().is_none_or(Part::is_method) && self.instance.is_none() && !self.expanded
    }

    /// Everything that defines it.
    pub fn whole(&self) -> Span {
        self.form.span
    }

    /// Where the names in it are looked up.
    pub(crate) fn scope(&self) -> Scope<'_> {
        Scope { ns: &self.namespace, expanded: self.expanded }
    }

    /// The compiled definition.
    pub fn kind(&self) -> &DefKind {
        self.kind.as_ref().expect("not compiled yet")
    }
}

/// A function that no longer type-checks because something it uses changed. It keeps
/// its old signature, and calling it traps.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Broken {
    pub diagnostics: Arc<Vec<Diagnostic>>,
}

#[derive(Clone, Serialize, Deserialize)]
pub enum DefKind {
    Function {
        signature: Signature,
        /// The table slot that session code calls it through. A slot's signature never
        /// changes.
        slot: u32,
        #[serde(with = "crate::snapshot::shared")]
        code: Arc<Code>,
    },
    /// A function that is compiled for each combination of types it is used with.
    Generic {
        generic: Generic,
        /// The definitions it was inferred with, and its position among them.
        #[serde(with = "crate::snapshot::shared")]
        group: Arc<Vec<Input>>,
        index: usize,
    },
    Value {
        ty: Type,
        /// The session global that holds it. A global's type never changes.
        global: u32,
        #[serde(with = "crate::snapshot::shared")]
        code: Arc<Code>,
        /// Position in initialization order.
        order: u32,
        /// Whether code that reads it looks for what `binding` has bound.
        is_dynamic: bool,
    },
    Type(TypeId),
    /// The names of its methods, with their definitions.
    Protocol {
        methods: BTreeMap<String, DefId>,
    },
    /// A protocol's method. The first variable is the type that implements the protocol.
    Method {
        generic: Generic,
        /// What was written about each parameter and the result. Those without a mark are
        /// taken over.
        declared: Arc<[Declared]>,
        ret_modes: Modes,
        protocol: DefId,
    },
}

/// How a pattern names the case of an `Option` or `Result` that has a value.
pub(crate) const INSIDE: &str = "(inside)";

impl State {
    pub fn def(&self, id: DefId) -> &Def {
        &self.defs[id.0 as usize]
    }

    pub(crate) fn def_mut(&mut self, id: DefId) -> &mut Def {
        Arc::make_mut(&mut self.defs[id.0 as usize])
    }

    /// Everything that is defined, apart from namespaces of Abel that nothing requires.
    pub fn defs(&self) -> impl Iterator<Item = (DefId, &Def)> {
        let all = self.defs.iter().enumerate().map(|(i, def)| (DefId(i as u32), &**def));
        all.filter(|(_, def)| !def.is_asleep)
    }

    /// Hides namespaces until something requires them. `needs` has the interfaces that others
    /// use the types of.
    pub(crate) fn put_to_sleep(&mut self, needs: &BTreeMap<String, BTreeSet<String>>) {
        let names: Vec<_> = self.namespaces.keys().cloned().collect();
        for name in names.into_iter().filter(|name| always_visible(name).is_none()) {
            let namespace = self.namespaces.remove(&name).unwrap();
            let needs = namespace.aliases.values().chain(needs.get(&name).into_iter().flatten());
            let needs = needs.filter(|other| **other != name && always_visible(other).is_none());
            let needs = needs.cloned().collect();
            let ids = 0..self.defs.len();
            let own = ids.filter(|id| self.defs[*id].namespace == name);
            let defs: Vec<_> = own.map(|id| DefId(id as u32)).collect();
            defs.iter().for_each(|id| self.def_mut(*id).is_asleep = true);
            self.asleep.insert(name, Asleep { namespace, defs, needs }.into());
        }
    }

    /// Makes a namespace visible if it is asleep, with those that it needs. Returns the values
    /// that it defines, or `None` if there is no such namespace.
    pub(crate) fn wake(&mut self, name: &str) -> Option<Vec<DefId>> {
        let Asleep { namespace, defs, needs } = Arc::unwrap_or_clone(self.asleep.remove(name)?);
        let mut values: Vec<_> =
            needs.iter().filter_map(|name| self.wake(name)).flatten().collect();
        defs.into_iter().for_each(|id| self.def_mut(id).is_asleep = false);
        let own = namespace.defs.values().filter(|id| self.def(**id).class == Class::Value);
        values.extend(own.filter(|id| !self.def(**id).is_lazy()));
        self.namespaces.insert(name.to_owned(), namespace);
        Some(values)
    }

    pub fn is_function(&self, id: DefId) -> bool {
        self.def(id).class == Class::Function
    }

    /// The types that the program exports as resources, with their interfaces and names. A
    /// type that was replaced in a session isn't one.
    pub fn exported_types(&self) -> impl Iterator<Item = (TypeId, &(String, String))> {
        self.types.iter().enumerate().filter_map(|(index, ty)| {
            let id = TypeId(index as u32);
            let is_current = matches!(self.def(ty.def).kind, Some(DefKind::Type(now)) if now == id);
            Some((id, &**ty.exported.as_ref().filter(|_| is_current)?))
        })
    }

    /// Whether a type is that of a protocol's dynamic values.
    pub(crate) fn is_dynamic(&self, id: TypeId) -> bool {
        matches!(self.def(self.type_def(id).def).part, Some(Part::Dynamic(_)))
    }

    /// The protocol whose dynamic values have a type, and the function that makes them.
    pub(crate) fn dynamic(&self, ty: &Con) -> Option<(DefId, DefId)> {
        let Con::Named(named) = ty else { return None };
        let Some(Part::Dynamic(protocol)) = self.def(self.type_def(named.id).def).part else {
            return None;
        };
        match self.dynamics.get(&protocol) {
            Some(Dynamic::Type(_, maker)) => Some((protocol, *maker)),
            _ => None,
        }
    }

    /// Whether a type has dynamic values in it. Those in the fields of a record don't matter.
    pub(crate) fn has_dynamic(&self, ty: &Type) -> bool {
        let Type::Con(con, parts) = ty else { return false };
        self.dynamic(con).is_some() || parts.iter().any(|part| self.has_dynamic(part))
    }

    /// Whether a function makes dynamic values where they are expected.
    pub(crate) fn makes_dynamic(&self, id: DefId) -> bool {
        matches!(self.def(id).part, Some(Part::Maker(_)))
    }

    /// The protocol whose dynamic values a type has.
    pub fn dynamic_protocol(&self, ty: &Type) -> Option<&Def> {
        match self.def(self.type_def(ty.named()?.id).def).part {
            Some(Part::Dynamic(protocol)) => Some(self.def(protocol)),
            _ => None,
        }
    }

    /// Whether another definition is exported in its place, because its types have resources of
    /// the program.
    pub fn is_wrapped(&self, id: DefId) -> bool {
        self.def(id).is_wrapped
    }

    pub fn type_def(&self, id: TypeId) -> &TypeDef {
        &self.types[id.0 as usize]
    }

    /// The type that a definition currently stands for, applied to its own parameters.
    pub fn type_of_def(&self, id: DefId) -> Type {
        let Some(DefKind::Type(ty)) = self.def(id).kind else {
            panic!("`{}` isn't a type", self.def(id).name)
        };
        let name = self.def(id).name.clone();
        let params = (0..self.type_def(ty).params as u32).map(Type::Var);
        Type::new(Con::Named(Arc::new(Named { id: ty, name })), params)
    }

    /// Whether a type hasn't been replaced by redefining its name.
    pub fn is_current(&self, id: TypeId) -> bool {
        let def = self.type_def(id).def;
        matches!(self.def(def).kind, Some(DefKind::Type(current)) if current == id)
    }

    /// Writes a type, marking the parts that have been redefined since.
    pub fn show_type(&self, ty: &Type) -> String {
        let Type::Con(con, parts) = ty else { return ty.to_string() };
        let shown = con.show(&parts.iter().map(|part| self.show_type(part)).collect::<Vec<_>>());
        match con {
            Con::Named(named) if !self.is_current(named.id) => format!("old {shown}"),
            _ => shown,
        }
    }

    /// How a case of a type is written when it is constructed or matched.
    pub fn case_name(&self, con: &Con, case: usize) -> String {
        match con {
            Con::Named(named) => match &self.type_def(named.id).kind {
                TypeKind::Record(_) => format!("->{}", named.name),
                TypeKind::Variant(cases) => cases[case].name.clone(),
            },
            Con::Option => ["none", "some"][case].into(),
            Con::Result => ["ok", "err"][case].into(),
            Con::Tuple => "tuple".into(),
            Con::Atom => "atom".into(),
            Con::Weak => "weak".into(),
            _ => panic!("{con:?} has no cases"),
        }
    }

    /// How `ns` can write the constructor of a type's case, with a prefix if needed.
    pub fn constructor(&self, ns: &str, con: &Con, case: usize) -> String {
        let plain = self.case_name(con, case);
        let (Con::Named(named), Some(current)) = (con, self.namespaces.get(ns)) else {
            return plain;
        };
        let def = self.type_def(named.id).def;
        let home = &self.def(def).namespace;
        let is_visible = home == ns
            || current.refers.values().any(|id| *id == def) && !current.cases.contains_key(&plain)
            || (self.library_case(&plain) == Some((def, case))
                || self.library_record(&plain) == Some(def))
                && !current.cases.contains_key(&plain)
                && !current.defs.contains_key(&plain);
        if is_visible {
            return plain;
        }
        // A namespace made from WIT can have types of another, even with other names.
        let through = |(alias, target): (&String, &String)| {
            let target = &self.namespaces[target];
            let (name, _) = target.defs.iter().find(|(_, id)| **id == def)?;
            match &self.type_def(named.id).kind {
                TypeKind::Record(_) => Some(format!("{alias}/->{name}")),
                TypeKind::Variant(_) => {
                    let known = target.cases.get(&plain) == Some(&(def, case));
                    known.then(|| format!("{alias}/{plain}"))
                }
            }
        };
        let is_home = |(_, target): &(&String, &String)| *target == home;
        // Every namespace is an alias of itself too.
        let shortest = |name: &String| name.len();
        (current.aliases.iter().filter(is_home).filter_map(through).min_by_key(shortest))
            .or_else(|| current.aliases.iter().filter_map(through).min_by_key(shortest))
            .unwrap_or_else(|| format!("{home}/{plain}"))
    }

    /// Finds a case of a type by name.
    pub(crate) fn case_index(&self, con: &Con, name: &str) -> Option<usize> {
        let name = match con {
            Con::Option if name == INSIDE => "some",
            Con::Result if name == INSIDE => "ok",
            _ => name,
        };
        (0..self.case_count(con)).find(|i| self.case_name(con, *i) == name)
    }

    /// How a case of a record or variant is written with its fields, for messages.
    pub(crate) fn case_example(&self, ty: TypeId, case: usize, name: &str) -> String {
        let fields = match &self.type_def(ty).kind {
            TypeKind::Record(fields) => fields,
            TypeKind::Variant(cases) => &cases[case].fields,
        };
        let fields: String = fields.iter().map(|field| format!(" {}", field.name)).collect();
        format!("write it as in `({name}{fields})`")
    }

    pub(crate) fn case_count(&self, con: &Con) -> usize {
        match con {
            Con::Named(named) => match &self.type_def(named.id).kind {
                TypeKind::Record(_) => 1,
                TypeKind::Variant(cases) => cases.len(),
            },
            Con::Option | Con::Result => 2,
            Con::Tuple => 1,
            Con::Fn | Con::Array | Con::String | Con::Atom | Con::Weak | Con::Suspension(_) => 0,
        }
    }

    /// The type of the number that holds the flags of a type, if it is one of flags.
    pub fn flags(&self, ty: &Type) -> Option<Prim> {
        let def = self.type_def(ty.named()?.id);
        let TypeKind::Record(fields) = &def.kind else { return None };
        def.is_flags.then_some(match fields.len() {
            0..=8 => Prim::U8,
            9..=16 => Prim::U16,
            _ => Prim::U32,
        })
    }

    /// The fields of a record type.
    pub fn record(&self, ty: &Type) -> Option<Cow<'_, [Field]>> {
        match self.type_kind(ty)? {
            Cow::Borrowed(TypeKind::Record(fields)) => Some(Cow::Borrowed(fields)),
            Cow::Owned(TypeKind::Record(fields)) => Some(Cow::Owned(fields)),
            _ => None,
        }
    }

    /// The fields or cases of a record or variant type, with its arguments in place of
    /// its parameters.
    pub fn type_kind(&self, ty: &Type) -> Option<Cow<'_, TypeKind>> {
        let Type::Con(Con::Named(named), args) = ty else { return None };
        let kind = &self.type_def(named.id).kind;
        if args.is_empty() {
            return Some(Cow::Borrowed(kind));
        }
        let mut kind = kind.clone();
        match &mut kind {
            TypeKind::Record(fields) => {
                fields.iter_mut().for_each(|field| field.ty = field.ty.substitute(args));
            }
            TypeKind::Variant(cases) => {
                for field in cases.iter_mut().flat_map(|case| &mut case.fields) {
                    field.ty = field.ty.substitute(args);
                }
            }
        }
        Some(Cow::Owned(kind))
    }

    /// The definitions that a definition uses itself.
    pub fn dependencies(&self, id: DefId) -> impl Iterator<Item = DefId> {
        self.def(id).deps.iter().copied()
    }

    pub(crate) fn arity(&self, id: DefId) -> usize {
        self.def(id).param_spans.len()
    }

    /// The type of a function that has been compiled.
    pub fn signature(&self, id: DefId) -> &Signature {
        match &self.def(id).kind {
            Some(DefKind::Function { signature, .. }) => signature,
            Some(DefKind::Generic { generic, .. } | DefKind::Method { generic, .. }) => {
                &generic.signature
            }
            _ => panic!("`{}` isn't a compiled function", self.def(id).name),
        }
    }

    /// The type of a function that is specialized where it is used.
    pub(crate) fn generic(&self, id: DefId) -> Option<&Generic> {
        match &self.def(id).kind {
            Some(DefKind::Generic { generic, .. } | DefKind::Method { generic, .. }) => {
                Some(generic)
            }
            _ => None,
        }
    }

    /// The type of what a task keeps in `fiber::BOUND`.
    pub(crate) fn bound_type(&self) -> Type {
        crate::patch::bound_type(self.core_con("Bound"))
    }

    /// The number by which code finds what `binding` has bound a definition to. In a session, a
    /// task can still have what was bound before the definition got another type, so this
    /// depends on the type too.
    pub(crate) fn bound_key(&self, id: DefId) -> u64 {
        use std::hash::{DefaultHasher, Hash, Hasher};
        let mut hasher = DefaultHasher::new();
        self.value_type(id).hash(&mut hasher);
        u64::from(id.0) << 32 | hasher.finish() >> 32
    }

    pub(crate) fn value_type(&self, id: DefId) -> &Type {
        match &self.def(id).kind {
            Some(DefKind::Value { ty, .. }) => ty,
            _ => panic!("`{}` isn't a compiled value", self.def(id).name),
        }
    }

    /// A definition by its full name.
    pub fn find(&self, namespace: &str, name: &str) -> Option<DefId> {
        self.namespaces.get(namespace)?.defs.get(name).copied()
    }

    /// The full name of what stands in front of a slash in a namespace.
    pub fn alias(&self, namespace: &str, alias: &str) -> Option<&str> {
        self.namespaces.get(namespace)?.aliases.get(alias).map(String::as_str)
    }

    pub fn has_namespace(&self, name: &str) -> bool {
        self.namespaces.contains_key(name)
    }

    /// Finds the definition a symbol refers to from `ns`.
    pub(crate) fn lookup<'b>(
        &self,
        scope: impl Into<Scope<'b>>,
        symbol: &Symbol,
        span: Span,
    ) -> Result<Option<DefId>, Diagnostic> {
        let scope @ Scope { ns, .. } = scope.into();
        let current = &self.namespaces[ns];
        let name = &*symbol.name;
        let found = match symbol.namespace {
            None => current.defs.get(name).or(current.refers.get(name)).copied(),
            Some(_) => self.required(scope, symbol, span)?.defs.get(name).copied(),
        };
        if let Some(id) = found {
            self.note_def(span, name, id);
        }
        Ok(found)
    }

    /// Finds the type that a WIT interface has another name for.
    pub(crate) fn lookup_type_name<'b>(
        &self,
        scope: impl Into<Scope<'b>>,
        symbol: &Symbol,
        span: Span,
    ) -> Option<&Type> {
        symbol.namespace.as_ref()?;
        self.required(scope, symbol, span).ok()?.type_names.get(&*symbol.name)
    }

    /// Why a part of a WIT interface can't be used, if that is so.
    pub(crate) fn lookup_unsupported<'b>(
        &self,
        scope: impl Into<Scope<'b>>,
        symbol: &Symbol,
        span: Span,
    ) -> Option<&str> {
        symbol.namespace.as_ref()?;
        let namespace = self.required(scope, symbol, span).ok()?;
        namespace.unsupported.get(&*symbol.name).map(String::as_str)
    }

    /// Finds the variant case that a symbol refers to from `ns`. Referring to a variant
    /// makes its cases available too.
    pub(crate) fn lookup_case<'b>(
        &self,
        scope: impl Into<Scope<'b>>,
        symbol: &Symbol,
        span: Span,
    ) -> Result<Option<(DefId, usize)>, Diagnostic> {
        let scope @ Scope { ns, .. } = scope.into();
        let current = &self.namespaces[ns];
        let name = &*symbol.name;
        let note = |found: Option<(DefId, usize)>| {
            found.inspect(|(id, _)| self.note_case(span, name, *id))
        };
        if symbol.namespace.is_some() {
            return Ok(note(self.required(scope, symbol, span)?.cases.get(name).copied()));
        }
        let referred = || {
            current.refers.values().find_map(|id| {
                let home = &self.namespaces[&self.def(*id).namespace];
                home.cases.get(name).copied().filter(|(def, _)| def == id)
            })
        };
        Ok(note(current.cases.get(name).copied().or_else(referred)))
    }

    /// The namespace that a qualified symbol names.
    fn required<'b>(
        &self,
        scope: impl Into<Scope<'b>>,
        symbol: &Symbol,
        span: Span,
    ) -> Result<&Namespace, Diagnostic> {
        let name = self.full_namespace(scope, symbol, span)?;
        // What is built in has no definitions.
        let unknown = || Diagnostic::at(span, format!("unknown name `{symbol}`"), "");
        self.namespaces.get(name).ok_or_else(unknown)
    }

    /// Finds a namespace by its whole name among those that `ns` requires, directly or not.
    fn reached_namespace(&self, ns: &str, name: &str) -> Option<&str> {
        let (found, _) = self.namespaces.get_key_value(name)?;
        let (mut seen, mut open) = (BTreeSet::from([ns]), vec![ns]);
        while let Some(ns) = open.pop() {
            if ns == name {
                return Some(found);
            }
            let required = self.namespaces.get(ns).into_iter().flat_map(|n| n.aliases.values());
            open.extend(required.map(String::as_str).filter(|name| seen.insert(*name)));
        }
        None
    }

    /// The whole name of the namespace that a qualified symbol names.
    pub(crate) fn full_namespace<'a, 'b>(
        &'a self,
        scope: impl Into<Scope<'b>>,
        symbol: &Symbol,
        span: Span,
    ) -> Result<&'a str, Diagnostic> {
        let full = self.find_namespace(scope, symbol, span)?;
        self.watch.namespace(span, symbol, full);
        Ok(full)
    }

    fn find_namespace<'a, 'b>(
        &'a self,
        scope: impl Into<Scope<'b>>,
        symbol: &Symbol,
        span: Span,
    ) -> Result<&'a str, Diagnostic> {
        if let Some(bundled) = symbol.namespace.as_deref().and_then(always_visible) {
            return Ok(bundled);
        }
        let scope @ Scope { ns, .. } = scope.into();
        let current = &self.namespaces[ns];
        let prefix = symbol.namespace.as_deref().unwrap();
        // `^:main` and `^:http-handler` make code that uses these without requiring them.
        let known = self.namespaces.get_key_value(prefix).filter(|_| [CLI, HTTP].contains(&prefix));
        let known = known.map(|(name, _)| name.as_str());
        if scope.expanded
            && let Some(full) = self.reached_namespace(ns, prefix).or(known)
        {
            return match current.aliases.get(prefix) {
                Some(other) if other != full => {
                    let message = format!("`{prefix}` stands for two namespaces here");
                    Err(Diagnostic::at(span, message, "")
                        .note(format!("it is an alias of `{other}` in `{ns}`"))
                        .note(format!("a macro uses the namespace `{full}`; rename the alias")))
                }
                _ => Ok(full),
            };
        }
        let full = current.aliases.get(prefix).map_or(prefix, |s| s.as_str());
        let required = full == ns || current.aliases.values().any(|v| v == full);
        match self.namespaces.get_key_value(full).filter(|_| required) {
            Some((name, _)) => Ok(name),
            None => {
                let message = format!("unknown namespace `{prefix}`");
                let mut diagnostic = Diagnostic::at(span, message, "");
                if self.namespaces.contains_key(full) {
                    diagnostic = diagnostic.note(format!("add `[{full}]` to `:require` in `{ns}`"));
                }
                Err(diagnostic)
            }
        }
    }

    pub(crate) fn visible_names(&self, ns: &str, prefix: Option<&str>) -> Vec<String> {
        let current = &self.namespaces[ns];
        match prefix {
            None => {
                let names = current.defs.keys().chain(current.refers.keys());
                let names = names.chain(current.cases.keys()).cloned();
                names.chain(self.library_names()).collect()
            }
            Some(prefix) => {
                let full = current.aliases.get(prefix).map_or(prefix, |s| s.as_str());
                let defs = self.namespaces.get(full).into_iter().flat_map(|n| &n.defs);
                let is_seen = |(_, id): &(&String, &DefId)| !self.is_internal(**id, ns);
                defs.filter(is_seen).map(|(name, _)| name.clone()).collect()
            }
        }
    }
}
