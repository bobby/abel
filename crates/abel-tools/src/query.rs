//! What an analysis says about a place in the code.

use crate::text::{self, Node};
use crate::{Analysis, lint};
use abel_compiler::{Description, Suspends, Target, Uses};
use abel_session::{Project, Unsaved};
use abel_syntax::{FileId, Sources, Span, Symbol, read_one};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// What the name at a place stands for.
pub struct Name {
    pub span: Span,
    pub targets: BTreeSet<Target>,
}

fn symbol(text: &str) -> Option<Symbol> {
    let id = Sources::default().add("", text);
    let (form, rest) = read_one(id, text, 0).ok()??;
    let is_whole = rest == text.len() && form.meta.is_empty();
    form.symbol().filter(|_| is_whole).cloned()
}

impl Analysis {
    /// The name at an offset in a file, if the compiler knows it. Where it is bound or defined
    /// counts too.
    pub fn name_at(&self, file: FileId, offset: usize) -> Option<Name> {
        let offset = offset as u32;
        let is_at = |span: &Span| span.file == file && span.start <= offset && offset <= span.end;
        let found = self.uses.names.iter().filter(|(span, _)| is_at(span));
        let mut found: Vec<_> =
            found.map(|(span, targets)| Name { span: *span, targets: targets.clone() }).collect();
        let bound = self.uses.locals.keys().filter(|span| is_at(span));
        found.extend(
            bound.map(|span| Name { span: *span, targets: BTreeSet::from([Target::Local(*span)]) }),
        );
        for (id, def) in self.state.defs().filter(|(_, def)| def.is_written()) {
            if is_at(&def.span) && self.sources.snippet(def.span) == def.name {
                let (namespace, name) = (def.namespace.clone(), def.name.clone());
                let targets = BTreeSet::from([Target::Def { namespace, name }]);
                found.push(Name { span: def.span, targets });
            }
            for (case, span) in self.state.cases(id) {
                if is_at(&span) {
                    let (namespace, variant) = (def.namespace.clone(), def.name.clone());
                    let targets = BTreeSet::from([Target::Case { namespace, variant, name: case }]);
                    found.push(Name { span, targets });
                }
            }
        }
        // The cursor is in front of a name more often than behind one.
        found.sort_by_key(|name| (name.span.end == offset, name.span.end - name.span.start));
        let mut found = found.into_iter();
        let mut first = found.next()?;
        first.targets.extend(found.filter(|name| name.span == first.span).flat_map(|n| n.targets));
        // A prefix matters only if the cursor is in it.
        if first.targets.len() > 1 && !self.is_in_prefix(first.span, offset) {
            first.targets.retain(|target| !matches!(target, Target::Namespace(_)));
        } else if self.is_in_prefix(first.span, offset) {
            first.targets.retain(|target| matches!(target, Target::Namespace(_)));
        }
        Some(first)
    }

    fn is_in_prefix(&self, span: Span, offset: u32) -> bool {
        let text = self.sources.snippet(span);
        text.find('/').is_some_and(|at| at > 0 && offset <= span.start + at as u32)
    }

    /// Where something is defined or bound.
    pub fn place(&self, target: &Target) -> Option<Span> {
        match target {
            Target::Local(span) => Some(*span),
            Target::Def { namespace, name } => {
                Some(self.state.def(self.state.find(namespace, name)?).span)
            }
            Target::Case { namespace, variant, name } => {
                let id = self.state.find(namespace, variant)?;
                self.state
                    .cases(id)
                    .into_iter()
                    .find(|(case, _)| case == name)
                    .map(|(_, span)| span)
            }
            Target::Namespace(name) => {
                let end = format!("{}.abel", name.replace('.', "/"));
                let is_it = |file: &FileId| Path::new(self.sources.name(*file)).ends_with(&end);
                let file = self.sources.files().filter(is_it).last()?;
                Some(Span { file, start: 0, end: 0 })
            }
        }
    }

    /// Everywhere that something is named, without what macros made of it.
    pub fn places(&self, target: &Target, with_definition: bool) -> BTreeSet<Span> {
        let uses = self.uses.names.iter().filter(|(_, targets)| targets.contains(target));
        let mut all: BTreeSet<_> = uses.map(|(span, _)| *span).collect();
        if let Some(place) = self.place(target).filter(|_| !matches!(target, Target::Namespace(_)))
        {
            match with_definition {
                true => all.insert(place),
                false => all.remove(&place),
            };
        }
        all
    }

    pub fn describe(&self, target: &Target) -> Option<Description> {
        match target {
            Target::Def { namespace, name } | Target::Case { namespace, name, .. } => {
                self.state.describe(namespace, &Symbol::plain(name))
            }
            Target::Local(_) | Target::Namespace(_) => None,
        }
    }

    /// What to show about a target: a line of code, and what is documented.
    pub fn explain(&self, target: &Target) -> Option<(String, String)> {
        match target {
            Target::Local(span) => {
                let local = self.uses.locals.get(span)?;
                let ty = local.ty.as_deref().unwrap_or("_");
                Some((format!("{} : {ty}", local.name), String::new()))
            }
            Target::Namespace(name) => Some((format!("(ns {name})"), String::new())),
            _ => self.describe(target).map(|found| explain(&found)),
        }
    }

    /// How a function is called, with the place of each parameter in that text.
    pub fn signature(&self, target: &Target) -> Option<(String, Vec<(usize, usize)>)> {
        let (namespace, name, case) = match target {
            Target::Def { namespace, name } => (namespace, name, None),
            Target::Case { namespace, variant, name } => (namespace, variant, Some(name)),
            _ => return None,
        };
        let id = self.state.find(namespace, name)?;
        let def = self.state.def(id);
        let whole = self.sources.snippet(def.whole());
        let root = Node::read(whole);
        let mut node = root.items.first()?;
        if let Some(case) = case {
            node = node.items.iter().find(|item| item.head() == Some(case))?;
        }
        let params = node.items.iter().find(|item| item.open == "[")?;
        let types = match def.is_macro() || case.is_some() || !self.state.is_function(id) {
            true => &[][..],
            false => &self.state.signature(id).params,
        };
        let shown = match (case, self.state.is_function(id) || def.is_macro()) {
            (Some(case), _) => case.clone(),
            (None, true) => name.clone(),
            (None, false) => format!("->{name}"),
        };
        let mut text = format!("({shown}");
        let mut places = Vec::new();
        for (i, param) in params.items.iter().enumerate() {
            text.push(' ');
            let start = text.len();
            match types.get(i).filter(|_| param.meta.is_empty()) {
                Some(ty) => {
                    let name = &whole[param.range.clone()];
                    text += &format!("^{} {name}", self.state.show_type(ty));
                }
                None => {
                    let from = param.meta.first().map_or(param.range.start, |m| m.range.start - 1);
                    text += &whole[from..param.range.end];
                }
            }
            places.push((start, text.len()));
        }
        text.push(')');
        Some((text, places))
    }
}

pub fn explain(found: &Description) -> (String, String) {
    let name = match &found.namespace[..] {
        "abel.core" => found.name.clone(),
        namespace => format!("{namespace}/{}", found.name),
    };
    let line = match (&found.ty, found.kind) {
        (Some(ty), "case") => format!("{name} : case of {ty}"),
        (Some(ty), _) => format!("{name} : {ty}"),
        (None, kind) => format!("{name} : {kind}"),
    };
    let mut docs = found.docs.as_deref().unwrap_or("").to_owned();
    let waits = match found.suspends {
        Some(Suspends::May) => "It can wait.",
        Some(Suspends::Depends) => "It can wait if what it is given can.",
        _ => "",
    };
    if !docs.is_empty() && !waits.is_empty() {
        docs += "\n\n";
    }
    (line, docs + waits)
}

/// Why nothing can be renamed for now.
pub const HAS_ERRORS: &str = "fix the errors first: what has one may use this name too";

/// The edits of a renaming, by file.
pub type Edits = BTreeMap<PathBuf, Vec<(Span, String)>>;

/// The part of a name that is renamed: not its prefix, and not the arrow of a constructor.
pub fn core(sources: &Sources, span: Span, old: &str) -> Option<Span> {
    sources
        .snippet(span)
        .ends_with(old)
        .then(|| Span { start: span.end - old.len() as u32, ..span })
}

/// What can be renamed, with its current name, or why it can't be.
pub fn renamable(analysis: &Analysis, name: &Name) -> Result<(Target, String), String> {
    let mut targets = name.targets.iter().filter(|target| !matches!(target, Target::Namespace(_)));
    let (Some(target), None) = (targets.next(), targets.next()) else {
        return Err("this name can't be renamed".into());
    };
    let old = match target {
        Target::Def { name, .. } | Target::Case { name, .. } => name.clone(),
        Target::Local(span) => analysis.sources.snippet(*span).to_owned(),
        Target::Namespace(_) => unreachable!(),
    };
    let place = analysis.place(target).ok_or("it isn't known where this is defined")?;
    let is_own = analysis.path(place.file).is_some_and(|path| analysis.own.contains(path));
    if !is_own {
        return Err(format!("`{old}` isn't defined in this project"));
    }
    if core(&analysis.sources, place, &old).is_none() {
        return Err(format!("a macro makes `{old}`, so it can't be renamed"));
    }
    if let Target::Def { namespace, name } = target {
        let def = analysis.state.find(namespace, name).map(|id| analysis.state.def(id));
        if def.is_some_and(|def| def.export.as_ref().is_some_and(|export| export.path.is_none())) {
            return Err(format!("`{old}` is exported, so others use it by this name"));
        }
    }
    Ok((target.clone(), old))
}

/// Renames something in the whole project, or says why that can't be done. The project is
/// checked again with the new name, and everything must mean the same as before.
pub fn rename(
    analysis: &Analysis,
    name: &Name,
    new: &str,
    unsaved: &Unsaved,
    check: impl FnOnce(&Unsaved) -> Result<Analysis, String>,
) -> Result<Edits, String> {
    if analysis.has_errors() {
        return Err(HAS_ERRORS.into());
    }
    let (target, old) = renamable(analysis, name)?;
    if symbol(new).is_none_or(|symbol| symbol.namespace.is_some() || *symbol.name != *new) {
        return Err(format!("`{new}` isn't a name"));
    }
    let mut edits = Edits::new();
    for span in analysis.places(&target, true) {
        let place = core(&analysis.sources, span, &old);
        let place = place.ok_or("a macro makes one of the uses, so this can't be renamed")?;
        let path = analysis.path(place.file).ok_or("Abel's library uses this")?;
        if !analysis.own.contains(path) {
            return Err(format!("{} uses this too", path.display()));
        }
        edits.entry(path.to_owned()).or_default().push((place, new.to_owned()));
    }
    let mut texts: HashMap<PathBuf, Arc<str>> = (**unsaved).clone();
    for (path, all) in &edits {
        let mut text = analysis.sources.text(analysis.files[path]).to_string();
        for (span, new) in all.iter().rev() {
            text.replace_range(span.start as usize..span.end as usize, new);
        }
        texts.insert(path.clone(), text.into());
    }
    let after = check(&Arc::new(texts))?;
    if let Some(error) = after.diagnostics.iter().find(|diagnostic| !diagnostic.is_warning) {
        let place = error.labels.first().map(|label| after.sources.location(label.span));
        let place = place.map(|place| format!(" ({place})")).unwrap_or_default();
        return Err(format!("`{new}` can't be used here: {}{place}", error.message));
    }
    let before = Meaning::of(analysis, |file, offset| {
        let all = analysis.path(file).and_then(|path| edits.get(path));
        let before = all.into_iter().flatten().filter(|(span, _)| span.end <= offset);
        offset + before.map(|_| new.len() as u32).sum::<u32>()
            - all.into_iter().flatten().filter(|(span, _)| span.end <= offset).count() as u32
                * old.len() as u32
    });
    let same = |found: &Target| renamed(found, &target, new);
    if before.map(same) != Meaning::of(&after, |_, offset| offset) {
        return Err(format!("with `{new}`, some code would mean something else"));
    }
    Ok(edits)
}

/// The same target after a definition or case got another name.
fn renamed(found: &Target, target: &Target, new: &str) -> Target {
    match (found, target) {
        (Target::Def { namespace, .. }, target) if found == target => {
            Target::Def { namespace: namespace.clone(), name: new.to_owned() }
        }
        (Target::Case { namespace, variant, .. }, target) if found == target => Target::Case {
            namespace: namespace.clone(),
            variant: variant.clone(),
            name: new.to_owned(),
        },
        // The cases of a variant that got another name.
        (Target::Case { namespace, variant, name }, Target::Def { namespace: n, name: m })
            if namespace == n && variant == m =>
        {
            Target::Case {
                namespace: namespace.clone(),
                variant: new.to_owned(),
                name: name.clone(),
            }
        }
        _ => found.clone(),
    }
}

/// Where something is, whatever the numbers of files are.
type Place = (String, u32, u32);

/// What all names in the code stand for.
#[derive(PartialEq)]
struct Meaning(BTreeMap<Place, BTreeSet<(Option<Place>, Target)>>);

impl Meaning {
    /// `shift` says where an offset is in the text that this is compared with.
    fn of(analysis: &Analysis, shift: impl Fn(FileId, u32) -> u32) -> Self {
        let place = |span: Span| {
            let name = analysis.sources.name(span.file).to_owned();
            (name, shift(span.file, span.start), shift(span.file, span.end))
        };
        let nowhere = analysis.sources.files().next().expect("the library has files");
        let nowhere = Target::Local(Span { file: nowhere, start: 0, end: 0 });
        let Uses { names, hidden, .. } = &analysis.uses;
        let mut all = BTreeMap::<_, BTreeSet<_>>::new();
        for (span, targets) in names.iter().chain(hidden) {
            all.entry(place(*span)).or_default().extend(targets.iter().map(
                |target| match target {
                    Target::Local(span) => (Some(place(*span)), nowhere.clone()),
                    target => (None, target.clone()),
                },
            ));
        }
        Self(all)
    }

    fn map(self, change: impl Fn(&Target) -> Target) -> Self {
        let each = |(place, targets): (_, BTreeSet<(_, Target)>)| {
            (place, targets.into_iter().map(|(local, target)| (local, change(&target))).collect())
        };
        Self(self.0.into_iter().map(each).collect())
    }
}

/// A name that can be written at a place.
pub struct Completion {
    pub text: String,
    pub kind: &'static str,
    pub detail: String,
    pub docs: String,
}

/// Names that can complete the one that ends at an offset, with where that starts. `known` is an
/// analysis of the file when it had no errors, which may be older than the text.
pub fn complete(
    known: &Analysis,
    text: &str,
    offset: usize,
    root: Option<&Path>,
) -> (usize, Vec<Completion>) {
    let start = text::word(text, offset).map_or(offset, |range| range.start);
    let prefix = &text[start..offset];
    let node = Node::read(text);
    let namespace = text::namespace(&node);
    let around = node.around(offset);
    let simple = |text: &str, kind| Completion {
        text: text.to_owned(),
        kind,
        detail: kind.to_owned(),
        docs: String::new(),
    };
    if around.get(1).is_some_and(|form| form.head() == Some("ns")) {
        let mut all: Vec<String> = abel_compiler::bundled_namespaces().map(str::to_owned).collect();
        let files = root.and_then(|root| Project::files(root, false).ok()).unwrap_or_default();
        all.extend(files.iter().filter_map(|path| file_namespace(known, path)));
        all.retain(|name| name.starts_with(prefix) && name != namespace);
        all.sort();
        return (start, all.iter().map(|name| simple(name, "namespace")).collect());
    }
    if prefix.starts_with(':') {
        let fields: BTreeSet<_> =
            known.state.field_names().map(|name| format!(":{name}")).collect();
        let fields = fields.iter().filter(|name| name.starts_with(prefix));
        return (start, fields.map(|name| simple(name, "field")).collect());
    }
    let locals = text::locals(&node, offset);
    let mut all: Vec<_> = (locals.iter().filter(|name| name.starts_with(prefix)))
        .map(|name| simple(name, "local"))
        .collect();
    for (name, found) in known.state.complete(namespace, prefix) {
        if !locals.contains(&&*name) {
            let (detail, docs) = explain(&found);
            all.push(Completion { text: name, kind: found.kind, detail, docs });
        }
    }
    (start, all)
}

fn file_namespace(known: &Analysis, path: &Path) -> Option<String> {
    let text = known.sources.text(*known.files.get(path)?);
    let root = Node::read(&text);
    let name = text::namespace(&root);
    (name != "user").then(|| name.to_owned())
}

/// The call around a place: the name of what is called, and which argument the place is in.
pub fn call<'a>(
    root: &Node<'a>,
    offset: usize,
) -> Option<(&'a str, std::ops::Range<usize>, usize)> {
    let around = root.around(offset);
    let list = around.iter().rev().find(|node| node.head().is_some())?;
    let first = &list.items[0];
    // The name itself isn't an argument.
    if offset <= first.range.end {
        return None;
    }
    let index = list.items[1..].iter().filter(|item| item.range.end < offset).count();
    Some((first.text, first.range.clone(), index))
}

/// What a name in the text stands for if the compiler never got to it: what it meant when the
/// file had no errors.
pub fn guess(known: &Analysis, text: &str, offset: usize) -> Option<Description> {
    let range = text::word(text, offset)?;
    let symbol = symbol(&text[range])?;
    known.state.describe(text::namespace(&Node::read(text)), &symbol)
}

/// How often `recover` leaves something out. What needs it has errors then.
const MAX_ROUNDS: usize = 3;

/// Checks code again without the definitions that have errors, so that more is known about the
/// rest. Everything stays in its place.
pub fn recover(
    found: &Analysis,
    unsaved: &Unsaved,
    check: impl Fn(&Unsaved) -> Result<Analysis, String>,
) -> Option<Analysis> {
    let mut texts: HashMap<PathBuf, Arc<str>> = (**unsaved).clone();
    let mut last = None;
    for _ in 0..MAX_ROUNDS {
        let now = last.as_ref().unwrap_or(found);
        let errors = now.diagnostics.iter().filter(|diagnostic| !diagnostic.is_warning);
        let places: Vec<_> = errors.filter_map(|error| Some(error.labels.first()?.span)).collect();
        let mut is_changed = false;
        for place in places {
            let Some(path) = now.path(place.file) else { continue };
            let text = now.sources.text(place.file);
            let current = texts.get(path).cloned().unwrap_or_else(|| text.to_string().into());
            let range = text::section(&text, place.start as usize);
            let section = &current[range.clone()];
            if section.starts_with("(ns") || section.trim().is_empty() {
                continue;
            }
            let blank = section.bytes().map(|byte| if byte == b'\n' { '\n' } else { ' ' });
            let blank: String = blank.collect();
            let new = [&current[..range.start], &blank, &current[range.end..]].concat();
            texts.insert(path.to_owned(), new.into());
            is_changed = true;
        }
        if !is_changed {
            break;
        }
        last = Some(check(&Arc::new(texts.clone())).ok()?);
    }
    last
}

/// The findings of the linter in all files without errors.
pub fn findings(analysis: &Analysis) -> Vec<lint::Finding> {
    let used = lint::Used::new(analysis);
    let own = analysis.good().into_iter().filter(|(path, _)| analysis.own.contains(*path));
    own.flat_map(|(_, file)| lint::lint_file(analysis, &used, file)).collect()
}
