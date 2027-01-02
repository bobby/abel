use crate::journal::Bytes;
use crate::packed::{Packed, Tree};
use crate::{Host, MacroHost, Session};
use abel_compiler::{Compiler, Loader};
use abel_syntax::{Diagnostic, Form, Kind, Sources, Span, read_all, read_one};
use abel_wit::Packages;
use std::collections::{HashMap, HashSet, VecDeque};
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;

pub const FILE: &str = "abel.edn";

/// A directory with an `abel.edn` file:
///
/// ```clojure
/// {:paths ["src"]              ; where namespaces are found
///  :test-paths ["test"]        ; where those are that only tests and sessions can use
///  :deps ["../pricing"]        ; other projects whose namespaces it uses
///  :wit ["wit"]                ; WIT packages, as files or directories
///  :world "demo:math/math"     ; the world to build
///  :components ["shop.wasm"]}  ; what implements its imports
/// ```
#[derive(Clone)]
pub struct Project {
    pub root: PathBuf,
    paths: Vec<PathBuf>,
    test_paths: Vec<PathBuf>,
    /// The projects that it depends on, and those that they do. The nearest are first.
    dependencies: Vec<Dependency>,
    /// Whether namespaces can also come from the test paths.
    pub finds_tests: bool,
    pub packages: Packages,
    /// Their names and contents.
    components: Vec<(String, Vec<u8>)>,
    /// Where the packages are from, and the world that was chosen.
    wit: Vec<PathBuf>,
    other_wit: Vec<(String, Vec<PathBuf>)>,
    world: Option<String>,
    /// What editors have that isn't saved.
    pub unsaved: Unsaved,
}

/// The text of files that replaces what is on disk.
pub type Unsaved = Arc<HashMap<PathBuf, Arc<str>>>;

fn read(path: &Path, unsaved: &Unsaved) -> std::io::Result<String> {
    match unsaved.get(path) {
        Some(text) => Ok(text.to_string()),
        None => std::fs::read_to_string(path),
    }
}

/// Another project, without what only matters when that is built itself.
#[derive(Clone)]
struct Dependency {
    name: String,
    paths: Vec<PathBuf>,
}

/// What a project file says.
#[derive(Default)]
struct Settings {
    paths: Option<Vec<PathBuf>>,
    test_paths: Option<Vec<PathBuf>>,
    wit: Vec<PathBuf>,
    components: Vec<PathBuf>,
    world: Option<(String, Span)>,
    /// Their directories.
    dependencies: Vec<PathBuf>,
}

impl Settings {
    /// Reads the project file in a directory. If `exist`, everything that it names must.
    fn read(root: &Path, sources: &mut Sources, exist: bool) -> Result<Self, Diagnostic> {
        let path = root.join(FILE);
        let text = std::fs::read_to_string(&path)
            .map_err(|e| Diagnostic::new(format!("{}: {e}", path.display())))?;
        let file = sources.add(tidy(&path).display().to_string(), &*text);
        let forms = read_all(file, &text).map_err(|e| e.diagnostic)?;
        let [Form { kind: Kind::Map(entries), .. }] = &forms[..] else {
            return Err(Diagnostic::new(format!("{} must contain one map", path.display())));
        };
        let paths = |form: &Form| -> Result<Vec<PathBuf>, Diagnostic> {
            let Kind::Vector(items) = &form.kind else {
                return Err(Diagnostic::at(form.span, "expected a vector of strings", ""));
            };
            let path = |item: &Form| match &item.kind {
                Kind::String(path) if !exist || root.join(&**path).exists() => {
                    Ok(root.join(&**path))
                }
                Kind::String(path) => {
                    Err(Diagnostic::at(item.span, format!("`{path}` doesn't exist"), ""))
                }
                _ => Err(Diagnostic::at(item.span, "expected a string", "")),
            };
            items.iter().map(path).collect()
        };
        let mut settings = Self::default();
        for entry in entries.chunks(2) {
            let (key, value) = (&entry[0], &entry[1]);
            match key.to_string().as_str() {
                ":paths" => settings.paths = Some(paths(value)?),
                ":test-paths" => settings.test_paths = Some(paths(value)?),
                ":wit" => settings.wit = paths(value)?,
                ":components" => settings.components = paths(value)?,
                ":deps" => {
                    settings.dependencies = paths(value)?;
                    let Kind::Vector(items) = &value.kind else { unreachable!() };
                    for (path, item) in settings.dependencies.iter().zip(items) {
                        if exist && !path.join(FILE).is_file() {
                            let message = format!("{item} isn't a project");
                            let note = format!(
                                "a project is a directory with `{FILE}`; WIT packages belong in \
                                 `:wit` and components in `:components`"
                            );
                            return Err(Diagnostic::at(item.span, message, "").note(note));
                        }
                    }
                }
                ":world" => match &value.kind {
                    Kind::String(name) => settings.world = Some((name.to_string(), value.span)),
                    _ => return Err(Diagnostic::at(value.span, "expected a string", "")),
                },
                _ => {
                    return Err(Diagnostic::at(key.span, format!("unknown setting `{key}`"), "")
                        .note(
                            "the settings are `:paths`, `:test-paths`, `:deps`, `:wit`, `:world` \
                             and `:components`",
                        ));
                }
            }
        }
        Ok(settings)
    }

    /// Not every project has source or tests.
    fn source_paths(&self, root: &Path) -> Vec<PathBuf> {
        self.paths.clone().unwrap_or_else(|| vec![root.join("src")])
    }
}

/// A path without needless steps, such as `../b` for `../a/../b`. It is only for messages.
pub fn tidy(path: &Path) -> PathBuf {
    let mut tidy = PathBuf::new();
    for part in path.components() {
        match (part, tidy.components().next_back()) {
            (Component::ParentDir, Some(Component::Normal(_))) => {
                tidy.pop();
            }
            (Component::CurDir, _) => {}
            _ => tidy.push(part),
        }
    }
    tidy
}

/// The same relative to a project.
fn shown(root: &Path, path: &Path) -> String {
    tidy(path.strip_prefix(root).unwrap_or(path)).display().to_string()
}

impl Project {
    /// Finds the project that contains `directory`.
    pub fn find(directory: &Path) -> Option<PathBuf> {
        directory.ancestors().find(|d| d.join(FILE).is_file()).map(Path::to_owned)
    }

    /// Reads a project file, and those of the projects that it needs. Errors are ready to print.
    pub fn open(root: &Path, color: bool) -> Result<Self, String> {
        let mut sources = Sources::default();
        Self::read(root, &mut sources).map_err(|d| d.render(&sources, color))
    }

    /// The same, with the error and the files that it is about.
    pub fn read(root: &Path, sources: &mut Sources) -> Result<Self, Diagnostic> {
        let own = Settings::read(root, sources, true)?;
        if let ([], Some((_, span))) = (&own.wit[..], &own.world) {
            let message = "`:world` needs `:wit`, which names WIT packages";
            return Err(Diagnostic::at(*span, message, ""));
        }
        let real = |path: &Path| path.canonicalize().unwrap_or_else(|_| path.to_owned());
        // Several can need the same one, and it can need them.
        let mut seen = HashSet::from([real(root)]);
        let mut waiting: VecDeque<_> = own.dependencies.iter().cloned().collect();
        let (mut dependencies, mut wit) = (Vec::new(), Vec::new());
        let mut component_paths = own.components.clone();
        while let Some(path) = waiting.pop_front() {
            if !seen.insert(real(&path)) {
                continue;
            }
            let settings = Settings::read(&path, sources, true)?;
            let name = shown(root, &path);
            let mut paths = settings.source_paths(&path);
            paths.retain(|path| path.is_dir());
            wit.push((name.clone(), settings.wit));
            component_paths.extend(settings.components);
            waiting.extend(settings.dependencies);
            dependencies.push(Dependency { name, paths });
        }
        let mut components = Vec::new();
        for path in component_paths.iter().filter(|path| seen.insert(real(path))) {
            let name = shown(root, path);
            let bytes = std::fs::read(path).map_err(|e| Diagnostic::new(format!("{name}: {e}")))?;
            components.push((name, bytes));
        }
        let name = own.world.as_ref().map(|(name, _)| &**name);
        let packages =
            Packages::load(&own.wit, &wit, &components, name).map_err(|e| match own.world {
                Some((_, span)) if wit.is_empty() => Diagnostic::at(span, e, ""),
                _ => Diagnostic::new(e),
            })?;
        let test_paths = own.test_paths.clone().unwrap_or_else(|| {
            vec![root.join("test")].into_iter().filter(|p| p.is_dir()).collect()
        });
        let project = Self {
            paths: own.source_paths(root),
            root: root.to_owned(),
            test_paths,
            dependencies,
            finds_tests: false,
            packages,
            components,
            wit: own.wit.clone(),
            other_wit: wit,
            world: own.world.map(|(name, _)| name),
            unsaved: Unsaved::default(),
        };
        project.check_namespaces().map_err(Diagnostic::new)?;
        Ok(project)
    }

    /// A namespace can only come from one project.
    fn check_namespaces(&self) -> Result<(), String> {
        let own: Vec<_> = self.paths.iter().chain(&self.test_paths).cloned().collect();
        let own = own.into_iter().filter(|path| path.is_dir()).collect::<Vec<_>>();
        let all =
            (self.dependencies.iter()).map(|found| (format!("`{}`", found.name), &found.paths));
        let mut known: HashMap<String, String> = HashMap::new();
        for (project, paths) in [("this project".to_owned(), &own)].into_iter().chain(all) {
            for namespace in Self::find_namespaces(paths)? {
                if let Some(first) = known.get(&namespace) {
                    return Err(format!("{first} and {project} both have `{namespace}`"));
                }
                known.insert(namespace, project.clone());
            }
        }
        Ok(())
    }

    /// Joins the program with those of its components that implement its imports, and theirs.
    /// Returns their names as well.
    pub fn compose(&self, program: &[u8]) -> wasmtime::Result<(Vec<u8>, Vec<&str>)> {
        let (bytes, used) = crate::join::compose(&self.components, program)?;
        Ok((bytes, used.into_iter().map(|index| &*self.components[index].0).collect()))
    }

    pub fn compiler(&self) -> wasmtime::Result<Compiler> {
        let mut compiler = Compiler::new(Box::new(self.clone()), Box::new(self.packages.clone()));
        compiler.macros = Box::new(MacroHost::new()?);
        Ok(compiler)
    }

    pub fn session(&self) -> wasmtime::Result<Session> {
        let mut session = Session::new(Box::new(self.clone()), self.packages.clone())?;
        self.provide(session.host())?;
        Ok(session)
    }

    /// Adds the project's components to those that can be imported.
    pub fn provide(&self, host: &mut Host) -> wasmtime::Result<()> {
        for (name, bytes) in &self.components {
            host.add(name, bytes).map_err(|e| e.context(name.clone()))?;
        }
        Ok(())
    }

    /// What a session needs of it besides the text of namespaces.
    pub fn pack(&self) -> std::io::Result<Packed> {
        let trees = |paths: &[PathBuf]| -> std::io::Result<Vec<Tree>> {
            paths.iter().map(|path| Tree::read(path)).collect()
        };
        let own = self.paths.iter().chain(&self.test_paths).map(|path| (path, false));
        let others = self.dependencies.iter().flat_map(|found| &found.paths);
        let paths = own.chain(others.map(|path| (path, true)));
        let other_wit = self.other_wit.iter();
        let components = self.components.iter();
        Ok(Packed {
            paths: paths.map(|(path, is_other)| (shown(&self.root, path), is_other)).collect(),
            wit: trees(&self.wit)?,
            other_wit: other_wit
                .map(|(name, paths)| Ok((name.clone(), trees(paths)?)))
                .collect::<std::io::Result<_>>()?,
            components: components
                .map(|(name, bytes)| (name.clone(), Bytes(bytes.clone())))
                .collect(),
            world: self.world.clone(),
        })
    }

    /// Every namespace that the source paths contain, in a fixed order.
    pub fn namespaces(&self) -> Result<Vec<String>, String> {
        Self::find_namespaces(&self.paths)
    }

    /// The same for the test paths.
    pub fn test_namespaces(&self) -> Result<Vec<String>, String> {
        let (all, tests) = (self.namespaces()?, Self::find_namespaces(&self.test_paths)?);
        match tests.iter().find(|name| all.contains(name)) {
            Some(name) => {
                Err(format!("the source and test paths both have the namespace `{name}`"))
            }
            None => Ok(tests),
        }
    }

    /// The own source files of the project in a directory, with those of its tests. What else it
    /// needs doesn't have to be there. Errors are ready to print.
    pub fn files(root: &Path, color: bool) -> Result<Vec<PathBuf>, String> {
        let mut sources = Sources::default();
        let settings =
            Settings::read(root, &mut sources, false).map_err(|d| d.render(&sources, color))?;
        let mut paths = settings.source_paths(root);
        paths.extend(settings.test_paths.unwrap_or_else(|| vec![root.join("test")]));
        let mut files = Vec::new();
        for path in paths.iter().filter(|path| path.is_dir()) {
            for namespace in Self::find_namespaces(std::slice::from_ref(path))? {
                files.push(path.join(format!("{}.abel", namespace.replace('.', "/"))));
            }
        }
        Ok(files)
    }

    fn find_namespaces(paths: &[PathBuf]) -> Result<Vec<String>, String> {
        fn visit(directory: &Path, prefix: &str, found: &mut Vec<String>) -> std::io::Result<()> {
            for entry in directory.read_dir()? {
                let path = entry?.path();
                let Some(stem) = path.file_stem().and_then(|s| s.to_str()) else { continue };
                if path.is_dir() {
                    visit(&path, &format!("{prefix}{stem}."), found)?;
                } else if path.extension().is_some_and(|e| e == "abel") {
                    found.push(format!("{prefix}{stem}"));
                }
            }
            Ok(())
        }
        let mut found = Vec::new();
        for path in paths {
            visit(path, "", &mut found).map_err(|e| format!("{}: {e}", path.display()))?;
        }
        found.sort();
        found.dedup();
        Ok(found)
    }
}

impl Project {
    /// Where a namespace is, and whether that is in another project.
    fn locate(&self, namespace: &str) -> Option<(PathBuf, bool)> {
        let relative = format!("{}.abel", namespace.replace('.', "/"));
        let tests = self.test_paths.iter().filter(|_| self.finds_tests);
        let own = self.paths.iter().chain(tests).map(|path| (path, false));
        let others = self.dependencies.iter().flat_map(|found| &found.paths);
        let all = own.chain(others.map(|path| (path, true)));
        let mut files = all.map(|(path, is_other)| (path.join(&relative), is_other));
        files.find(|(path, _)| path.is_file())
    }
}

impl Loader for Project {
    fn load(&self, namespace: &str) -> Result<Option<(String, String)>, String> {
        let Some((path, _)) = self.locate(namespace) else { return Ok(None) };
        let name = shown(&self.root, &path);
        match read(&path, &self.unsaved) {
            Ok(text) => Ok(Some((name, text))),
            Err(e) => Err(format!("{name}: {e}")),
        }
    }

    fn is_dependency(&self, namespace: &str) -> bool {
        self.locate(namespace).is_some_and(|(_, is_other)| is_other)
    }
}

/// Finds namespaces next to a source file that isn't in a project.
pub struct Directory {
    root: PathBuf,
    pub unsaved: Unsaved,
}

impl Directory {
    /// The directory that a file's namespace is relative to: `src` for `src/a/b.abel` if it
    /// defines `a.b`.
    pub fn around(file: &Path, text: &str) -> Self {
        let id = Sources::default().add("", text);
        let first = read_one(id, text, 0).ok().flatten().map(|(form, _)| form);
        let namespace = first.and_then(|form| match &form.kind {
            Kind::List(items) if items.first()?.name() == Some("ns") => {
                Some(items.get(1)?.name()?.to_owned())
            }
            _ => None,
        });
        let depth = namespace.map_or(1, |ns| ns.split('.').count());
        let root = file.ancestors().nth(depth).unwrap_or(Path::new("")).to_owned();
        Self { root, unsaved: Unsaved::default() }
    }
}

impl Loader for Directory {
    fn load(&self, namespace: &str) -> Result<Option<(String, String)>, String> {
        let path = self.root.join(namespace.replace('.', "/")).with_extension("abel");
        match read(&path, &self.unsaved) {
            Ok(text) => Ok(Some((path.display().to_string(), text))),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(format!("{}: {e}", path.display())),
        }
    }
}
