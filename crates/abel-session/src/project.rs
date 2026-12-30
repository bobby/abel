use crate::{Host, MacroHost, Session};
use abel_compiler::{Compiler, Loader};
use abel_syntax::{Diagnostic, Form, Kind, Sources, read_all};
use abel_wit::Packages;
use std::path::{Path, PathBuf};

pub const FILE: &str = "abel.edn";

/// A directory with an `abel.edn` file:
///
/// ```clojure
/// {:paths ["src"]              ; where namespaces are found
///  :test-paths ["test"]        ; where those are that only tests and sessions can use
///  :wit ["wit"]                ; WIT packages, as files or directories
///  :world "demo:math/math"     ; the world to build
///  :components ["shop.wasm"]}  ; what implements its imports when it runs here
/// ```
#[derive(Clone)]
pub struct Project {
    pub root: PathBuf,
    paths: Vec<PathBuf>,
    test_paths: Vec<PathBuf>,
    /// Whether namespaces can also come from the test paths.
    pub finds_tests: bool,
    pub packages: Packages,
    /// Their names and contents.
    components: Vec<(String, Vec<u8>)>,
}

impl Project {
    /// Finds the project that contains `directory`.
    pub fn find(directory: &Path) -> Option<PathBuf> {
        directory.ancestors().find(|d| d.join(FILE).is_file()).map(Path::to_owned)
    }

    /// Reads a project file. Errors are ready to print.
    pub fn open(root: &Path, color: bool) -> Result<Self, String> {
        let path = root.join(FILE);
        let text =
            std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let mut sources = Sources::default();
        let file = sources.add(path.display().to_string(), &*text);
        read_all(file, &text)
            .map_err(|e| e.diagnostic)
            .and_then(|forms| Self::parse(root, &forms))
            .map_err(|d| d.render(&sources, color))
    }

    fn parse(root: &Path, forms: &[Form]) -> Result<Self, Diagnostic> {
        let [Form { kind: Kind::Map(entries), .. }] = forms else {
            return Err(Diagnostic::new(format!("{FILE} must contain one map")));
        };
        let paths = |form: &Form| -> Result<Vec<PathBuf>, Diagnostic> {
            let Kind::Vector(items) = &form.kind else {
                return Err(Diagnostic::at(form.span, "expected a vector of strings", ""));
            };
            items
                .iter()
                .map(|item| match &item.kind {
                    Kind::String(path) if root.join(&**path).exists() => Ok(root.join(&**path)),
                    Kind::String(path) => {
                        Err(Diagnostic::at(item.span, format!("`{path}` doesn't exist"), ""))
                    }
                    _ => Err(Diagnostic::at(item.span, "expected a string", "")),
                })
                .collect()
        };
        let mut tests = None;
        let (mut source, mut wit, mut world) = (None, Vec::new(), None);
        let mut components = Vec::new();
        for entry in entries.chunks(2) {
            let (key, value) = (&entry[0], &entry[1]);
            match key.to_string().as_str() {
                ":paths" => source = Some(paths(value)?),
                ":test-paths" => tests = Some(paths(value)?),
                ":wit" => wit = paths(value)?,
                ":components" => {
                    for path in paths(value)? {
                        let name = path.strip_prefix(root).unwrap_or(&path).display().to_string();
                        let bytes = std::fs::read(&path)
                            .map_err(|e| Diagnostic::at(value.span, format!("{name}: {e}"), ""))?;
                        components.push((name, bytes));
                    }
                }
                ":world" => match &value.kind {
                    Kind::String(name) => world = Some((name.to_string(), value.span)),
                    _ => return Err(Diagnostic::at(value.span, "expected a string", "")),
                },
                _ => {
                    return Err(Diagnostic::at(key.span, format!("unknown setting `{key}`"), "")
                        .note(
                            "the settings are `:paths`, `:test-paths`, `:wit`, `:world` and \
                             `:components`",
                        ));
                }
            }
        }
        if let ([], Some((_, span))) = (&wit[..], &world) {
            let message = "`:world` needs `:wit`, which names WIT packages";
            return Err(Diagnostic::at(*span, message, ""));
        }
        let name = world.as_ref().map(|(name, _)| &**name);
        let packages = Packages::load(&wit, &components, name).map_err(|e| match world {
            Some((_, span)) => Diagnostic::at(span, e, ""),
            None => Diagnostic::new(e),
        })?;
        let paths = match source {
            Some(paths) => paths,
            None => vec![root.join("src")],
        };
        // Not every project has tests.
        let test_paths = tests.unwrap_or_else(|| {
            vec![root.join("test")].into_iter().filter(|p| p.is_dir()).collect()
        });
        let root = root.to_owned();
        Ok(Self { root, paths, test_paths, finds_tests: false, packages, components })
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

impl Loader for Project {
    fn load(&self, namespace: &str) -> Result<Option<(String, String)>, String> {
        let relative = format!("{}.abel", namespace.replace('.', "/"));
        let tests = self.test_paths.iter().filter(|_| self.finds_tests);
        for directory in self.paths.iter().chain(tests) {
            let path = directory.join(&relative);
            if path.is_file() {
                let name = path.strip_prefix(&self.root).unwrap_or(&path).display().to_string();
                return match std::fs::read_to_string(&path) {
                    Ok(text) => Ok(Some((name, text))),
                    Err(e) => Err(format!("{name}: {e}")),
                };
            }
        }
        Ok(None)
    }
}
