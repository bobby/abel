//! Everything that the compiler finds out about a project or a file.

use abel_compiler::{Compiler, State, Uses, is_library_file};
use abel_session::{Directory, MacroHost, Project, Unsaved};
use abel_syntax::{Diagnostic, FileId, Sources};
use abel_wit::Packages;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::path::{Path, PathBuf};

pub struct Analysis {
    pub sources: Sources,
    pub state: State,
    pub uses: Uses,
    /// Errors and warnings, each once.
    pub diagnostics: Vec<Diagnostic>,
    /// The files that were read, without those of Abel's library.
    pub files: BTreeMap<PathBuf, FileId>,
    /// Those that belong to the project itself and not to one that it uses.
    pub own: BTreeSet<PathBuf>,
}

impl Analysis {
    /// Checks the project in a directory with its tests. It goes on after errors. If this fails,
    /// macros can't run on this computer.
    pub fn project(root: &Path, unsaved: &Unsaved) -> Result<Self, String> {
        let root = &abel_session::tidy(root);
        let mut sources = Sources::default();
        let mut project = match Project::read(root, &mut sources) {
            Ok(project) => project,
            Err(diagnostic) => {
                let (compiler, diagnostics) = (new_compiler()?, vec![diagnostic]);
                let mut failed = Self::new(compiler, diagnostics, root, BTreeSet::new());
                failed.files = files(&sources, root);
                failed.sources = sources;
                return Ok(failed);
            }
        };
        project.unsaved = unsaved.clone();
        let mut compiler = project.compiler().map_err(|e| format!("{e:#}"))?;
        compiler.watch();
        let mut all = Vec::new();
        require(&mut compiler, project.namespaces(), &mut all);
        // What is built doesn't contain the tests.
        if all.iter().all(|diagnostic| diagnostic.is_warning) {
            all.extend(project.packages.build(&compiler).err().unwrap_or_default());
        }
        let own = Project::files(root, false).unwrap_or_default().into_iter().collect();
        let tests = project.test_namespaces();
        project.finds_tests = true;
        compiler.set_loader(Box::new(project));
        require(&mut compiler, tests, &mut all);
        Ok(Self::new(compiler, all, root, own))
    }

    /// Checks a file that isn't in a project, with the files that it needs.
    pub fn file(path: &Path, text: &str, unsaved: &Unsaved) -> Result<Self, String> {
        let mut directory = Directory::around(path, text);
        directory.unsaved = unsaved.clone();
        let packages = Packages::wasi();
        let mut compiler = Compiler::new(Box::new(directory), Box::new(packages.clone()));
        compiler.macros = Box::new(MacroHost::new().map_err(|e| format!("{e:#}"))?);
        compiler.watch();
        let diagnostics = match compiler.load_file(&path.display().to_string(), text) {
            Ok(unit) => {
                let errors = packages.build(&compiler).err().unwrap_or_default();
                unit.warnings.into_iter().chain(errors).collect()
            }
            Err(errors) => errors,
        };
        let own = BTreeSet::from([path.to_owned()]);
        Ok(Self::new(compiler, diagnostics, Path::new(""), own))
    }

    /// Checks Abel's own library.
    pub fn library() -> Result<Self, String> {
        let macros = Box::new(MacroHost::new().map_err(|e| format!("{e:#}"))?);
        let compiler = Compiler::watched_library(Box::new(Packages::wasi()), macros);
        let compiler = compiler.map_err(|errors| format!("{errors:#?}"))?;
        let mut found = Self::new(compiler, Vec::new(), Path::new(""), BTreeSet::new());
        let all = found.sources.files().map(|file| (found.sources.name(file).into(), file));
        found.files = all.collect();
        found.own = found.files.keys().cloned().collect();
        Ok(found)
    }

    fn new(
        mut compiler: Compiler,
        mut diagnostics: Vec<Diagnostic>,
        root: &Path,
        own: BTreeSet<PathBuf>,
    ) -> Self {
        let uses = compiler.take_uses();
        let (sources, state) = (compiler.sources.clone(), compiler.state().clone());
        // All that need a file with an error report it, and each has read the file again.
        let mut seen = HashSet::new();
        diagnostics.retain(|diagnostic| {
            let places = diagnostic.labels.iter();
            let places: Vec<_> = places.map(|label| sources.location(label.span)).collect();
            seen.insert((diagnostic.message.clone(), places))
        });
        Self { files: files(&sources, root), sources, state, uses, diagnostics, own }
    }

    pub fn has_errors(&self) -> bool {
        self.diagnostics.iter().any(|diagnostic| !diagnostic.is_warning)
    }

    /// Where a file is, unless it is part of Abel's library.
    pub fn path(&self, file: FileId) -> Option<&Path> {
        // The same file can have been read several times.
        let name = self.sources.name(file);
        let mut all = self.files.iter();
        all.find(|(_, known)| self.sources.name(**known) == name).map(|(path, _)| &**path)
    }
}

/// Loads namespaces, also after one that has errors.
fn require(
    compiler: &mut Compiler,
    namespaces: Result<Vec<String>, String>,
    all: &mut Vec<Diagnostic>,
) {
    match namespaces {
        Ok(namespaces) => {
            for namespace in namespaces {
                all.extend(match compiler.require(&namespace) {
                    Ok(unit) => unit.warnings,
                    Err(errors) => errors,
                });
            }
        }
        Err(error) => all.push(Diagnostic::new(error)),
    }
}

fn new_compiler() -> Result<Compiler, String> {
    let directory = Directory::around(Path::new(""), "");
    let mut compiler = Compiler::new(Box::new(directory), Box::new(Packages::wasi()));
    compiler.macros = Box::new(MacroHost::new().map_err(|e| format!("{e:#}"))?);
    Ok(compiler)
}

fn files(sources: &Sources, root: &Path) -> BTreeMap<PathBuf, FileId> {
    let own = sources.files().filter(|file| !is_library_file(sources.name(*file)));
    // Later ones replace earlier ones.
    own.map(|file| (abel_session::tidy(&root.join(sources.name(file))), file)).collect()
}
