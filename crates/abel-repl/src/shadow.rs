//! The component that the definitions of a session would make.
//!
//! A thread of its own has the files that would have these definitions, and compiles them as
//! `abel build` does, from the start each time. So all rules for files hold, and nothing that
//! happens here can touch the session.

use crate::client::{Door, Message};
use crate::draft::{Differences, Draft, Drafts, Origin};
use crate::hub::Cause;
use abel_compiler::{Compiler, Loader, Revision};
use abel_session::{MacroHost, Project};
use abel_syntax::{Diagnostic, Located};
use abel_wit::Packages;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashSet};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::PathBuf;
use std::sync::mpsc::{Receiver, Sender, channel};
use std::time::Duration;

/// How long no definition must change before they are compiled.
const PAUSE: Duration = Duration::from_millis(100);

/// For how many revisions it is known what the files would have. There aren't more images.
const EARLIER: usize = 1000;

/// Long expressions nest deeply.
const STACK: usize = 256 << 20;

/// What the definitions of a session would make.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct Built {
    pub revision: Revision,
    /// Why there is no component.
    pub problems: Vec<Located>,
    /// Without problems, there is none only if nothing is exported.
    pub size: Option<Size>,
    /// Definitions that no file has, with their namespaces.
    pub only_here: Vec<String>,
    /// Those that differ from the files.
    pub changed: Vec<String>,
    pub only_in_files: Vec<String>,
    /// Where it was written to.
    pub file: Option<String>,
}

/// In bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Size {
    pub component: usize,
    pub code: usize,
    /// How large the component was when somebody asked before.
    pub before: Option<usize>,
}

pub(crate) enum Change {
    File {
        name: String,
        text: String,
    },
    Form {
        namespace: String,
        text: String,
        origin: Origin,
    },
    /// What the session said about functions that a change broke.
    Known(Vec<Located>),
    /// The changes until here are those of a revision.
    Revision(Revision),
    /// The session now has the definitions of this revision, which it also had before.
    GoTo(Revision),
    Build {
        cause: Cause,
        path: Option<PathBuf>,
    },
    Notes(bool),
}

/// What the engine hears from the thread.
pub(crate) struct Report {
    /// What works in the session and not in a file, and wasn't said before.
    pub notes: Vec<Located>,
    pub answers: Vec<(Cause, Result<Built, String>)>,
}

/// Starts the thread. It ends when nothing can send changes any more.
pub(crate) fn start(project: Option<Project>, notes: bool, door: Door) -> Sender<Change> {
    let (sender, changes) = channel();
    let shadow = Shadow {
        project: project.map(|mut project| {
            project.finds_tests = false;
            project
        }),
        drafts: Drafts::default(),
        earlier: BTreeMap::new(),
        revision: 0,
        has_notes: notes,
        told: HashSet::new(),
        size: None,
    };
    let thread = std::thread::Builder::new().name("shadow".into()).stack_size(STACK);
    thread.spawn(move || shadow.run(&changes, &door)).expect("threads can be started");
    sender
}

struct Shadow {
    project: Option<Project>,
    drafts: Drafts,
    /// What they were at each revision.
    earlier: BTreeMap<Revision, Drafts>,
    revision: Revision,
    has_notes: bool,
    /// Problems that were shown, by this or by the session itself. One can hide others for a while, so
    /// they stay here until their form is typed again.
    told: HashSet<(String, String)>,
    size: Option<usize>,
}

/// What makes a problem the same as another.
fn identity(problem: &Located) -> (String, String) {
    let excerpt = problem.places.first().map(|place| place.excerpt.trim().to_owned());
    (problem.message.clone(), excerpt.unwrap_or_default())
}

struct Problem {
    found: Located,
    /// Whether it is in a form that was typed.
    is_typed: bool,
}

struct Component {
    bytes: Vec<u8>,
    code: usize,
}

impl Shadow {
    fn run(mut self, changes: &Receiver<Change>, door: &Door) {
        while let Ok(change) = changes.recv() {
            let (mut is_new, mut asked) = (false, Vec::new());
            // If there are several, only what the last one makes matters. So that this doesn't compete
            // with forms that follow each other, it waits for a pause, unless someone asks.
            let mut next = Some(change);
            while let Some(change) = next {
                match change {
                    Change::File { name, text } => self.drafts.load(&name, &text),
                    Change::Form { namespace, text, origin } => {
                        self.told.retain(|(_, excerpt)| !text.contains(excerpt));
                        self.drafts.add(&namespace, &text, origin);
                    }
                    Change::Known(all) => self.told.extend(all.iter().map(identity)),
                    Change::Revision(revision) => {
                        self.keep(revision);
                        is_new = true;
                    }
                    Change::GoTo(revision) => match self.earlier.get(&revision) {
                        Some(drafts) => {
                            self.drafts = drafts.clone();
                            self.revision = revision;
                        }
                        // It is the first one.
                        None => self.keep(revision),
                    },
                    Change::Build { cause, path } => asked.push((cause, path)),
                    Change::Notes(has_notes) => self.has_notes = has_notes,
                }
                next = match asked.is_empty() && is_new && self.has_notes {
                    true => changes.recv_timeout(PAUSE).ok(),
                    false => changes.try_recv().ok(),
                };
            }
            if asked.is_empty() && !(is_new && self.has_notes) {
                continue;
            }
            // Whoever asked must get an answer.
            let built = catch_unwind(AssertUnwindSafe(|| self.build()));
            let report = match built {
                Ok(built) => self.report(built, asked),
                Err(_) => {
                    let failed = |(cause, _)| (cause, Err("the compiler failed".to_owned()));
                    Report { notes: Vec::new(), answers: asked.into_iter().map(failed).collect() }
                }
            };
            if !report.notes.is_empty() || !report.answers.is_empty() {
                door.send(Message::Shadow(report));
            }
        }
    }

    /// Notes what the drafts are at a revision.
    fn keep(&mut self, revision: Revision) {
        self.revision = revision;
        self.earlier.insert(revision, self.drafts.clone());
        if self.earlier.len() > EARLIER {
            self.earlier.pop_first();
        }
    }

    fn report(
        &mut self,
        built: Result<Option<Component>, Vec<Problem>>,
        asked: Vec<(Cause, Option<PathBuf>)>,
    ) -> Report {
        let (component, problems) = match built {
            Ok(component) => (component, Vec::new()),
            Err(problems) => (None, problems),
        };
        // Whoever asks sees all of them.
        let mut notes = Vec::new();
        for Problem { found, is_typed } in &problems {
            if *is_typed
                && (self.has_notes || !asked.is_empty())
                && self.told.insert(identity(found))
                && asked.is_empty()
            {
                notes.push(found.clone());
            }
        }
        let problems: Vec<_> = problems.into_iter().map(|problem| problem.found).collect();
        let answer = |path: Option<PathBuf>| {
            let Differences { only_here, changed, only_in_files } = self.differences()?;
            let mut built = Built {
                revision: self.revision,
                problems: problems.clone(),
                only_here,
                changed,
                only_in_files,
                ..Built::default()
            };
            if let Some(Component { bytes, code }) = &component {
                let (component, before) = (bytes.len(), self.size);
                built.size = Some(Size { component, code: *code, before });
                if let Some(path) = path {
                    let shown = path.display().to_string();
                    std::fs::write(&path, bytes).map_err(|e| format!("{shown}: {e}"))?;
                    built.file = Some(shown);
                }
            }
            Ok(built)
        };
        let answers: Vec<_> =
            asked.into_iter().map(|(cause, path)| (cause, answer(path))).collect();
        if let (false, Some(component)) = (answers.is_empty(), &component) {
            self.size = Some(component.bytes.len());
        }
        Report { notes, answers }
    }

    /// The namespaces that `abel build` would build. It builds no tests, and others are as in their
    /// own projects.
    fn own(&self) -> impl Iterator<Item = (&String, &Draft)> {
        let tests = self.project.as_ref().and_then(|project| project.test_namespaces().ok());
        let tests = tests.unwrap_or_default();
        self.drafts.0.iter().filter(move |(name, _)| {
            let is_other = |project: &Project| project.is_dependency(name);
            !tests.contains(name) && !self.project.as_ref().is_some_and(is_other)
        })
    }

    fn differences(&self) -> Result<Differences, String> {
        let mut files = BTreeMap::new();
        if let Some(project) = &self.project {
            for name in project.namespaces()? {
                if let Some((_, text)) = project.load(&name)? {
                    files.insert(name, text);
                }
            }
        }
        let own: HashSet<&String> = self.own().map(|(name, _)| name).collect();
        Ok(self.drafts.compare(&files, |name| own.contains(name)))
    }

    /// Does what `abel build` does with the files that the session would have. There is nothing to
    /// build if nothing is exported, unless a project says what should be.
    fn build(&self) -> Result<Option<Component>, Vec<Problem>> {
        let files: BTreeMap<String, (String, String)> = self
            .own()
            .map(|(name, draft)| (name.clone(), (draft.file.clone(), draft.text())))
            .collect();
        let names: Vec<_> = files.keys().cloned().collect();
        let packages =
            self.project.as_ref().map_or_else(Packages::wasi, |project| project.packages.clone());
        let loader = Files { files, project: self.project.clone() };
        let mut compiler = Compiler::new(Box::new(loader), Box::new(packages.clone()));
        let other = |message: String| {
            let found = Located { message, is_warning: false, places: vec![], notes: vec![] };
            vec![Problem { found, is_typed: false }]
        };
        compiler.macros = Box::new(MacroHost::new().map_err(|e| other(e.to_string()))?);
        for name in names {
            let result = compiler.require(&name);
            result.map_err(|all| self.locate(&compiler, &all))?;
        }
        let has_exports = compiler.state().defs().any(|(_, def)| def.export.is_some());
        if !has_exports && !packages.has_world() {
            return Ok(None);
        }
        let built = packages.build(&compiler).map_err(|all| self.locate(&compiler, &all))?;
        let bytes = match &self.project {
            Some(project) => project.compose(&built.bytes).map_err(|e| other(format!("{e:#}")))?.0,
            None => built.bytes,
        };
        Ok(Some(Component { bytes, code: built.core_size }))
    }

    fn locate(&self, compiler: &Compiler, all: &[Diagnostic]) -> Vec<Problem> {
        let locate = |diagnostic: &Diagnostic| {
            let mut found = diagnostic.locate(&compiler.sources);
            let spans: Vec<_> = diagnostic.labels.iter().map(|label| label.span).collect();
            let is_typed = self.drafts.locate(&compiler.sources, &spans, &mut found);
            Problem { found, is_typed }
        };
        all.iter().map(locate).collect()
    }
}

/// Finds namespaces in the session first.
struct Files {
    files: BTreeMap<String, (String, String)>,
    project: Option<Project>,
}

impl Loader for Files {
    fn load(&self, namespace: &str) -> Result<Option<(String, String)>, String> {
        match (self.files.get(namespace), &self.project) {
            (Some(file), _) => Ok(Some(file.clone())),
            (None, Some(project)) => project.load(namespace),
            (None, None) => Ok(None),
        }
    }

    fn is_dependency(&self, namespace: &str) -> bool {
        !self.files.contains_key(namespace)
            && self.project.as_ref().is_some_and(|project| project.is_dependency(namespace))
    }
}
