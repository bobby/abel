//! Does again what a session did, from a log with effects.
//!
//! The log has forms and moves between branches, and between these the effects that no form led to,
//! such as tasks that go on. Each is done in its turn. What the session asks for meanwhile comes from
//! the effects up to the next one.

use crate::branches::Move;
use crate::engine::{Engine, Reply};
use crate::event::{Event, Outcome, Position, Submitted, What};
use crate::files::{Item, read_all, read_blob};
use crate::hub::Cause;
use crate::request::{Action, Code};
use crate::{Broken, Role};
use abel_compiler::Patch;
use abel_session::Session;
use abel_session::journal::Effect;
use abel_session::packed::{Packed, Recorded, Texts};
use abel_syntax::Located;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::{Path, PathBuf};

/// A log that can be replayed.
pub struct Recording {
    directory: PathBuf,
    /// Effects aren't here, but keep their places.
    items: Vec<Option<Item>>,
    effects: VecDeque<(usize, Effect)>,
    packed: Packed,
    texts: Texts,
    /// The version of Abel that wrote it.
    pub abel: String,
}

/// How a replay went.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Replayed {
    /// How many forms were evaluated and files loaded, with the same results.
    pub forms: usize,
    /// Forms that weren't evaluated, because a macro was interrupted, which had changed nothing.
    pub skipped: usize,
    /// What isn't the same, and the form with that, unless it is between forms.
    pub problem: Option<(Option<String>, String)>,
    /// The form during which the session ended.
    pub unfinished: Option<String>,
    /// Whether the session ended while tasks were busy.
    pub is_cut_off: bool,
}

impl Recording {
    /// Reads a log. If it can't be replayed, this says why.
    pub fn read(directory: &Path) -> Result<Self, String> {
        let all = read_all(directory)
            .map_err(|e| format!("can't read the log in {}: {e}", directory.display()))?;
        let (mut packed, mut abel) = (None, String::new());
        let (mut items, mut effects) = (Vec::new(), VecDeque::new());
        for (place, item) in all.into_iter().enumerate() {
            items.push(match item {
                Item::Effect(effect) => {
                    effects.push_back((place, effect));
                    None
                }
                Item::Packed(found) => {
                    packed = Some(*found);
                    None
                }
                Item::Event(Event { what: What::Started { abel: version, .. }, .. }) => {
                    abel = version;
                    None
                }
                item => Some(item),
            });
        }
        let packed = packed.ok_or_else(|| {
            format!(
                "the log in {} doesn't say what came from outside; `abel repl --log=effects` \
                 writes one that does",
                directory.display()
            )
        })?;
        let (directory, texts) = (directory.to_owned(), Texts::default());
        Ok(Self { directory, items, effects, packed, texts, abel })
    }

    /// Starts a session that gets everything from this.
    pub fn session(&mut self) -> Result<Session, String> {
        let loader = Recorded { paths: self.packed.paths.clone(), texts: self.texts.clone() };
        let packages = self.packed.packages()?;
        let mut session = Session::new(Box::new(loader), packages).map_err(|e| format!("{e:#}"))?;
        session.replay(std::mem::take(&mut self.effects));
        Ok(session)
    }

    /// The place of the next form or move from a place on, or the end.
    fn next(&self, from: usize) -> usize {
        let is_next = |item: &Option<Item>| match item {
            Some(Item::Move(_)) => true,
            Some(Item::Event(event)) => matches!(event.what, What::Submitted(_) | What::Closed(_)),
            _ => false,
        };
        let found = self.items.iter().skip(from).position(is_next);
        found.map_or(self.items.len(), |index| from + index)
    }

    fn events(&self, from: usize, end: usize) -> impl Iterator<Item = &Event> {
        self.items[from..end].iter().filter_map(|item| match item {
            Some(Item::Event(event)) => Some(event),
            _ => None,
        })
    }

    /// Makes the files that were read between two places those that namespaces come from.
    fn read_texts(&self, from: usize, end: usize) {
        let mut texts = self.texts.lock().unwrap();
        for event in self.events(from, end) {
            if let What::Read { file, text } = &event.what {
                texts.insert(file.clone(), text.clone());
            }
        }
    }
}

/// What is compared of the end of a form. The text around a form can be in another place.
fn summary(what: &What) -> String {
    let messages = |all: &[Located]| {
        let all = all.iter().map(|one| format!("{} {}", one.message, one.notes.join(" ")));
        all.collect::<Vec<_>>().join("; ")
    };
    match what {
        What::Evaluated { outcome, broken } => {
            let outcome = match outcome {
                Outcome::Value { text, ty } => format!("{text} : {ty}"),
                Outcome::Defined { name, ty, .. } => format!("{name} : {ty}"),
                Outcome::Type(text) => text.clone(),
                Outcome::Namespace(name) => format!("in {name}"),
                Outcome::Loaded => "loaded".to_owned(),
            };
            let broken = broken.iter().map(|Broken { name, .. }| format!(", which breaks {name}"));
            format!("{outcome}{}", broken.collect::<String>())
        }
        What::Rejected(all) | What::Failed(all) => format!("error: {}", messages(all)),
        _ => String::new(),
    }
}

fn is_interrupted_macro(what: &What) -> bool {
    let What::Rejected(all) = what else { return false };
    all.iter().any(|one| one.message.ends_with("failed: interrupted"))
}

impl Engine {
    /// Does what a log says, before any client joins. The session must be that of the recording. After
    /// that, it goes on from there, but nothing outside can be reached.
    pub fn replay(&mut self, recording: &Recording) -> Replayed {
        let mut replayed = Replayed::default();
        let undone = recording.items.iter().filter_map(|item| match item {
            Some(Item::Move(Move::Undo(at) | Move::Fork(Some(at)))) => Some(*at),
            _ => None,
        });
        self.branches.needed = undone.collect();
        self.reading.lock().unwrap().patches = Some(Vec::new());
        let mut patches =
            recording.events(0, recording.items.len()).filter_map(|event| match &event.what {
                What::Prepared { patch: Some(hash), .. } => Some(hash),
                _ => None,
            });
        // The session of the log had them only after its project was loaded.
        let keeps_last = std::mem::take(&mut self.session.compiler.keep_last);
        let mut namespaces: BTreeMap<u64, String> = BTreeMap::new();
        let mut next = recording.next(0);
        recording.read_texts(0, next);
        let mut at = 0;
        let end = recording.items.len();
        while replayed.problem.is_none() {
            let mut form = None;
            // The project was loaded before there was a log that could have its code.
            self.reading.lock().unwrap().is_early = self.session.goes_on_with_load();
            if self.session.next_place().is_some_and(|place| place < next) {
                if !self.session.go_on(next) {
                    break;
                }
            } else if next == end {
                break;
            } else {
                self.session.compiler.keep_last = keeps_last;
                at = next;
                next = recording.next(at + 1);
                recording.read_texts(at, next);
                self.session.allow(next);
                let problem = match recording.items[at].as_ref().expect("it is one of these") {
                    Item::Event(Event { what: What::Closed(branch), .. }) => {
                        self.branches.close(*branch);
                        None
                    }
                    Item::Event(event) => {
                        let What::Submitted(submitted) = &event.what else { unreachable!() };
                        let mut events = recording.events(at, next);
                        let Some(ended) = events.find(|event| event.what.ends_form()) else {
                            replayed.unfinished = Some(submitted.text.clone());
                            break;
                        };
                        if is_interrupted_macro(&ended.what) {
                            replayed.skipped += 1;
                            continue;
                        }
                        form = Some(submitted.text.clone());
                        let (own, namespace) = self.submit_again(event, submitted);
                        namespaces.insert(event.client.unwrap_or_default(), namespace);
                        let (own, known) = (own.as_ref().map(summary), summary(&ended.what));
                        match own {
                            Some(own) if own == known => {
                                replayed.forms += 1;
                                None
                            }
                            own => Some(format!(
                                "the result was `{known}`, and now it is `{}`",
                                own.unwrap_or_default()
                            )),
                        }
                    }
                    Item::Move(one) => self.move_again(one).err(),
                    _ => unreachable!("these aren't next"),
                };
                if let Some(problem) = problem.filter(|_| self.session.is_replaying()) {
                    replayed.problem = Some((form.clone(), problem));
                }
            }
            self.tell_failures();
            // A problem of the journal explains others.
            if !self.session.is_replaying() {
                if form.is_none() && next == end && self.session.has_run_out() {
                    replayed.is_cut_off = true;
                    break;
                }
                let problem = self.session.end_replay().unwrap_or_default();
                replayed.problem = Some((form, problem));
                break;
            }
            let made = self.reading.lock().unwrap().patches.replace(Vec::new());
            for wasm in made.unwrap_or_default() {
                if let Some(problem) =
                    patches.next().and_then(|hash| differs(recording, hash, &wasm))
                {
                    replayed.problem.get_or_insert((form.clone(), problem));
                }
            }
        }
        self.session.compiler.keep_last = keeps_last;
        if replayed.unfinished.is_some() {
            // What it still did is part of it.
            self.session.forget_effects(at);
        }
        let problem = self.session.end_replay();
        if let Some(problem) = problem.filter(|_| !replayed.is_cut_off) {
            replayed.problem.get_or_insert((None, problem));
        }
        let mut reading = self.reading.lock().unwrap();
        (reading.patches, reading.is_early) = (None, false);
        drop(reading);
        self.branches.needed.clear();
        let last = recording.events(0, end).filter_map(|event| event.position).max();
        self.hub().log.skip_to(last.unwrap_or_default());
        // The owner was the first to join.
        if let Some(namespace) = namespaces.values().next() {
            self.session.compiler.enter(namespace);
        }
        self.note_branch();
        replayed
    }

    /// Evaluates a form or loads a file. Returns how it ended, and the namespace after that.
    fn submit_again(&mut self, event: &Event, submitted: &Submitted) -> (Option<What>, String) {
        let position: Position = event.position.unwrap_or_default();
        // Images are found by the positions of forms.
        self.hub().log.skip_to(position.saturating_sub(1));
        let Submitted { namespace, file, line, column, text, is_file } = submitted.clone();
        let action = match is_file {
            true => Action::Load { file, text },
            false => Action::Eval {
                code: Code { file, line, column, text, start: 0 },
                goes_on: false,
                has_commands: false,
            },
        };
        let cause = Cause {
            client: event.client.unwrap_or_default(),
            request: event.request.clone().unwrap_or_default(),
        };
        let revision = self.branches.line().revision;
        let mut reply = Reply {
            cause: cause.clone(),
            role: Role::Owner,
            now: self.door.now.clone(),
            namespace: namespace.clone(),
            denied: BTreeSet::new(),
            revision,
            branches: &mut self.branches,
            reading: self.reading.clone(),
            shadow: None,
        };
        *self.door.now.running.lock().unwrap() = Some(cause);
        let _ = reply.answer(&mut self.session, &namespace, action);
        *self.door.now.running.lock().unwrap() = None;
        let (namespace, revision) = (reply.namespace.clone(), reply.revision);
        self.branches.line().revision = revision;
        self.note_branch();
        let ended = {
            let hub = self.hub();
            let (mut events, _) = hub.log.after(position);
            events.find(|event| event.what.ends_form()).map(|event| event.what.clone())
        };
        (ended, namespace)
    }

    fn move_again(&mut self, one: &Move) -> Result<(), String> {
        let find = |branches: &mut crate::branches::Branches, at| {
            let steps = &branches.line().steps;
            steps.iter().position(|step| step.position == at).ok_or("there is no such form")
        };
        match *one {
            Move::Enter(branch) if !self.branches.has(branch) => {
                return Err(format!("there is no branch {branch}"));
            }
            Move::Enter(branch) => self.branches.enter(&mut self.session, branch),
            Move::Fork(at) => {
                let step = at.map(|at| find(&mut self.branches, at)).transpose()?;
                self.branches.fork(&mut self.session, step)?;
            }
            Move::Undo(at) => {
                let step = find(&mut self.branches, at)?;
                self.branches.undo(&mut self.session, step)?;
            }
        }
        self.note_branch();
        Ok(())
    }
}

/// Says if a patch has other code than that in the log.
fn differs(recording: &Recording, hash: &str, wasm: &[u8]) -> Option<String> {
    let known = read_blob(&recording.directory, hash).ok().and_then(|all| Patch::from_bytes(&all));
    match known {
        Some(known) if known.wasm == wasm => None,
        Some(_) => Some("this version of Abel makes other code of it".to_owned()),
        None => Some(format!("the code that it had can't be read: {hash}")),
    }
}

impl Recording {
    /// Another version of Abel can do something else with the same code.
    pub fn is_of_this_version(&self) -> bool {
        self.abel == env!("CARGO_PKG_VERSION")
    }
}
