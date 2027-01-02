//! The branches of a session, and the images from which others can start.

use crate::event::{BranchInfo, Position};
use abel_compiler::Revision;
use abel_session::{Branch, Image, Session};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use std::time::{Duration, Instant};

/// Up to this size of memory, there is an image from before each form.
const SMALL: u32 = 16 << 20;
/// Above it, making images takes at most one part in so many of the time.
const SHARE: u32 = 20;
/// How many bytes all images together have at most, and how many there are.
const LIMIT: usize = 256 << 20;
const COUNT: usize = 1000;
/// How many branches stay that were left with an undo.
const UNDONE: usize = 8;

pub(crate) type Number = u32;

/// A change of the branch that the session is in.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) enum Move {
    Enter(Number),
    /// A new branch from before the form at a position, or from now.
    Fork(Option<Position>),
    Undo(Position),
}

/// A form that was evaluated, or a file that was loaded.
#[derive(Clone)]
pub(crate) struct Step {
    /// The position of its event, and so of the image from before it.
    pub position: Position,
    pub text: Arc<str>,
    /// The last change of definitions before it.
    pub revision: Revision,
}

pub(crate) struct Line {
    pub steps: Vec<Step>,
    /// How many of them it had when it started.
    inherited: usize,
    /// The last change of definitions.
    pub revision: Revision,
    /// Where what was undone still is, if this started with that.
    pub undone_from: Option<Number>,
    /// Whether it was left because of an undo.
    is_undone: bool,
    /// Nothing for the one that the session is in.
    paused: Option<Branch>,
}

/// Is told about each move before it.
pub(crate) type Observer = Box<dyn FnMut(&Move) + Send>;

pub(crate) struct Branches {
    lines: BTreeMap<Number, Line>,
    pub current: Number,
    last: Number,
    images: BTreeMap<Position, Image>,
    /// How many bytes they have besides memory.
    size: usize,
    /// When the last image was made, and how long that took.
    made: Option<(Instant, Duration)>,
    pub observer: Option<Observer>,
    /// The positions whose images must be there, since a replay goes back to them.
    pub needed: BTreeSet<Position>,
}

impl Branches {
    pub fn new(revision: Revision) -> Self {
        let line = Line {
            steps: Vec::new(),
            inherited: 0,
            revision,
            undone_from: None,
            is_undone: false,
            paused: None,
        };
        Self {
            lines: BTreeMap::from([(1, line)]),
            current: 1,
            last: 1,
            images: BTreeMap::new(),
            size: 0,
            made: None,
            observer: None,
            needed: BTreeSet::new(),
        }
    }

    pub fn line(&mut self) -> &mut Line {
        self.lines.get_mut(&self.current).expect("the current one is never closed")
    }

    pub fn has(&self, number: Number) -> bool {
        self.lines.contains_key(&number)
    }

    /// Makes an image, unless that would take too long. This comes before each form.
    pub fn prepare(&mut self, session: &mut Session, position: Position) {
        let is_soon = self.made.is_some_and(|(when, took)| when.elapsed() < took * SHARE);
        let is_needed = self.needed.contains(&position);
        if session.memory_used() > SMALL && is_soon && !is_needed {
            return;
        }
        let start = Instant::now();
        let image = session.image();
        self.size += image.size();
        self.images.insert(position, image);
        self.made = Some((Instant::now(), start.elapsed()));
        while self.images.len() > 1
            && (self.images.len() > COUNT || session.images_size() + self.size > LIMIT)
        {
            let all = self.images.keys();
            let Some(oldest) = all.copied().find(|one| !self.needed.contains(one)) else { break };
            self.forget(oldest);
        }
    }

    /// Notes what was done after `prepare`.
    pub fn add(&mut self, position: Position, text: &str) {
        let line = self.line();
        let (text, revision) = (text.into(), line.revision);
        line.steps.push(Step { position, text, revision });
    }

    /// Nothing was done after `prepare`.
    pub fn forget(&mut self, position: Position) {
        if let Some(image) = self.images.remove(&position) {
            self.size -= image.size();
        }
    }

    /// The last step with an image that is at most at a position.
    pub fn find(&self, position: Position) -> Option<usize> {
        let steps = &self.lines[&self.current].steps;
        steps
            .iter()
            .rposition(|step| step.position <= position && self.images.contains_key(&step.position))
    }

    fn tell(&mut self, one: Move) {
        if let Some(observer) = &mut self.observer {
            observer(&one);
        }
    }

    /// Goes on with a branch.
    pub fn enter(&mut self, session: &mut Session, number: Number) {
        if number == self.current {
            return;
        }
        self.tell(Move::Enter(number));
        let paused = self.lines.get_mut(&number).expect("it is there").paused.take();
        let old = session.switch(paused.expect("only the current one isn't paused"));
        self.line().paused = Some(old);
        self.current = number;
        self.line().is_undone = false;
    }

    /// Starts a branch before a step of the current one, or from now, and goes on with it. Returns what
    /// was open and isn't there.
    pub fn fork(
        &mut self,
        session: &mut Session,
        step: Option<usize>,
    ) -> Result<abel_session::Open, String> {
        self.start(session, step, false)
    }

    /// If `goes_back`, the new branch gets the components of this one.
    fn start(
        &mut self,
        session: &mut Session,
        step: Option<usize>,
        goes_back: bool,
    ) -> Result<abel_session::Open, String> {
        let position = step.map(|index| self.lines[&self.current].steps[index].position);
        self.tell(match position.filter(|_| goes_back) {
            Some(position) => Move::Undo(position),
            None => Move::Fork(position),
        });
        let now = step.is_none().then(|| session.image());
        let line = &self.lines[&self.current];
        let (count, revision) = match step {
            Some(index) => (index, line.steps[index].revision),
            None => (line.steps.len(), line.revision),
        };
        let image = match (step, &now) {
            (Some(index), _) => &self.images[&line.steps[index].position],
            (None, now) => now.as_ref().expect("it was just made"),
        };
        let went = match goes_back {
            true => session.go_back(image),
            false => session.go_to(image).map(|old| (old, image.open())),
        };
        let (old, open) = went.map_err(|e| format!("this can't be copied: {e:#}"))?;
        let line = Line {
            steps: line.steps[..count].to_vec(),
            inherited: count,
            revision,
            undone_from: None,
            is_undone: false,
            paused: None,
        };
        self.line().paused = Some(old);
        self.last += 1;
        self.current = self.last;
        self.lines.insert(self.current, line);
        Ok(open)
    }

    /// Like `fork`, for an undo, after which nobody uses the branch that this leaves. If nothing
    /// happened in that since an undo, it isn't kept. Returns which branch has what was undone.
    pub fn undo(
        &mut self,
        session: &mut Session,
        step: usize,
    ) -> Result<(abel_session::Open, Number), String> {
        let before = self.current;
        let open = self.start(session, Some(step), true)?;
        let line = self.lines.get_mut(&before).expect("it was just left");
        line.is_undone = true;
        let (is_same, from) = (line.steps.len() == line.inherited, line.undone_from);
        let back = match from.filter(|from| is_same && self.lines.contains_key(from)) {
            Some(from) => {
                self.lines.remove(&before);
                from
            }
            _ => before,
        };
        self.line().undone_from = Some(back);
        let undone = self.lines.iter().filter(|(_, line)| line.is_undone);
        let undone: Vec<_> = undone.map(|(number, _)| *number).collect();
        for number in &undone[..undone.len().saturating_sub(UNDONE)] {
            if *number != back {
                self.lines.remove(number);
            }
        }
        self.prune();
        Ok((open, back))
    }

    /// Closes a branch that nobody uses.
    pub fn close(&mut self, number: Number) {
        self.lines.remove(&number);
        self.prune();
    }

    /// Drops the images that no branch can use.
    fn prune(&mut self) {
        let steps = self.lines.values().flat_map(|line| &line.steps);
        let used: BTreeSet<_> = steps.map(|step| step.position).collect();
        self.images.retain(|position, _| used.contains(position));
        self.size = self.images.values().map(Image::size).sum();
    }

    /// Describes all of them, given how many clients use each.
    pub fn list(
        &self,
        session: &Session,
        home: Number,
        clients: impl Fn(Number) -> usize,
    ) -> Vec<BranchInfo> {
        let describe = |(number, line): (&Number, &Line)| BranchInfo {
            branch: *number,
            revision: line.revision,
            forms: line.steps.len(),
            last: line.steps.last().map(|step| step.text.to_string()),
            clients: clients(*number),
            is_current: *number == self.current,
            is_home: *number == home,
            has_tasks: line.paused.as_ref().map_or(session.has_tasks(), Branch::has_tasks),
        };
        self.lines.iter().map(describe).collect()
    }
}
