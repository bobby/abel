//! What reaches a session from outside, so that it can do the same again without that.
//!
//! The code of a session is one core module after another, and runs on one thread. All that it learns
//! from outside are the results of the host's functions, what these write to memory, and which of its
//! calls has ended. With the same of these in the same order, it does the same. So a replay needs no
//! components, and streams and resources are numbers in it, as they are for the code.
//!
//! The host decides some things by what goes on in components, such as which tasks have lost what they
//! wait for. These decisions are in the journal too.

use crate::flow::Lost;
use crate::host::ImportFailed;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeSet, VecDeque};
use std::fmt;
use std::sync::{Arc, Mutex, MutexGuard};
use wasmtime::{Result, Trap, format_err};

/// Bytes that are written as text in base64.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct Bytes(pub Vec<u8>);

impl fmt::Debug for Bytes {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} bytes", self.0.len())
    }
}

impl Serialize for Bytes {
    fn serialize<S: serde::Serializer>(&self, to: S) -> std::result::Result<S::Ok, S::Error> {
        use base64::Engine;
        to.serialize_str(&base64::engine::general_purpose::STANDARD.encode(&self.0))
    }
}

impl<'de> Deserialize<'de> for Bytes {
    fn deserialize<D: serde::Deserializer<'de>>(from: D) -> std::result::Result<Self, D::Error> {
        use base64::Engine;
        let text = String::deserialize(from)?;
        let bytes = base64::engine::general_purpose::STANDARD.decode(text);
        bytes.map(Self).map_err(serde::de::Error::custom)
    }
}

/// What a function of the host did.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Written {
    /// The bits of its results.
    pub results: Vec<u64>,
    /// The size and alignment of each block that it allocated.
    pub allocated: Vec<(u32, u32)>,
    /// What was at some addresses after it.
    pub memory: Vec<(u32, Bytes)>,
}

/// Why it failed.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Problem {
    Interrupt,
    Import { message: String, notes: Vec<String> },
    Other(String),
}

impl Problem {
    pub fn new(error: &wasmtime::Error) -> Self {
        if let Some(ImportFailed { message, notes }) = error.downcast_ref() {
            return Self::Import { message: message.clone(), notes: notes.clone() };
        }
        match error.downcast_ref() {
            Some(Trap::Interrupt) => Self::Interrupt,
            _ => Self::Other(format!("{error:#}")),
        }
    }
}

impl From<Problem> for wasmtime::Error {
    fn from(problem: Problem) -> Self {
        match problem {
            Problem::Interrupt => Trap::Interrupt.into(),
            Problem::Import { message, notes } => ImportFailed { message, notes }.into(),
            Problem::Other(text) if text == Lost::End.to_string() => Lost::End.into(),
            Problem::Other(text) => format_err!("{text}"),
        }
    }
}

/// Where code stopped that can't be stopped at the same place again.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Stop {
    Interrupt,
    /// How much fits depends on the processor.
    StackOverflow,
}

/// All that a session's code has, without its stack.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Moment {
    /// How many bytes of memory there are.
    pub size: u64,
    /// The parts that aren't zero, with their addresses.
    pub memory: Vec<(u64, Bytes)>,
    /// The bits of all globals.
    pub cells: Vec<u64>,
    pub context: i32,
    pub last_set: i32,
}

/// Something that reached the session, or that the host decided because of what is outside.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Effect {
    /// The code called a function of the host.
    Called {
        name: String,
        params: Vec<u64>,
        result: std::result::Result<Written, Problem>,
    },
    /// The code waited until this call ended. Without one, it was interrupted or something else came up.
    Ended(std::result::Result<Option<u32>, Problem>),
    /// The result of that call was written. These are the numbers that the code is told.
    Delivered(std::result::Result<Written, Problem>),
    /// The code waited, but nothing can come any more.
    NothingComes,
    /// The code stopped in this call by the host, counting from the first.
    Stopped {
        call: u64,
        why: Stop,
        at: Moment,
        /// What this call had printed, and whether that was for errors.
        printed: Vec<(bool, Bytes)>,
    },
    /// An interrupt came before the code of a change ran: while the compiler made it, or else while
    /// that was made machine code.
    Unstarted {
        has_code: bool,
    },
    /// The task at this address lost what it waits for.
    TaskLost(u32),
    /// Components were lost while others were cleaned up.
    LostMore,
    /// The session was cleaned up because its components changed, because it went back with them, or
    /// because others have them now.
    Changed,
    WentBack,
    Left,
    /// Tasks go on while no form runs.
    Proceeds,
    /// All tasks are cancelled.
    Cancels,
    /// Checks of `abel.test` have failed, and are told.
    TakesFailures,
    /// A namespace is loaded from its file.
    Requires(String),
    /// Code that answers HTTP requests starts.
    Serves {
        text: String,
        stops_other: bool,
    },
}

impl Effect {
    /// What people call it.
    fn describe(&self) -> String {
        match self {
            Effect::Called { name, .. } => format!("a call of `{name}`"),
            Effect::Ended(_) => "the end of a call".to_owned(),
            Effect::Delivered(_) => "the result of a call".to_owned(),
            Effect::NothingComes => "nothing that could come".to_owned(),
            Effect::Stopped { .. } => "an interrupt".to_owned(),
            Effect::Unstarted { .. } => "an interrupt before the start".to_owned(),
            Effect::Proceeds => "tasks that go on".to_owned(),
            Effect::Cancels => "the end of all tasks".to_owned(),
            Effect::Requires(name) => format!("the namespace `{name}`"),
            Effect::Serves { .. } => "the start of a server".to_owned(),
            Effect::TakesFailures => "checks that failed".to_owned(),
            Effect::TaskLost(_) | Effect::LostMore => "a task that lost something".to_owned(),
            Effect::Changed | Effect::WentBack | Effect::Left => "other components".to_owned(),
        }
    }
}

/// Takes what is recorded.
pub type Recorder = Box<dyn FnMut(&Effect) + Send>;

/// Why and where a call stopped, and what it had printed.
type Stopped = (Stop, Moment, Vec<(bool, Bytes)>);

enum Mode {
    /// Until there is somebody who takes them, they are kept.
    Records(Vec<Effect>, Option<Recorder>),
    /// What comes next, each with its place, which is less than `end` if it can be used now.
    Replays { effects: VecDeque<(usize, Effect)>, stops: BTreeSet<u64>, end: usize },
    /// A replay that has ended, with what was wrong.
    Over(Option<String>),
}

/// The journal of a session and all of its branches.
pub(crate) struct Tape {
    mode: Mode,
    /// How often the host has called the code.
    calls: u64,
    /// Whether a replay needed more after the last effect.
    ran_out: bool,
}

/// The error if a session asks for something outside after a replay.
pub(crate) fn over() -> wasmtime::Error {
    let message = "this is a replay, which can't reach anything outside of the session".to_owned();
    ImportFailed { message, notes: Vec::new() }.into()
}

/// A tape that several runtimes have.
#[derive(Clone)]
pub(crate) struct Shared(Arc<Mutex<Tape>>);

impl Shared {
    pub fn recording() -> Self {
        Self::new(Mode::Records(Vec::new(), None))
    }

    /// Each effect has a place, and they are in order.
    pub fn replaying(effects: VecDeque<(usize, Effect)>) -> Self {
        let stops = effects.iter().filter_map(|(_, effect)| match effect {
            Effect::Stopped { call, .. } => Some(*call),
            _ => None,
        });
        let stops = stops.collect();
        Self::new(Mode::Replays { effects, stops, end: 0 })
    }

    fn new(mode: Mode) -> Self {
        Self(Arc::new(Mutex::new(Tape { mode, calls: 0, ran_out: false })))
    }

    pub fn lock(&self) -> MutexGuard<'_, Tape> {
        self.0.lock().unwrap()
    }
}

impl Tape {
    /// Gives what was recorded so far, and everything from now on, to somebody.
    pub fn record_to(&mut self, mut recorder: Recorder) {
        if let Mode::Records(kept, to) = &mut self.mode {
            kept.drain(..).for_each(|effect| recorder(&effect));
            *to = Some(recorder);
        }
    }

    pub fn is_recording(&self) -> bool {
        matches!(self.mode, Mode::Records(..))
    }

    /// Whether what is outside can't be reached, during a replay and after it.
    pub fn is_closed(&self) -> bool {
        !self.is_recording()
    }

    pub fn is_over(&self) -> bool {
        matches!(self.mode, Mode::Over(_))
    }

    pub fn record(&mut self, effect: Effect) {
        match &mut self.mode {
            Mode::Records(_, Some(recorder)) => recorder(&effect),
            Mode::Records(kept, None) => kept.push(effect),
            _ => {}
        }
    }

    /// Counts a call of the session's code. In a replay, returns where it stopped if it did.
    pub fn call(&mut self) -> (u64, Option<Stopped>) {
        self.calls += 1;
        let number = self.calls;
        let Mode::Replays { effects, stops, .. } = &mut self.mode else { return (number, None) };
        if !stops.remove(&number) {
            return (number, None);
        }
        // What came during the call is in memory already.
        while let Some((_, effect)) = effects.pop_front() {
            if let Effect::Stopped { call, why, at, printed } = effect
                && call == number
            {
                return (number, Some((why, at, printed)));
            }
        }
        unreachable!("it was found before")
    }

    /// Lets a replay use the effects before a place.
    pub fn allow(&mut self, place: usize) {
        if let Mode::Replays { end, .. } = &mut self.mode {
            *end = place;
        }
    }

    /// Leaves out the effects from a place on.
    pub fn cut(&mut self, place: usize) {
        if let Mode::Replays { effects, .. } = &mut self.mode {
            effects.retain(|(at, _)| *at < place);
        }
    }

    /// The place of the next effect, wherever it is.
    pub fn place(&self) -> Option<usize> {
        match &self.mode {
            Mode::Replays { effects, .. } => effects.front().map(|(place, _)| *place),
            _ => None,
        }
    }

    /// The next effect, wherever it is.
    pub fn front(&self) -> Option<&Effect> {
        match &self.mode {
            Mode::Replays { effects, .. } => effects.front().map(|(_, effect)| effect),
            _ => None,
        }
    }

    pub fn peek(&self) -> Option<&Effect> {
        match &self.mode {
            Mode::Replays { effects, end, .. } => {
                effects.front().filter(|(place, _)| place < end).map(|(_, effect)| effect)
            }
            _ => None,
        }
    }

    fn take(&mut self) -> Option<Effect> {
        self.peek()?;
        match &mut self.mode {
            Mode::Replays { effects, .. } => effects.pop_front().map(|(_, effect)| effect),
            _ => None,
        }
    }

    /// Takes the next effect if it is this one.
    pub fn take_if(&mut self, effect: &Effect) -> bool {
        self.peek() == Some(effect) && self.take().is_some()
    }

    /// In a replay, the task that lost what it waits for, if that is next.
    pub fn take_lost(&mut self) -> Option<u32> {
        let Some(&Effect::TaskLost(task)) = self.peek() else { return None };
        self.take();
        Some(task)
    }

    /// Takes what `pick` finds in the next effect. If that is something else, the replay is over.
    pub fn expect<T>(
        &mut self,
        asked: impl Fn() -> String,
        pick: impl FnOnce(&Effect) -> Option<T>,
    ) -> Result<T> {
        if self.is_over() {
            return Err(over());
        }
        let next = self.peek();
        if let Some(found) = next.and_then(pick) {
            self.take();
            return Ok(found);
        }
        let asked = asked();
        let problem = match next.map(Effect::describe) {
            Some(next) if next == asked => {
                format!("the session makes {asked} with other arguments than in the journal")
            }
            Some(next) => format!("the session makes {asked}, but the journal has {next} next"),
            None => format!("the session makes {asked}, but the journal has nothing more here"),
        };
        self.ran_out = matches!(&self.mode, Mode::Replays { effects, .. } if effects.is_empty());
        self.fail(problem.clone());
        Err(format_err!("the replay stopped: {problem}"))
    }

    /// Whether a replay needed more after the last effect, as if the recording was cut off.
    pub fn has_run_out(&self) -> bool {
        self.ran_out
    }

    /// Ends a replay, because it isn't the same any more.
    pub fn fail(&mut self, problem: String) {
        if !self.is_over() {
            self.mode = Mode::Over(Some(problem));
        }
    }

    /// Ends a replay. Returns what was wrong.
    pub fn finish(&mut self) -> Option<String> {
        if let Mode::Replays { effects, .. } = &self.mode {
            let rest = effects.front().map(|(_, effect)| effect.describe());
            self.mode =
                Mode::Over(rest.map(|rest| {
                    format!("the journal has {rest}, but the session doesn't get there")
                }));
        }
        match &self.mode {
            Mode::Over(problem) => problem.clone(),
            _ => None,
        }
    }
}

/// What a function of the host does to memory, until its end.
#[derive(Default)]
pub(crate) struct Notes {
    pub allocated: Vec<(u32, u32)>,
    /// The addresses and sizes of what it wrote.
    written: Vec<(u32, u32)>,
}

impl Notes {
    pub fn write(&mut self, at: u32, size: u32) {
        match self.written.last_mut() {
            _ if size == 0 => {}
            Some((last, count)) if *last + *count == at => *count += size,
            _ => self.written.push((at, size)),
        }
    }

    pub fn finish(mut self, results: Vec<u64>, memory: &[u8]) -> Written {
        self.written.sort_unstable();
        let mut parts: Vec<(u32, u32)> = Vec::new();
        for (at, size) in self.written {
            match parts.last_mut() {
                Some((last, count)) if *last + *count >= at => {
                    *count = (*count).max(at + size - *last);
                }
                _ => parts.push((at, size)),
            }
        }
        let copy = |(at, size)| (at, Bytes(memory[at as usize..][..size as usize].to_vec()));
        Written {
            results,
            allocated: self.allocated,
            memory: parts.into_iter().map(copy).collect(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn notes_have_each_place_once() {
        let memory: Vec<u8> = (0..100).collect();
        let mut notes = Notes::default();
        [(40, 8), (48, 2), (10, 4), (12, 1), (0, 0), (44, 10)]
            .into_iter()
            .for_each(|(at, size)| notes.write(at, size));
        let Written { memory: all, .. } = notes.finish(vec![1], &memory);
        let all: Vec<_> = all.into_iter().map(|(at, bytes)| (at, bytes.0.len())).collect();
        assert_eq!(all, [(10, 4), (40, 14)]);
    }

    #[test]
    fn another_call_ends_the_replay() {
        let called = |name: &str| Effect::Called {
            name: name.into(),
            params: Vec::new(),
            result: Ok(Written::default()),
        };
        let tape = Shared::replaying(VecDeque::from([(0, called("a")), (3, called("b"))]));
        let ask = |name: &str| {
            let (wanted, asked) = (called(name), || format!("a call of `{name}`"));
            tape.lock().expect(asked, |next| (*next == wanted).then_some(()))
        };
        tape.lock().allow(2);
        ask("a").unwrap();
        assert!(tape.lock().peek().is_none());
        tape.lock().allow(4);
        let problem = ask("c").unwrap_err().to_string();
        assert!(problem.contains("a call of `c`, but the journal has a call of `b`"), "{problem}");
        assert!(ask("b").unwrap_err().is::<ImportFailed>());
    }
}
