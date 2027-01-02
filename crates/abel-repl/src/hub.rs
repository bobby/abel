//! Brings events to the log and to clients.

use crate::client::Listener;
use crate::event::{Answer, Event, Position, What};
use crate::files::Files;
use crate::log::{KEPT, Log};
use abel_compiler::Revision;
use abel_session::Interrupter;
use abel_session::standard::Source;
use std::collections::BTreeMap;
use std::io::Write;
use std::sync::{Arc, Mutex};

/// A request, and the client that sent it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Cause {
    pub client: u64,
    pub request: String,
}

struct Ear {
    listener: Box<dyn Listener>,
    /// Whether it hears what others do.
    is_subscribed: bool,
}

pub(crate) struct Hub {
    pub log: Log,
    /// The last change of definitions.
    pub revision: Revision,
    /// The branch that the session is in.
    pub branch: u32,
    ears: BTreeMap<u64, Ear>,
}

impl Default for Hub {
    fn default() -> Self {
        Self { log: Log::new(KEPT), revision: 0, branch: 1, ears: BTreeMap::new() }
    }
}

impl Hub {
    pub fn join(&mut self, id: u64, listener: Box<dyn Listener>) {
        self.ears.insert(id, Ear { listener, is_subscribed: false });
    }

    pub fn leave(&mut self, id: u64) {
        self.ears.remove(&id);
    }

    /// Logs an event, and brings it to those who should know. Returns whether the client that caused it
    /// still listens.
    pub fn log(&mut self, cause: Option<&Cause>, what: What) -> bool {
        let mut event = self.event(cause, what);
        let problem = self.log.add(&mut event);
        let listens = self.deliver(&event);
        if let Some(problem) = problem {
            self.log(None, What::LogFailed(problem));
        }
        listens
    }

    /// Writes something to the files of the log that isn't an event.
    pub fn write(&mut self, write: impl FnOnce(&mut Files) -> std::io::Result<()>) {
        if let Some(problem) = self.log.write(write) {
            self.log(None, What::LogFailed(problem));
        }
    }

    fn event(&self, cause: Option<&Cause>, what: What) -> Event {
        Event { branch: self.branch, ..Event::new(cause, what) }
    }

    fn deliver(&mut self, event: &Event) -> bool {
        let mut listens = true;
        for (id, ear) in &mut self.ears {
            let is_own = event.client == Some(*id);
            let is_wanted = (is_own || event.client.is_none()) && !event.what.is_record();
            if is_wanted || ear.is_subscribed {
                let still = ear.listener.hear(event.clone());
                listens &= still || !is_own;
            }
        }
        listens
    }

    /// Tells only the client that caused it, because nothing has happened.
    pub fn tell(&mut self, cause: &Cause, what: What) {
        let event = self.event(Some(cause), what);
        if let Some(ear) = self.ears.get_mut(&cause.client) {
            ear.listener.hear(event);
        }
    }

    /// Tells all that don't know it from an event in the log, which `client` caused.
    pub fn tell_others(&mut self, client: u64, what: &What) {
        let event = self.event(None, what.clone());
        let others = self.ears.iter_mut().filter(|(id, ear)| **id != client && !ear.is_subscribed);
        others.for_each(|(_, ear)| _ = ear.listener.hear(event.clone()));
    }

    /// Tells some clients, except for those that know it from the log.
    pub fn tell_these(&mut self, clients: &[u64], what: &What) {
        let event = self.event(None, what.clone());
        let others = self.ears.iter_mut();
        let others = others.filter(|(id, ear)| clients.contains(id) && !ear.is_subscribed);
        others.for_each(|(_, ear)| _ = ear.listener.hear(event.clone()));
    }

    /// Brings a client all events after a position, old ones now and the others as they come. Its
    /// request is answered first.
    pub fn subscribe(&mut self, cause: &Cause, after: Option<Position>) {
        let Some(ear) = self.ears.get_mut(&cause.client) else { return };
        ear.is_subscribed = true;
        let last = self.log.last();
        let (old, is_complete) = self.log.after(after.unwrap_or(last));
        let answer =
            Answer::Subscribed { client: cause.client, revision: self.revision, last, is_complete };
        ear.listener.hear(Event::new(Some(cause), What::Done(Ok(answer))));
        for event in old {
            if !ear.listener.hear(event.clone()) {
                return;
            }
        }
    }

    pub fn rest(&mut self, id: u64, namespace: &str) {
        if let Some(ear) = self.ears.get_mut(&id) {
            ear.listener.rest(namespace);
        }
    }
}

/// What the engine and its clients share about what happens now.
#[derive(Clone)]
pub(crate) struct Now {
    pub hub: Arc<Mutex<Hub>>,
    /// The request that is running.
    pub running: Arc<Mutex<Option<Cause>>>,
    /// The client whose input is that of the session.
    pub owner: Arc<Mutex<Option<u64>>>,
}

/// Makes events of what programs write, for whoever started them.
pub(crate) struct Output {
    pub now: Now,
    pub stream: crate::event::Stream,
    /// The start of a character whose end hasn't been written.
    pub rest: Vec<u8>,
    pub interrupter: Interrupter,
}

impl Write for Output {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.rest.extend(bytes);
        let whole = match std::str::from_utf8(&self.rest) {
            Err(error) if error.error_len().is_none() => error.valid_up_to(),
            _ => self.rest.len(),
        };
        let text: Vec<u8> = self.rest.drain(..whole).collect();
        if !text.is_empty() {
            let text = String::from_utf8_lossy(&text).into_owned();
            let cause = self.now.running.lock().unwrap().clone();
            let what = What::Output(self.stream, text);
            if !self.now.hub.lock().unwrap().log(cause.as_ref(), what) {
                // Nobody could stop a program that writes forever.
                self.interrupter.interrupt();
            }
        }
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// The input of the owner. What others start sees the end of it.
pub(crate) struct Input {
    pub now: Now,
    /// What was read and is for later, because programs get a line at a time. What they don't use
    /// would be lost for others.
    pub rest: Mutex<Vec<u8>>,
}

impl Source for Input {
    fn read(&self, count: usize) -> Option<std::io::Result<Vec<u8>>> {
        let end = Some(Ok(Vec::new()));
        let Some(owner) = *self.now.owner.lock().unwrap() else { return end };
        if self.now.running.lock().unwrap().as_ref().is_some_and(|cause| cause.client != owner) {
            return end;
        }
        let mut rest = self.rest.lock().unwrap();
        if rest.is_empty() {
            let mut hub = self.now.hub.lock().unwrap();
            let Some(ear) = hub.ears.get_mut(&owner) else { return end };
            match ear.listener.input(count)? {
                Ok(bytes) => *rest = bytes,
                error => return Some(error),
            }
        }
        let line = rest.iter().position(|byte| *byte == b'\n').map_or(rest.len(), |at| at + 1);
        Some(Ok(rest.drain(..line.min(count)).collect()))
    }
}
