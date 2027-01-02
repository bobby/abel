//! How other threads reach the engine.

use crate::event::{Event, Position};
use crate::hub::{Cause, Now};
use crate::request::Request;
use crate::shadow::Report;
use abel_session::Interrupter;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::mpsc::Sender;
use std::sync::{Arc, Mutex};

/// Gets the events of a client, on the engine's thread. The session waits for it.
pub trait Listener: Send {
    /// Returns whether the client still listens.
    fn hear(&mut self, event: Event) -> bool;

    /// What the owner's programs read, as `abel_session::standard::Source` does. The session's input is
    /// that of its owner, and by default there is none.
    fn input(&mut self, _count: usize) -> Option<std::io::Result<Vec<u8>>> {
        Some(Ok(Vec::new()))
    }

    /// The engine has nothing more to say until something happens. `namespace` is the client's.
    fn rest(&mut self, _namespace: &str) {}
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    /// The one who started the session, such as the terminal. Other clients start in its namespace.
    /// Its programs can read its input. The session ends when it leaves.
    Owner,
    Guest,
}

pub(crate) enum Message {
    Joined(u64, Role),
    Request(u64, Request),
    Left(u64),
    /// The shadow has something to say.
    Shadow(Report),
}

/// Lets clients in, from any thread.
#[derive(Clone)]
pub struct Door {
    pub(crate) sender: Sender<Message>,
    pub(crate) shared: Arc<Shared>,
    pub(crate) now: Now,
    pub(crate) interrupter: Interrupter,
}

#[derive(Default)]
pub(crate) struct Shared {
    /// Whether the session only lets tasks go on. If it runs a form, waking it would stop that.
    pub is_idle: Mutex<bool>,
    /// Whether there is a message.
    pub is_ready: AtomicBool,
    clients: AtomicU64,
}

impl Door {
    pub fn join(&self, role: Role, listener: impl Listener + 'static) -> Client {
        let id = self.shared.clients.fetch_add(1, Ordering::SeqCst);
        self.now.hub.lock().unwrap().join(id, Box::new(listener));
        if role == Role::Owner {
            *self.now.owner.lock().unwrap() = Some(id);
        }
        self.send(Message::Joined(id, role));
        Client { id, door: self.clone() }
    }

    pub(crate) fn send(&self, message: Message) {
        // Nobody listens at the end.
        let _ = self.sender.send(message);
        let is_idle = self.shared.is_idle.lock().unwrap();
        if *is_idle {
            self.shared.is_ready.store(true, Ordering::SeqCst);
            self.interrupter.wake();
        }
    }
}

/// Sends requests. Dropping it leaves the session.
pub struct Client {
    id: u64,
    door: Door,
}

impl Client {
    /// Its number in events.
    pub fn id(&self) -> u64 {
        self.id
    }

    /// From now on, the client hears what all clients do, and first what happened after a position.
    /// This doesn't wait for its turn. Without a position, it hears only what is new.
    pub fn subscribe(&self, request: impl Into<String>, after: Option<Position>) {
        let cause = Cause { client: self.id, request: request.into() };
        self.door.now.hub.lock().unwrap().subscribe(&cause, after);
    }

    /// Requests of all clients are done one after the other.
    pub fn send(&self, request: Request) {
        self.door.send(Message::Request(self.id, request));
    }

    /// Stops what this client is evaluating. This doesn't wait for its turn.
    pub fn interrupt(&self) {
        let running = self.door.now.running.lock().unwrap();
        if running.as_ref().is_some_and(|cause| cause.client == self.id) {
            self.door.interrupter.interrupt();
        }
    }
}

impl Drop for Client {
    fn drop(&mut self) {
        self.door.send(Message::Left(self.id));
    }
}
