//! What a session that isn't running code waits for.

use abel_session::{Interrupter, Session};
use rustyline::Result as Line;
use serde_json::{Map, Value};
use std::net::TcpStream;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{Receiver, Sender, channel};
use std::sync::{Arc, Mutex};

pub enum Event {
    /// The user typed something.
    Line(Line<String>),
    /// An editor connected, whose number this is.
    Connected(u64, TcpStream),
    Request(u64, Map<String, Value>),
    Gone(u64),
    /// A task failed.
    Failure,
}

/// Reports events from other threads.
#[derive(Clone)]
pub struct Bell {
    sender: Sender<Event>,
    shared: Arc<Shared>,
    interrupter: Interrupter,
}

#[derive(Default)]
struct Shared {
    /// Whether the session only lets tasks go on. If it runs a form, waking it would stop that.
    is_idle: Mutex<bool>,
    /// Whether there is an event.
    is_ready: AtomicBool,
}

impl Bell {
    pub fn ring(&self, event: Event) {
        // Nobody listens at the end.
        let _ = self.sender.send(event);
        let is_idle = self.shared.is_idle.lock().unwrap();
        if *is_idle {
            self.shared.is_ready.store(true, Ordering::SeqCst);
            self.interrupter.wake();
        }
    }
}

pub struct Events {
    receiver: Receiver<Event>,
    bell: Bell,
}

impl Events {
    pub fn new(interrupter: Interrupter) -> Self {
        let (sender, receiver) = channel();
        Self { receiver, bell: Bell { sender, shared: Arc::default(), interrupter } }
    }

    pub fn bell(&self) -> Bell {
        self.bell.clone()
    }

    /// Waits for the next event, while tasks go on.
    pub fn next(&self, session: &mut Session) -> Event {
        let shared = &self.bell.shared;
        if session.has_tasks() {
            *shared.is_idle.lock().unwrap() = true;
            shared.is_ready.store(false, Ordering::SeqCst);
            // One that came before isn't announced any more.
            let event = self.receiver.try_recv();
            if event.is_err() {
                session.run_tasks_until_failure(&shared.is_ready);
            }
            *shared.is_idle.lock().unwrap() = false;
            if let Ok(event) = event {
                return event;
            }
        }
        if session.has_task_failures() {
            return Event::Failure;
        }
        // There is one, or no task can go on until there is.
        self.receiver.recv().expect("this has a sender itself")
    }
}
