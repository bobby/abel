//! Keeps events for a client on another thread, so that the session never waits for it.

use crate::client::Listener;
use crate::event::{Event, What};
use std::collections::VecDeque;
use std::sync::{Arc, Condvar, Mutex};

/// How many bytes of events a client can be behind.
pub const LIMIT: usize = 64 << 20;
/// What an event counts for, besides the text that a program wrote.
const EVENT: usize = 1 << 10;
/// Output is put together up to this size.
const PIECE: usize = 64 << 10;

#[derive(Default)]
struct Shared {
    state: Mutex<State>,
    changed: Condvar,
}

#[derive(Default)]
struct State {
    events: VecDeque<Event>,
    size: usize,
    /// Nothing is added any more.
    is_closed: bool,
}

/// The side that the engine fills.
pub struct Queue {
    shared: Arc<Shared>,
    limit: usize,
}

/// The side that the client reads.
pub struct Events(Arc<Shared>);

/// A client that is further behind than `limit` is disconnected.
pub fn queue(limit: usize) -> (Queue, Events) {
    let shared = Arc::<Shared>::default();
    (Queue { shared: shared.clone(), limit }, Events(shared))
}

fn size(event: &Event) -> usize {
    match &event.what {
        What::Output(_, text) => EVENT + text.len(),
        _ => EVENT,
    }
}

impl Listener for Queue {
    fn hear(&mut self, event: Event) -> bool {
        let mut state = self.shared.state.lock().unwrap();
        if state.is_closed {
            return false;
        }
        // Programs often write a few characters at a time.
        if let What::Output(stream, text) = &event.what
            && let Some(Event { request, what: What::Output(last, all) }) = state.events.back_mut()
            && (&*request, &*last) == (&event.request, stream)
            && all.len() + text.len() <= PIECE
        {
            all.push_str(text);
            state.size += text.len();
        } else {
            state.size += size(&event);
            state.events.push_back(event);
        }
        if state.size > self.limit {
            // The client would miss some, so it gets none of them.
            *state = State { is_closed: true, ..State::default() };
        }
        self.shared.changed.notify_one();
        !state.is_closed
    }
}

impl Drop for Queue {
    fn drop(&mut self) {
        self.shared.state.lock().unwrap().is_closed = true;
        self.shared.changed.notify_one();
    }
}

impl Iterator for Events {
    type Item = Event;

    /// Waits for the next event. There is none once the client is disconnected.
    fn next(&mut self) -> Option<Event> {
        let state = self.0.state.lock().unwrap();
        let waits = |state: &mut State| state.events.is_empty() && !state.is_closed;
        let mut state = self.0.changed.wait_while(state, waits).unwrap();
        let event = state.events.pop_front()?;
        state.size -= size(&event);
        Some(event)
    }
}

impl Drop for Events {
    fn drop(&mut self) {
        *self.0.state.lock().unwrap() = State { is_closed: true, ..State::default() };
    }
}
