//! What happened in a session, in order.

use crate::event::{Event, Position, What};
use crate::files::Files;
use std::collections::VecDeque;
use std::time::{SystemTime, UNIX_EPOCH};

/// How many bytes of events stay in memory.
pub const KEPT: usize = 64 << 20;

/// The events of a session. Old ones are dropped from memory once there are too many.
pub(crate) struct Log {
    events: VecDeque<Event>,
    size: usize,
    limit: usize,
    last: Position,
    /// The last one that is no longer there.
    dropped: Position,
    files: Option<Files>,
}

impl Log {
    pub fn new(limit: usize) -> Self {
        Self { events: VecDeque::new(), size: 0, limit, last: 0, dropped: 0, files: None }
    }

    pub fn last(&self) -> Position {
        self.last
    }

    /// Gives an event its position and keeps it. Returns what is wrong if it can't be written, after
    /// which no others are.
    pub fn add(&mut self, event: &mut Event) -> Option<String> {
        self.last += 1;
        event.position = Some(self.last);
        let time = SystemTime::now().duration_since(UNIX_EPOCH).unwrap_or_default();
        event.time = time.as_millis() as u64;
        self.size += event.size();
        self.events.push_back(event.clone());
        if self.size > self.limit {
            self.shrink();
        }
        let error = self.files.as_mut()?.write(event).err()?;
        self.files = None;
        Some(format!("the log can't be written any more: {error}"))
    }

    /// Writes something else to the files. Returns what is wrong if that isn't possible.
    pub fn write(
        &mut self,
        write: impl FnOnce(&mut Files) -> std::io::Result<()>,
    ) -> Option<String> {
        let error = write(self.files.as_mut()?).err()?;
        self.files = None;
        Some(format!("the log can't be written any more: {error}"))
    }

    /// Gives the next event the position after this one.
    pub fn skip_to(&mut self, last: Position) {
        self.last = self.last.max(last);
    }

    /// Drops output first, because it can be large and nothing else follows from it.
    fn shrink(&mut self) {
        let goal = self.limit / 4 * 3;
        let mut dropped = self.dropped;
        self.events.retain(|event| {
            let stays = self.size <= goal || !matches!(event.what, What::Output(..));
            if !stays {
                self.size -= event.size();
                dropped = dropped.max(event.position.unwrap());
            }
            stays
        });
        while self.size > goal
            && let Some(event) = self.events.pop_front()
        {
            self.size -= event.size();
            dropped = dropped.max(event.position.unwrap());
        }
        self.dropped = dropped;
    }

    /// The events after a position, and whether all of them are still there.
    pub fn after(&self, position: Position) -> (impl Iterator<Item = &Event>, bool) {
        let start = self.events.partition_point(|event| event.position.unwrap() <= position);
        (self.events.range(start..), position >= self.dropped)
    }

    /// Also writes all events to files, those that there are first.
    pub fn write_to(&mut self, mut files: Files) -> std::io::Result<()> {
        self.events.iter().try_for_each(|event| files.write(event))?;
        self.files = Some(files);
        Ok(())
    }

    pub fn files(&mut self) -> Option<&mut Files> {
        self.files.as_mut()
    }
}

#[cfg(test)]
mod tests {
    use super::Log;
    use crate::event::{Event, Stream, What};

    #[test]
    fn output_is_dropped_first() {
        let mut log = Log::new(20_000);
        let mut add = |what| log.add(&mut Event::new(None, what));
        add(What::NoHandler);
        add(What::Output(Stream::Output, "x".repeat(10_000)));
        add(What::NoHandler);
        add(What::Output(Stream::Output, "y".repeat(8_000)));
        let positions = |log: &Log, after| {
            let (events, is_complete) = log.after(after);
            (events.map(|event| event.position.unwrap()).collect::<Vec<_>>(), is_complete)
        };
        assert_eq!(positions(&log, 0), (vec![1, 3, 4], false));
        // Whoever saw the one that is gone misses nothing.
        assert_eq!(positions(&log, 2), (vec![3, 4], true));
        assert_eq!(positions(&log, 4), (vec![], true));
        for _ in 0..50 {
            log.add(&mut Event::new(None, What::NoHandler));
        }
        let (all, is_complete) = positions(&log, 4);
        assert!(!is_complete && all.len() < 20 && all.last() == Some(&54), "{all:?}");
    }
}
