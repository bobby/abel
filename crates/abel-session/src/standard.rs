//! The standard streams of a session.
//!
//! A component uses those of WASI, which are asynchronous. In a session the same code calls
//! these functions. Writing is always done at once, and reading is if anything is there.

use std::io::{ErrorKind, Read, Write};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;
use wasmtime::{Memory, Result, StoreContextMut, Val};

/// What the results of the canonical ABI's reads and writes say, besides a count.
const CLOSED: u32 = 1;
const CANCELLED: u32 = 2;
/// Nothing has happened yet.
pub const BLOCKED: u32 = u32::MAX;

/// What a read returns at the end of input. More can come later, such as for somebody else.
pub const ENDED: u32 = 3;

/// The number of the stream from standard input, which no other stream has.
pub const INPUT: u32 = 1;
/// How many bytes are read at most.
pub const ROOM: usize = 4096;
/// How long a read waits before it looks again.
pub const PAUSE: Duration = Duration::from_millis(10);

/// `?` found this failure at the prompt.
#[derive(Debug)]
pub struct Stopped(pub String);

impl std::fmt::Display for Stopped {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "this failed with `{}`", self.0)
    }
}

impl std::error::Error for Stopped {}

pub struct Streams {
    pub output: Box<dyn Write + Send>,
    pub error: Box<dyn Write + Send>,
    pub input: Input,
}

pub enum Input {
    /// What comes while the session does something else, by default that of this process.
    Process(Ready),
    Other(Box<dyn Read + Send>),
}

impl Default for Streams {
    fn default() -> Self {
        Self {
            output: Box::new(std::io::stdout()),
            error: Box::new(std::io::stderr()),
            input: Input::Process(Ready::default()),
        }
    }
}

impl Streams {
    /// Nothing is read, and what is written is gone.
    pub(crate) fn none() -> Self {
        Self {
            output: Box::new(std::io::sink()),
            error: Box::new(std::io::sink()),
            input: Input::Other(Box::new(std::io::empty())),
        }
    }
}

impl Input {
    /// Reads what is there. Returns `None` if nothing is yet.
    fn read(&mut self, count: usize) -> Option<std::io::Result<Vec<u8>>> {
        match self {
            Input::Other(input) => {
                let mut bytes = vec![0; count];
                Some(retry(|| input.read(&mut bytes)).map(|count| {
                    bytes.truncate(count);
                    bytes
                }))
            }
            Input::Process(ready) => ready.read(count),
        }
    }
}

fn retry(mut action: impl FnMut() -> std::io::Result<usize>) -> std::io::Result<usize> {
    loop {
        match action() {
            Err(e) if e.kind() == ErrorKind::Interrupted => {}
            result => return result,
        }
    }
}

/// Where input comes from.
pub trait Source: Send + Sync {
    /// Reads what is there, at most `count` bytes, without waiting. Returns `None` if nothing is yet,
    /// and no bytes at the end.
    fn read(&self, count: usize) -> Option<std::io::Result<Vec<u8>>>;
}

/// Input that may not be there yet.
#[derive(Clone)]
pub struct Ready {
    /// Whether the prompt reads from the same terminal now, so that nothing else may.
    pub at_prompt: Arc<AtomicBool>,
    pub source: Arc<dyn Source>,
}

impl Default for Ready {
    fn default() -> Self {
        Self::new(Arc::new(Process))
    }
}

impl Ready {
    pub fn new(source: Arc<dyn Source>) -> Self {
        Self { at_prompt: Arc::default(), source }
    }

    pub fn read(&self, count: usize) -> Option<std::io::Result<Vec<u8>>> {
        if self.at_prompt.load(Ordering::SeqCst) {
            return None;
        }
        self.source.read(count)
    }
}

/// The standard input of this process.
pub struct Process;

impl Source for Process {
    /// This has no buffer because of the prompt.
    fn read(&self, count: usize) -> Option<std::io::Result<Vec<u8>>> {
        if !is_ready() {
            return None;
        }
        let mut bytes = vec![0; count];
        Some(retry(|| read_process(&mut bytes)).map(|count| {
            bytes.truncate(count);
            bytes
        }))
    }
}

#[cfg(unix)]
fn is_ready() -> bool {
    use rustix::event::{PollFd, PollFlags, Timespec, poll};
    let input = rustix::stdio::stdin();
    let now = Timespec { tv_sec: 0, tv_nsec: 0 };
    // A read explains a failure.
    poll(&mut [PollFd::new(&input, PollFlags::IN)], Some(&now)) != Ok(0)
}

#[cfg(unix)]
fn read_process(bytes: &mut [u8]) -> std::io::Result<usize> {
    Ok(rustix::io::read(rustix::stdio::stdin(), bytes)?)
}

/// Elsewhere, reading stops the whole session.
#[cfg(not(unix))]
fn is_ready() -> bool {
    true
}

#[cfg(not(unix))]
fn read_process(bytes: &mut [u8]) -> std::io::Result<usize> {
    std::io::stdin().read(bytes)
}

impl Streams {
    pub(crate) fn write(&mut self, bytes: &[u8], is_error: bool) -> u32 {
        let to = if is_error { &mut self.error } else { &mut self.output };
        match to.write_all(bytes).and_then(|()| to.flush()) {
            Ok(()) => (bytes.len() as u32) << 4,
            Err(_) => CLOSED,
        }
    }

    /// Does what one of the runtime's functions for these streams does. `name` is that of
    /// `Standard::name`.
    pub fn call<T>(
        &mut self,
        name: &str,
        params: &[Val],
        memory: (Memory, StoreContextMut<'_, T>),
    ) -> Result<Option<Val>> {
        let word = |i: usize| params[i].unwrap_i32() as u32;
        let (memory, store) = memory;
        let result = match name {
            "output_open" | "input_open" => params.first().map_or(INPUT, |_| 1 + word(0)),
            "output_write" => {
                // The result has no room for a larger count.
                let count = word(1).min(u32::MAX >> 4) as usize;
                let bytes =
                    memory.data(&store).get(word(0) as usize..).and_then(|b| b.get(..count));
                self.write(bytes.ok_or(wasmtime::Trap::MemoryOutOfBounds)?, word(2) == 2)
            }
            "output_close" => return Ok(None),
            "stop_here" => {
                let all = memory.data(&store).get(word(0) as usize..);
                let bytes = all.and_then(|bytes| bytes.get(..word(1) as usize));
                let bytes = bytes.ok_or(wasmtime::Trap::MemoryOutOfBounds)?;
                return Err(Stopped(String::from_utf8_lossy(bytes).into_owned()).into());
            }
            "input_read" => match self.input.read(ROOM) {
                Some(read) => store_input(memory.data_mut(store), word(0), &read)?,
                None => BLOCKED,
            },
            "input_cancel" => CANCELLED,
            "can_wait_here" => 1,
            // Writes are over at once, so an interrupt came before the program took note of this one.
            // What it was writing is given up.
            "poll_here" | "wait_here" => CLOSED,
            _ => unreachable!("nothing has to wait for these streams"),
        };
        Ok(Some(Val::I32(result as i32)))
    }
}

/// Puts what was read into memory. Returns what the canonical ABI does, except at the end. A failure
/// is like the end.
pub fn store_input(memory: &mut [u8], to: u32, read: &std::io::Result<Vec<u8>>) -> Result<u32> {
    let Some(bytes) = read.as_ref().ok().filter(|bytes| !bytes.is_empty()) else {
        return Ok(ENDED);
    };
    let room = memory.get_mut(to as usize..).and_then(|room| room.get_mut(..bytes.len()));
    room.ok_or(wasmtime::Trap::MemoryOutOfBounds)?.copy_from_slice(bytes);
    Ok((bytes.len() as u32) << 4)
}
