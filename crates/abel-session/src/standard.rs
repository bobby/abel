//! The standard streams of a session.
//!
//! A component uses those of WASI, which are asynchronous. In a session the same code calls
//! these functions, which are always done at once.

use std::io::{ErrorKind, Read, Write};
use wasmtime::{Memory, Result, StoreContextMut, Val};

/// What the results of the canonical ABI's reads and writes say, besides a count.
const CLOSED: u32 = 1;

pub struct Streams {
    pub output: Box<dyn Write + Send>,
    pub error: Box<dyn Write + Send>,
    pub input: Input,
}

pub enum Input {
    /// That of this process. An interrupt ends waiting for it.
    Process,
    Other(Box<dyn Read + Send>),
}

impl Default for Streams {
    fn default() -> Self {
        Self {
            output: Box::new(std::io::stdout()),
            error: Box::new(std::io::stderr()),
            input: Input::Process,
        }
    }
}

impl Input {
    fn read(&mut self, bytes: &mut [u8], is_interrupted: &dyn Fn() -> bool) -> Result<usize> {
        loop {
            let result = match self {
                Input::Other(input) => input.read(bytes),
                Input::Process => read_process(bytes, is_interrupted),
            };
            return match result {
                Err(e) if e.kind() == ErrorKind::Interrupted && is_interrupted() => {
                    Err(wasmtime::Trap::Interrupt.into())
                }
                Err(e) if e.kind() == ErrorKind::Interrupted => continue,
                // Like the end of the input, there is nothing more to come.
                Err(_) => Ok(0),
                Ok(count) => Ok(count),
            };
        }
    }
}

/// Reads without a buffer, because the prompt reads from the same terminal.
#[cfg(unix)]
fn read_process(bytes: &mut [u8], is_interrupted: &dyn Fn() -> bool) -> std::io::Result<usize> {
    use rustix::event::{PollFd, PollFlags, Timespec, poll};
    let input = rustix::stdio::stdin();
    let pause = Timespec { tv_sec: 0, tv_nsec: 50_000_000 };
    while poll(&mut [PollFd::new(&input, PollFlags::IN)], Some(&pause))? == 0 {
        if is_interrupted() {
            return Err(ErrorKind::Interrupted.into());
        }
    }
    Ok(rustix::io::read(input, bytes)?)
}

#[cfg(not(unix))]
fn read_process(bytes: &mut [u8], _: &dyn Fn() -> bool) -> std::io::Result<usize> {
    std::io::stdin().read(bytes)
}

impl Streams {
    fn write(&mut self, bytes: &[u8], is_error: bool) -> u32 {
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
        is_interrupted: &dyn Fn() -> bool,
    ) -> Result<Option<Val>> {
        let word = |i: usize| params[i].unwrap_i32() as u32;
        let (memory, store) = memory;
        let result = match name {
            "output_open" | "input_open" => params.first().map_or(1, |_| 1 + word(0)),
            "output_write" => {
                // The result has no room for a larger count.
                let count = word(1).min(u32::MAX >> 4) as usize;
                let bytes =
                    memory.data(&store).get(word(0) as usize..).and_then(|b| b.get(..count));
                self.write(bytes.ok_or(wasmtime::Trap::MemoryOutOfBounds)?, word(2) == 2)
            }
            "output_close" => return Ok(None),
            "input_read" => {
                let count = params[2].unwrap_i64() as usize;
                let bytes = memory.data_mut(store).get_mut(word(0) as usize..);
                let bytes = bytes.and_then(|bytes| bytes.get_mut(..count));
                match self
                    .input
                    .read(bytes.ok_or(wasmtime::Trap::MemoryOutOfBounds)?, is_interrupted)?
                {
                    0 => CLOSED,
                    count => (count as u32) << 4,
                }
            }
            "can_wait_here" => 1,
            _ => unreachable!("nothing has to wait for these streams"),
        };
        Ok(Some(Val::I32(result as i32)))
    }
}
