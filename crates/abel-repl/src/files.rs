//! A log in the files of a directory: `log.jsonl` has an event in each line, and `blobs` what is too
//! large for that, by its hash.

use crate::branches::Move;
use crate::event::{Event, What};
use abel_session::journal::Effect;
use abel_session::packed::Packed;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::fs::{DirBuilder, File, OpenOptions};
use std::io::{ErrorKind, Result, Write};
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

/// Where logs are, in the directory of a project.
pub const DIRECTORY: &str = ".abel/sessions";
const EVENTS: &str = "log.jsonl";
const BLOBS: &str = "blobs";

/// How long a line can be before its content is kept as a blob.
const LONG: usize = 4096;

/// What a log with effects has besides events.
#[derive(Serialize, Deserialize)]
enum Line<E, P> {
    Effect(E),
    Move(Move),
    Packed(P),
    /// One of these lines, by the hash of its text.
    Blob(String),
}

/// Something in a log.
#[derive(Debug)]
pub(crate) enum Item {
    Event(Event),
    Effect(Effect),
    Move(Move),
    Packed(Box<Packed>),
}

pub(crate) struct Files {
    directory: PathBuf,
    events: File,
}

/// Makes a directory that only this user can read, unless it is there.
fn make_private(path: &Path) -> Result<()> {
    let mut builder = DirBuilder::new();
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
    match builder.create(path) {
        Err(e) if e.kind() == ErrorKind::AlreadyExists => Ok(()),
        result => result,
    }
}

/// Makes a file that only this user can read, unless it is there.
fn new_private(path: &Path) -> Result<File> {
    let mut options = OpenOptions::new();
    options.append(true).create_new(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
    options.open(path)
}

impl Files {
    /// Starts a log for a session of a project. Its name sorts by time.
    pub fn new(project: &Path) -> Result<Self> {
        let all = project.join(DIRECTORY);
        let parent = all.parent().expect("it has two parts");
        make_private(parent)?;
        make_private(&all)?;
        // What was typed and printed must not get into version control.
        match new_private(&parent.join(".gitignore")) {
            Ok(mut file) => file.write_all(b"*\n")?,
            Err(e) if e.kind() == ErrorKind::AlreadyExists => {}
            Err(e) => return Err(e),
        }
        let directory = all.join(format!("{}-{}", now(), std::process::id()));
        make_private(&directory)?;
        make_private(&directory.join(BLOBS))?;
        let events = new_private(&directory.join(EVENTS))?;
        Ok(Self { directory, events })
    }

    pub fn directory(&self) -> &Path {
        &self.directory
    }

    /// Writes a line at once, so that it is there if the process is killed.
    pub fn write(&mut self, event: &Event) -> Result<()> {
        self.write_line(serde_json::to_vec(event)?)
    }

    fn write_line(&mut self, mut line: Vec<u8>) -> Result<()> {
        line.push(b'\n');
        self.events.write_all(&line)
    }

    fn write_other(&mut self, line: &Line<&Effect, &Packed>) -> Result<()> {
        let mut text = serde_json::to_vec(line)?;
        if text.len() > LONG {
            let hash = self.keep(&text)?;
            text = serde_json::to_vec(&Line::<&Effect, &Packed>::Blob(hash))?;
        }
        self.write_line(text)
    }

    pub fn write_effect(&mut self, effect: &Effect) -> Result<()> {
        self.write_other(&Line::Effect(effect))
    }

    pub fn write_move(&mut self, one: &Move) -> Result<()> {
        self.write_other(&Line::Move(one.clone()))
    }

    pub fn write_packed(&mut self, packed: &Packed) -> Result<()> {
        self.write_other(&Line::Packed(packed))
    }

    /// Keeps some bytes, and returns their hash.
    pub fn keep(&mut self, bytes: &[u8]) -> Result<String> {
        let hash: String = Sha256::digest(bytes).iter().map(|byte| format!("{byte:02x}")).collect();
        match new_private(&self.directory.join(BLOBS).join(&hash)) {
            Ok(mut file) => file.write_all(bytes)?,
            Err(e) if e.kind() == ErrorKind::AlreadyExists => {}
            Err(e) => return Err(e),
        }
        Ok(hash)
    }
}

/// The time as `20270101-154530`, in UTC.
fn now() -> String {
    let seconds = SystemTime::now().duration_since(UNIX_EPOCH).unwrap_or_default().as_secs();
    let (days, rest) = ((seconds / 86400) as i64, seconds % 86400);
    let (year, month, day) = date(days);
    format!("{year:04}{month:02}{day:02}-{:02}{:02}{:02}", rest / 3600, rest / 60 % 60, rest % 60)
}

/// The date that is some days after 1970-01-01. Years start in March here, so that a leap day is the
/// last day of one.
fn date(days: i64) -> (i64, i64, i64) {
    let days = days + 719_468;
    let (era, day) = (days / 146_097, days % 146_097);
    let year = (day - day / 1460 + day / 36_524 - day / 146_096) / 365;
    let day = day - (365 * year + year / 4 - year / 100);
    let month = (5 * day + 2) / 153;
    let (day, month) = (day - (153 * month + 2) / 5 + 1, (month + 2) % 12 + 1);
    (era * 400 + year + i64::from(month <= 2), month, day)
}

/// The directory of the last log that was started in a project.
pub fn last_log(project: &Path) -> Result<Option<PathBuf>> {
    let all = match std::fs::read_dir(project.join(DIRECTORY)) {
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(None),
        all => all?,
    };
    let all = all.map(|entry| entry.map(|entry| entry.path())).collect::<Result<Vec<_>>>()?;
    Ok(all.into_iter().filter(|path| path.join(EVENTS).is_file()).max())
}

/// Reads the events of a log. The last line can be incomplete if the process was killed, and is left
/// out then.
pub fn read_log(directory: &Path) -> Result<Vec<Event>> {
    let is_event = |line: &&[u8]| line.starts_with(EVENT);
    read_lines(directory, |lines| {
        lines.filter(is_event).map(|line| Ok(serde_json::from_slice(line)?)).collect()
    })
}

/// How the line of an event starts.
const EVENT: &[u8] = b"{\"position\"";

/// The same with everything else that is in the log.
pub(crate) fn read_all(directory: &Path) -> Result<Vec<Item>> {
    let read = |line: &[u8]| {
        if line.starts_with(EVENT) {
            return Ok(Item::Event(serde_json::from_slice(line)?));
        }
        let mut found = serde_json::from_slice(line)?;
        if let Line::Blob(hash) = &found {
            found = serde_json::from_slice(&read_blob(directory, hash)?)?;
        }
        Ok(match found {
            Line::Effect(effect) => Item::Effect(effect),
            Line::Move(one) => Item::Move(one),
            Line::Packed(packed) => Item::Packed(Box::new(packed)),
            Line::Blob(_) => return Err(ErrorKind::InvalidData.into()),
        })
    };
    read_lines(directory, |lines| lines.map(read).collect())
}

/// What was kept with this hash.
pub(crate) fn read_blob(directory: &Path, hash: &str) -> Result<Vec<u8>> {
    if !hash.bytes().all(|byte| byte.is_ascii_hexdigit()) {
        return Err(ErrorKind::InvalidData.into());
    }
    std::fs::read(directory.join(BLOBS).join(hash))
}

fn read_lines<T>(
    directory: &Path,
    read: impl FnOnce(&mut dyn Iterator<Item = &[u8]>) -> Result<T>,
) -> Result<T> {
    let text = std::fs::read(directory.join(EVENTS))?;
    let whole = text.iter().rposition(|byte| *byte == b'\n').map_or(0, |end| end + 1);
    read(&mut text[..whole].split(|byte| *byte == b'\n').filter(|line| !line.is_empty()))
}

/// The form or file whose end isn't known, because the process ended first. It can have had effects.
pub fn unfinished(events: &[Event]) -> Option<&Event> {
    let last = events.iter().rposition(|event| matches!(event.what, What::Submitted(_)))?;
    let has_end = events[last..].iter().any(|event| event.what.ends_form());
    (!has_end).then(|| &events[last])
}

#[cfg(test)]
mod tests {
    use super::date;

    #[test]
    fn days_have_dates() {
        let all = [(0, (1970, 1, 1)), (11_016, (2000, 2, 29)), (11_017, (2000, 3, 1))];
        for (days, expected) in
            all.into_iter().chain([(20_454, (2026, 1, 1)), (-1, (1969, 12, 31))])
        {
            assert_eq!(date(days), expected);
        }
    }
}
