use serde::{Deserialize, Serialize};
use std::sync::Arc;

#[derive(
    Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize,
)]
pub struct FileId(u32);

impl FileId {
    /// Its position among the files of its `Sources`.
    pub fn index(self) -> u32 {
        self.0
    }
}

/// A range of bytes in one source file.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Span {
    pub file: FileId,
    pub start: u32,
    pub end: u32,
}

impl Span {
    /// The smallest span that covers both.
    pub fn to(self, other: Span) -> Span {
        debug_assert_eq!(self.file, other.file);
        Span { file: self.file, start: self.start.min(other.start), end: self.end.max(other.end) }
    }
}

#[derive(Serialize, Deserialize)]
struct File {
    name: String,
    text: Arc<str>,
    line_starts: Vec<u32>,
}

/// Every piece of source text that spans can refer to.
#[derive(Clone, Default, Serialize, Deserialize)]
pub struct Sources {
    files: Vec<Arc<File>>,
}

impl Sources {
    pub fn add(&mut self, name: impl Into<String>, text: impl Into<Arc<str>>) -> FileId {
        let text = text.into();
        let line_starts =
            std::iter::once(0).chain(text.match_indices('\n').map(|(i, _)| i as u32 + 1)).collect();
        self.files.push(Arc::new(File { name: name.into(), text, line_starts }));
        FileId(self.files.len() as u32 - 1)
    }

    pub fn files(&self) -> impl Iterator<Item = FileId> + use<> {
        (0..self.files.len() as u32).map(FileId)
    }

    pub fn name(&self, file: FileId) -> &str {
        &self.files[file.0 as usize].name
    }

    pub fn text(&self, file: FileId) -> Arc<str> {
        self.files[file.0 as usize].text.clone()
    }

    /// The span with these parts, if there is such text.
    pub fn span(&self, file: u32, start: u32, end: u32) -> Option<Span> {
        let text = &self.files.get(file as usize)?.text;
        text.get(start as usize..end as usize)?;
        Some(Span { file: FileId(file), start, end })
    }

    pub fn snippet(&self, span: Span) -> &str {
        &self.files[span.file.0 as usize].text[span.start as usize..span.end as usize]
    }

    /// The zero-based line that contains a byte offset.
    pub(crate) fn line_of(&self, file: FileId, offset: u32) -> usize {
        self.files[file.0 as usize].line_starts.partition_point(|start| *start <= offset) - 1
    }

    /// Where a line starts, and its text without the line ending.
    pub(crate) fn line(&self, file: FileId, line: usize) -> (u32, &str) {
        let file = &self.files[file.0 as usize];
        let start = file.line_starts[line];
        let rest = &file.text[start as usize..];
        (start, rest.lines().next().unwrap_or(""))
    }

    /// The line and column of a byte offset, counting lines and characters from one.
    pub fn position(&self, file: FileId, offset: u32) -> (usize, usize) {
        let line = self.line_of(file, offset);
        let (start, text) = self.line(file, line);
        let before = (offset - start) as usize;
        (line + 1, text.get(..before).unwrap_or(text).chars().count() + 1)
    }

    /// `file:line:column`, counting from one.
    pub fn location(&self, span: Span) -> String {
        let (line, column) = self.position(span.file, span.start);
        format!("{}:{line}:{column}", self.name(span.file))
    }
}
