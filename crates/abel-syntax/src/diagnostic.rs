use crate::{FileId, Sources, Span};
use serde::{Deserialize, Serialize};
use std::fmt::Write;

/// Text attached to a place in the source.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Label {
    pub span: Span,
    pub text: String,
}

/// An error, with the places that explain it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Diagnostic {
    pub message: String,
    /// The first label is where the problem is. The others are related places.
    pub labels: Vec<Label>,
    pub notes: Vec<String>,
}

impl Diagnostic {
    pub fn new(message: impl Into<String>) -> Self {
        Self { message: message.into(), labels: Vec::new(), notes: Vec::new() }
    }

    pub fn at(span: Span, message: impl Into<String>, text: impl Into<String>) -> Self {
        Self::new(message).label(span, text)
    }

    pub fn label(mut self, span: Span, text: impl Into<String>) -> Self {
        self.labels.push(Label { span, text: text.into() });
        self
    }

    pub fn note(mut self, text: impl Into<String>) -> Self {
        self.notes.push(text.into());
        self
    }

    /// Formats the error with excerpts of the source.
    pub fn render(&self, sources: &Sources, color: bool) -> String {
        let paint = |code: &str, text: &str| match color {
            true => format!("\x1b[{code}m{text}\x1b[0m"),
            false => text.to_owned(),
        };
        let mut out = format!("{}: {}\n", paint("1;31", "error"), self.message);
        let mut files: Vec<FileId> = Vec::new();
        for label in &self.labels {
            if !files.contains(&label.span.file) {
                files.push(label.span.file);
            }
        }
        let last_line = |l: &Label| sources.line_of(l.span.file, l.span.start) + 1;
        let width = self.labels.iter().map(|l| last_line(l).to_string().len()).max().unwrap_or(1);
        let bar = paint("34", "|");
        for file in files {
            let mut labels: Vec<(usize, &Label)> =
                self.labels.iter().enumerate().filter(|(_, l)| l.span.file == file).collect();
            let location = sources.location(labels[0].1.span);
            writeln!(out, "{:width$}{} {location}", "", paint("34", "-->")).unwrap();
            labels.sort_by_key(|(_, l)| l.span.start);
            let mut previous = None;
            for (rank, label) in labels {
                let line = sources.line_of(file, label.span.start);
                let (start, text) = sources.line(file, line);
                if previous != Some(line) {
                    if previous.is_some_and(|p| p + 1 != line) {
                        writeln!(out, "{:width$} {}", "", paint("34", "...")).unwrap();
                    }
                    let number = paint("34", &format!("{:>width$}", line + 1));
                    writeln!(out, "{number} {bar} {}", text.replace('\t', " ")).unwrap();
                    previous = Some(line);
                }
                // A span that continues on later lines is marked to the end of this one.
                let from = ((label.span.start - start) as usize).min(text.len());
                let to = ((label.span.end - start) as usize).clamp(from, text.len());
                let indent = text[..from].chars().count();
                let length = text[from..to].chars().count().max(1);
                let (mark, code) = if rank == 0 { ("^", "1;31") } else { ("-", "36") };
                let mark = format!("{} {}", mark.repeat(length), label.text);
                writeln!(out, "{:width$} {bar} {:indent$}{}", "", "", paint(code, mark.trim_end()))
                    .unwrap();
            }
        }
        for note in &self.notes {
            writeln!(out, "{:width$} {} {note}", "", paint("34", "=")).unwrap();
        }
        out
    }
}
