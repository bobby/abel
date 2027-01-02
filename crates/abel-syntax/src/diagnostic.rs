use crate::{Sources, Span};
use serde::{Deserialize, Serialize};
use std::fmt::Write;

/// Text attached to a place in the source.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Label {
    pub span: Span,
    pub text: String,
}

/// An error or a warning, with the places that explain it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Diagnostic {
    pub message: String,
    /// Whether the program can be used anyway.
    pub is_warning: bool,
    /// The first label is where the problem is. The others are related places.
    pub labels: Vec<Label>,
    pub notes: Vec<String>,
}

impl Diagnostic {
    pub fn new(message: impl Into<String>) -> Self {
        Self { message: message.into(), is_warning: false, labels: Vec::new(), notes: Vec::new() }
    }

    pub fn at(span: Span, message: impl Into<String>, text: impl Into<String>) -> Self {
        Self::new(message).label(span, text)
    }

    /// Makes it a warning.
    pub fn warning(mut self) -> Self {
        self.is_warning = true;
        self
    }

    pub fn label(mut self, span: Span, text: impl Into<String>) -> Self {
        self.labels.push(Label { span, text: text.into() });
        self
    }

    pub fn note(mut self, text: impl Into<String>) -> Self {
        self.notes.push(text.into());
        self
    }

    /// Formats it with excerpts of the source.
    pub fn render(&self, sources: &Sources, color: bool) -> String {
        self.locate(sources).render(color)
    }

    /// Adds what it takes from the source, so that it can be shown without that.
    pub fn locate(&self, sources: &Sources) -> Located {
        let places = self
            .labels
            .iter()
            .map(|label| Place { text: label.text.clone(), ..Place::new(sources, label.span) });
        Located {
            message: self.message.clone(),
            is_warning: self.is_warning,
            places: places.collect(),
            notes: self.notes.clone(),
        }
    }
}

/// A part of some source. Lines and columns start at 1, and columns count characters.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Place {
    /// The index of the source. Several can have the same name, such as those from a prompt.
    pub source: u32,
    pub file: String,
    pub line: usize,
    pub column: usize,
    pub end_line: usize,
    pub end_column: usize,
    /// The line that it starts in.
    pub excerpt: String,
    /// What there is to say about it, if anything.
    pub text: String,
}

impl Place {
    pub fn new(sources: &Sources, span: Span) -> Self {
        let [(line, column), (end_line, end_column)] =
            [span.start, span.end].map(|offset| sources.position(span.file, offset));
        Self {
            source: span.file.index(),
            file: sources.name(span.file).to_owned(),
            line,
            column,
            end_line,
            end_column,
            excerpt: sources.line(span.file, line - 1).1.to_owned(),
            text: String::new(),
        }
    }
}

/// A diagnostic that can be shown without the sources.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Located {
    pub message: String,
    /// Whether the program can be used anyway.
    pub is_warning: bool,
    /// The first is where the problem is. The others are related.
    pub places: Vec<Place>,
    pub notes: Vec<String>,
}

impl Located {
    /// Formats it with excerpts of the source.
    pub fn render(&self, color: bool) -> String {
        let paint = |code: &str, text: &str| match color {
            true => format!("\x1b[{code}m{text}\x1b[0m"),
            false => text.to_owned(),
        };
        let (what, main) = if self.is_warning { ("warning", "1;33") } else { ("error", "1;31") };
        let mut out = format!("{}: {}\n", paint(main, what), self.message);
        let mut files: Vec<u32> = Vec::new();
        for place in &self.places {
            if !files.contains(&place.source) {
                files.push(place.source);
            }
        }
        let width = self.places.iter().map(|p| p.line.to_string().len()).max().unwrap_or(1);
        let bar = paint("34", "|");
        for file in files {
            let mut places: Vec<(usize, &Place)> =
                self.places.iter().enumerate().filter(|(_, p)| p.source == file).collect();
            let Place { file, line, column, .. } = places[0].1;
            writeln!(out, "{:width$}{} {file}:{line}:{column}", "", paint("34", "-->")).unwrap();
            places.sort_by_key(|(_, p)| (p.line, p.column));
            let mut previous = None;
            for (rank, place) in places {
                if previous != Some(place.line) {
                    if previous.is_some_and(|p| p + 1 != place.line) {
                        writeln!(out, "{:width$} {}", "", paint("34", "...")).unwrap();
                    }
                    let number = paint("34", &format!("{:>width$}", place.line));
                    let excerpt = place.excerpt.replace('\t', " ");
                    writeln!(out, "{number} {bar} {excerpt}").unwrap();
                    previous = Some(place.line);
                }
                // One that goes on in later lines is marked to the end of this one.
                let end = match place.end_line == place.line {
                    true => place.end_column,
                    false => place.excerpt.chars().count() + 1,
                };
                let length = end.saturating_sub(place.column).max(1);
                let (mark, code) = if rank == 0 { ("^", main) } else { ("-", "36") };
                let mark = format!("{} {}", mark.repeat(length), place.text);
                let (indent, mark) = (place.column - 1, paint(code, mark.trim_end()));
                writeln!(out, "{:width$} {bar} {:indent$}{mark}", "", "").unwrap();
            }
        }
        for note in &self.notes {
            writeln!(out, "{:width$} {} {note}", "", paint("34", "=")).unwrap();
        }
        out
    }
}
