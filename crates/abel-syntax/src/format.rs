//! Formats source. The author decides where lines end, and this decides the rest: indentation,
//! the space between forms, and blank lines. The Emacs mode and the VS Code extension indent in
//! the same way.

use crate::reader::{Token, tokens};
use crate::{FileId, ReadError, read_all};

/// Forms whose contents are indented by two, whatever is on the first line. Names that start with
/// `def` or `with-` are like these.
const BODIES: &[&str] = &[
    "as->", "assert", "atomic", "binding", "case", "comment", "cond->", "cond->>", "condp",
    "defer", "doseq", "dotimes", "doto", "extend", "finally", "fn", "for", "if", "if-let",
    "if-not", "let", "loop", "match", "ns", "par", "spawn", "testing", "when", "when-let",
    "when-not", "while",
];

/// Forms whose contents are always below the first one, if that is on the first line.
const ALIGNED: &[&str] = &["and", "cond", "do", "or", "select"];

/// Forms whose vector has names and values.
const BINDING: &[&str] = &[
    "binding",
    "doseq",
    "dotimes",
    "for",
    "if-let",
    "let",
    "loop",
    "par",
    "when-let",
    "with-redefs",
];

/// Where pairs start in a form that has them, such as the cases of `match`.
fn pairs(head: &str) -> Option<usize> {
    match head {
        "cond" | "select" => Some(1),
        "match" | "case" | "cond->" | "cond->>" => Some(2),
        "condp" => Some(3),
        _ => None,
    }
}

/// What is known about the brackets around a place.
struct Frame<'a> {
    open: &'a str,
    /// The line of the bracket.
    line: usize,
    /// The column after it.
    inside: usize,
    /// The first form, if it is a name.
    head: Option<&'a str>,
    /// How many forms are complete.
    items: usize,
    /// Where the second form starts, if it is on the line of the first.
    second: Option<usize>,
    /// The column of the bracket in the text that is formatted.
    old: usize,
    /// Whether the other forms of a call are indented by two, and not below the second one. Both
    /// are usual if that is on the first line, so the author decides.
    is_hanging: bool,
    /// Whether it goes on after the line of the second form, which decides that.
    has_lines: bool,
    /// What is in front of the form that isn't complete, and how many forms each needs.
    prefixes: Vec<(&'a str, usize)>,
    /// Whether this is a method in a definition.
    is_method: bool,
    /// Whether this has names and values.
    is_binding: bool,
}

impl<'a> Frame<'a> {
    fn new(open: &'a str, writer: &Writer, old: usize, around: Option<&Frame>) -> Self {
        let outer = around.and_then(|frame| frame.head).unwrap_or("");
        let (items, prefixes) = (0, Vec::new());
        Self {
            open,
            line: writer.line,
            inside: writer.column,
            head: None,
            items,
            second: None,
            old,
            is_hanging: false,
            has_lines: false,
            prefixes,
            is_method: matches!(outer, "extend" | "defprotocol" | "defrecord" | "defvariant"),
            is_binding: open == "["
                && BINDING.contains(&outer)
                && around.is_some_and(|frame| frame.items == 1),
        }
    }

    /// The column of a line that starts with the next form.
    fn indentation(&self) -> usize {
        let value = |from: usize| match self.items >= from && (self.items - from) % 2 == 1 {
            true => 2,
            false => 0,
        };
        match (self.open, self.head) {
            ("", _) => 0,
            ("{", _) => self.inside + value(0),
            ("[", _) if self.is_binding => self.inside + value(0),
            ("(", Some(head)) => {
                let is_body = BODIES.contains(&head)
                    || head.starts_with("def")
                    || head.starts_with("with-")
                    || self.is_method;
                let extra = pairs(head).map_or(0, value);
                match self.second {
                    Some(column) if !is_body && !self.is_hanging => column + extra,
                    _ => self.inside + 1 + extra,
                }
            }
            _ => self.inside,
        }
    }

    /// Notes that a form is complete, which can complete what is in front of it.
    fn complete(&mut self) {
        while let Some((prefix, needed)) = self.prefixes.last_mut() {
            *needed -= 1;
            if *needed > 0 {
                return;
            }
            let is_left_out = *prefix == "#_";
            self.prefixes.pop();
            if is_left_out {
                return;
            }
        }
        self.items += 1;
    }
}

struct Writer {
    out: String,
    /// The number of characters on the current line.
    column: usize,
    line: usize,
}

impl Writer {
    fn write(&mut self, text: &str) {
        self.out.push_str(text);
        self.line += text.matches('\n').count();
        match text.rsplit_once('\n') {
            Some((_, last)) => self.column = last.chars().count(),
            None => self.column += text.chars().count(),
        }
    }

    fn new_line(&mut self, count: usize, indentation: usize) {
        self.out.extend(std::iter::repeat_n('\n', count));
        self.out.extend(std::iter::repeat_n(' ', indentation));
        self.column = indentation;
        self.line += count;
    }
}

/// Formats a file. The result has the same forms and comments.
pub fn format(text: &str) -> Result<String, ReadError> {
    read_all(FileId::default(), text)?;
    let mut writer = Writer { out: String::with_capacity(text.len()), column: 0, line: 0 };
    let mut stack = vec![Frame::new("", &writer, 0, None)];
    // The space before the next token.
    let (mut lines, mut spaces, mut comma) = (0, 0, false);
    let mut last = Token::Space("");
    // Where the next token is, and where its line starts.
    let (mut at, mut line) = (0, 0);
    for token in tokens(text) {
        let old = text[line..at].chars().count();
        if let Some(last) = token.text().rfind('\n') {
            line = at + last + 1;
        }
        at += token.text().len();
        if let Token::Space(space) = token {
            lines = space.matches('\n').count();
            spaces = space.rsplit('\n').next().unwrap().chars().count();
            comma = space.contains(',');
            continue;
        }
        let is_first = writer.out.is_empty();
        let frame = stack.last_mut().unwrap();
        let (is_close, is_comment) =
            (matches!(token, Token::Close(_)), matches!(token, Token::Comment(_)));
        // A comment ends with its line.
        let after_comment = matches!(last, Token::Comment(_));
        let is_tight = matches!(last, Token::Open(_) | Token::Prefix(_)) || is_close;
        if comma && !is_first && !is_tight && !after_comment {
            writer.write(",");
        }
        if lines > 0 && !is_close && !frame.has_lines && frame.second.is_some() {
            frame.has_lines = true;
            let has_choice = frame.head.is_some_and(|head| !ALIGNED.contains(&head));
            frame.is_hanging = has_choice && old == frame.old + 2;
        }
        match () {
            _ if is_first => {}
            _ if after_comment => {
                let count = if is_close { 1 } else { lines.clamp(1, 2) };
                writer.new_line(count, frame.indentation());
            }
            _ if is_comment && lines == 0 && matches!(last, Token::Open(_)) => {}
            _ if is_comment && lines == 0 => writer.write(&" ".repeat(spaces.max(1))),
            _ if is_tight && !is_comment => {}
            _ if lines > 0 => writer.new_line(lines.min(2), frame.indentation()),
            _ => writer.write(" "),
        }
        (lines, spaces, comma) = (0, 0, false);
        // Where the second form starts.
        let is_start = frame.prefixes.is_empty() && !is_close && !is_comment;
        if is_start && frame.items == 1 && frame.second.is_none() && frame.line == writer.line {
            frame.second = Some(writer.column);
        }
        match token {
            Token::Space(_) => unreachable!(),
            Token::Comment(text) => writer.write(text.trim_end()),
            Token::Prefix(text) => {
                frame.prefixes.push((text, if text == "^" { 2 } else { 1 }));
                writer.write(text);
            }
            Token::Open(open) => {
                writer.write(open);
                let inner = Frame::new(open, &writer, old, stack.last());
                stack.push(inner);
            }
            Token::Close(text) => {
                writer.write(text);
                stack.pop();
                stack.last_mut().unwrap().complete();
            }
            Token::Atom(text) => {
                if last == Token::Open("(") && !text.starts_with(['"', '\\']) {
                    frame.head = Some(text);
                }
                writer.write(text);
                frame.complete();
            }
        }
        last = token;
    }
    if !writer.out.is_empty() {
        writer.out.push('\n');
    }
    let is_part = |token: &Token| !matches!(token, Token::Space(_));
    let same =
        tokens(text)
            .filter(is_part)
            .map(|token| token.text().trim_end())
            .eq(tokens(&writer.out).filter(is_part).map(|token| token.text().trim_end()));
    assert!(same, "formatting only changes space");
    Ok(writer.out)
}
