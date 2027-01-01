//! Code as text: positions as editors count them, and forms while they are being written.

use abel_syntax::{Token, tokens};
use std::ops::Range;

/// How an editor counts the characters in a line.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Encoding {
    Utf8,
    Utf16,
}

/// A line and a place in it, both from zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Position {
    pub line: usize,
    pub character: usize,
}

pub fn position(text: &str, offset: usize, encoding: Encoding) -> Position {
    let before = &text[..offset];
    let start = before.rfind('\n').map_or(0, |at| at + 1);
    let line = before.bytes().filter(|byte| *byte == b'\n').count();
    let character = match encoding {
        Encoding::Utf8 => offset - start,
        Encoding::Utf16 => before[start..].encode_utf16().count(),
    };
    Position { line, character }
}

/// The offset of a position. One that is after the end of its line is taken to be there.
pub fn offset(text: &str, position: Position, encoding: Encoding) -> usize {
    let mut start = 0;
    for _ in 0..position.line {
        match text[start..].find('\n') {
            Some(at) => start += at + 1,
            None => return text.len(),
        }
    }
    let line = text[start..].split('\n').next().unwrap();
    let line = line.strip_suffix('\r').unwrap_or(line);
    let mut count = 0;
    for (at, c) in line.char_indices() {
        if count >= position.character {
            return start + at;
        }
        count += match encoding {
            Encoding::Utf8 => c.len_utf8(),
            Encoding::Utf16 => c.len_utf16(),
        };
    }
    start + line.len()
}

/// A form in code that may not be complete.
#[derive(Debug, Default)]
pub struct Node<'a> {
    /// Where it is, without what is in front of it.
    pub range: Range<usize>,
    /// The bracket that it starts with, if it has any.
    pub open: &'a str,
    pub is_closed: bool,
    pub items: Vec<Node<'a>>,
    /// The types and properties in front of it.
    pub meta: Vec<Node<'a>>,
    /// The text of one without brackets.
    pub text: &'a str,
}

impl<'a> Node<'a> {
    /// Reads code. Brackets that don't match are no error.
    pub fn read(text: &'a str) -> Self {
        struct Open<'a> {
            node: Node<'a>,
            /// What is in front of the next form: a type, once it is there, or something else.
            waiting: Vec<(&'a str, Option<Node<'a>>)>,
        }
        fn add<'a>(open: &mut Open<'a>, mut node: Node<'a>) {
            while let Some((prefix, meta)) = open.waiting.pop() {
                match (prefix, meta) {
                    ("^", None) => {
                        open.waiting.push((prefix, Some(node)));
                        return;
                    }
                    ("^", Some(meta)) => node.meta.insert(0, meta),
                    ("#_", _) => return,
                    _ => {}
                }
            }
            open.node.items.push(node);
        }
        let root = Node { range: 0..text.len(), is_closed: true, ..Node::default() };
        let mut stack = vec![Open { node: root, waiting: Vec::new() }];
        let mut at = 0;
        for token in tokens(text) {
            let range = at..at + token.text().len();
            at = range.end;
            let last = stack.last_mut().unwrap();
            match token {
                Token::Space(_) | Token::Comment(_) => {}
                Token::Prefix(prefix) => last.waiting.push((prefix, None)),
                Token::Atom(text) => add(last, Node { range, text, ..Node::default() }),
                Token::Open(open) => {
                    let node = Node { range: range.start..text.len(), open, ..Node::default() };
                    stack.push(Open { node, waiting: Vec::new() });
                }
                Token::Close(close) => {
                    let matches = match last.node.open {
                        "(" => close == ")",
                        "[" => close == "]",
                        "" => false,
                        _ => close == "}",
                    };
                    if matches {
                        let mut done = stack.pop().unwrap().node;
                        (done.range.end, done.is_closed) = (range.end, true);
                        add(stack.last_mut().unwrap(), done);
                    }
                }
            }
        }
        while stack.len() > 1 {
            let node = stack.pop().unwrap().node;
            add(stack.last_mut().unwrap(), node);
        }
        stack.pop().unwrap().node
    }

    /// The forms with brackets around a place, from the outermost.
    pub fn around(&self, offset: usize) -> Vec<&Node<'a>> {
        let mut path = vec![self];
        loop {
            let last = path.last().unwrap();
            let all = last.items.iter().flat_map(|item| item.meta.iter().chain([item]));
            let inner = all.into_iter().find(|node| {
                !node.open.is_empty()
                    && node.range.start < offset
                    && (offset < node.range.end || !node.is_closed)
            });
            match inner {
                Some(inner) => path.push(inner),
                None => return path,
            }
        }
    }

    /// The name that a list starts with.
    pub fn head(&self) -> Option<&'a str> {
        let first = self.items.first().filter(|_| self.open == "(")?;
        (!first.text.is_empty()).then_some(first.text)
    }
}

/// The name that a place is in or after.
pub fn word(text: &str, offset: usize) -> Option<Range<usize>> {
    let mut at = 0;
    for token in tokens(text) {
        let range = at..at + token.text().len();
        at = range.end;
        match token {
            Token::Atom(atom) if range.start <= offset && offset <= range.end => {
                return (!atom.starts_with(['"', '\\'])).then_some(range);
            }
            _ if range.start > offset => return None,
            _ => {}
        }
    }
    None
}

/// What a file defines, as far as it is written.
pub struct Outline<'a> {
    pub keyword: &'a str,
    pub name: &'a str,
    pub name_range: Range<usize>,
    pub range: Range<usize>,
}

pub fn outline<'a>(root: &Node<'a>) -> Vec<Outline<'a>> {
    let define = |node: &Node<'a>| {
        let keyword = node.head().filter(|head| head.starts_with("def"))?;
        let name = node.items.get(1).filter(|name| !name.text.is_empty())?;
        Some(Outline {
            keyword,
            name: name.text,
            name_range: name.range.clone(),
            range: node.range.clone(),
        })
    };
    root.items.iter().filter_map(define).collect()
}

/// Where a top-level form is, with all up to the next one. Forms are taken to start at the start of
/// a line, so that one without an end doesn't contain the rest of the file.
pub fn section(text: &str, offset: usize) -> Range<usize> {
    let starts = text.match_indices('(').map(|(at, _)| at);
    let mut starts = starts.filter(|at| *at == 0 || text.as_bytes()[at - 1] == b'\n');
    let start = starts.clone().take_while(|at| *at <= offset).last().unwrap_or(0);
    let end = starts.find(|at| *at > offset).unwrap_or(text.len());
    start..end
}

/// The namespace that a file says it is.
pub fn namespace<'a>(root: &Node<'a>) -> &'a str {
    let first = root.items.first().filter(|first| first.head() == Some("ns"));
    first.and_then(|ns| ns.items.get(1)).map_or("user", |name| name.text)
}

/// The local names that code at a place can use, as far as the text shows that.
pub fn locals<'a>(root: &Node<'a>, offset: usize) -> Vec<&'a str> {
    fn names<'a>(node: &Node<'a>, is_first: bool, all: &mut Vec<&'a str>) {
        if node.open.is_empty() {
            let starts_name = |c: char| !c.is_ascii_digit() && !":\"\\&".contains(c);
            if !is_first && node.text.starts_with(starts_name) && node.text != "_" {
                all.push(node.text);
            }
        }
        for (i, item) in node.items.iter().enumerate() {
            names(item, node.open == "(" && i == 0, all);
        }
    }
    let mut all = Vec::new();
    let is_before = |node: &&Node| node.range.end < offset;
    for (depth, node) in root.around(offset).iter().enumerate().skip(1) {
        let head = node.head().unwrap_or("");
        let vectors = || node.items.iter().filter(|item| item.open == "[");
        match head {
            "let" | "loop" | "for" | "doseq" | "dotimes" | "par" | "if-let" | "when-let" => {
                let bindings = vectors().next().map_or(&[][..], |vector| &vector.items);
                // A name can be used after its value.
                for pair in bindings.as_chunks::<2>().0.iter().filter(|pair| is_before(&&pair[1])) {
                    names(&pair[0], false, &mut all);
                }
            }
            "match" | "case" => {
                let mut arms = node.items.get(2..).unwrap_or(&[]).chunks(2);
                if let Some([pattern, ..]) = arms.rfind(|arm| is_before(&&arm[0])) {
                    names(pattern, false, &mut all);
                }
            }
            "fn" | "defn" | "defmacro" => {
                vectors().take(1).for_each(|params| names(params, false, &mut all));
                let own = node.items.get(1).filter(|name| head == "fn" && name.open.is_empty());
                all.extend(own.map(|name| name.text).filter(|name| !name.is_empty()));
            }
            // A method.
            _ if depth == 2 && node.items.get(1).is_some_and(|item| item.open == "[") => {
                names(&node.items[1], false, &mut all);
            }
            _ => {}
        }
    }
    all.sort();
    all.dedup();
    all
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn positions() {
        let text = "a\nüb😀c\r\nd";
        for (at, line, utf8, utf16) in
            [(0, 0, 0, 0), (4, 1, 2, 1), (5, 1, 3, 2), (9, 1, 7, 4), (12, 2, 0, 0)]
        {
            for (encoding, character) in [(Encoding::Utf8, utf8), (Encoding::Utf16, utf16)] {
                let place = Position { line, character };
                assert_eq!(position(text, at, encoding), place);
                assert_eq!(offset(text, place, encoding), at);
            }
        }
        assert_eq!(offset(text, Position { line: 1, character: 99 }, Encoding::Utf16), 10);
        assert_eq!(offset(text, Position { line: 9, character: 0 }, Encoding::Utf16), text.len());
    }

    #[test]
    fn incomplete_code() {
        let locals_at = |text: &str| {
            let at = text.find('|').unwrap();
            let text = text.replace('|', "");
            let root = Node::read(&text);
            locals(&root, at).join(" ")
        };
        assert_eq!(locals_at("(defn f [^s64 a & b] (let [c 1 d |"), "a b c");
        assert_eq!(locals_at("(defn f [a] (match a (some b) | (none) c))"), "a b");
        assert_eq!(locals_at("(defn f [a] (match a (some b) 1 (none) |"), "a");
        assert_eq!(locals_at("(extend P R (p [self] |))"), "self");
        assert_eq!(locals_at("(defn f [a]) (defn g [b] |"), "b");
        assert_eq!(locals_at("(fn go [{:x y}] |)"), "go y");
        let root = Node::read("(ns a.b) (defn ^:private f [x] (g ) #_(def x 1) (def ^s64 y 2)");
        assert_eq!(namespace(&root), "a.b");
        assert_eq!(outline(&root).iter().map(|one| one.name).collect::<Vec<_>>(), ["f"]);
        let text = "(a\n b\n\n(c)\n";
        assert_eq!([&text[section(text, 4)], &text[section(text, 8)]], ["(a\n b\n\n", "(c)\n"]);
        assert_eq!(word("(ab/c d)", 3), Some(1..5));
        assert_eq!(word("(ab \"c d\")", 6), None);
    }
}
