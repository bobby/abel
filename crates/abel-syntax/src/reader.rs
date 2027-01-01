use crate::form::CHAR_NAMES;
use crate::{Diagnostic, FileId, Form, Kind, Span, Symbol};

/// Deeper nesting is rejected, so that later stages can recurse safely.
const MAX_DEPTH: usize = 200;

/// The most parameters that a function written with `#(...)` can have, as in Clojure.
const MAX_SHORT: usize = 20;

#[derive(Clone, Debug)]
pub struct ReadError {
    pub diagnostic: Diagnostic,
    /// The text ended inside a form, so more input could complete it.
    pub incomplete: bool,
}

type Result<T> = std::result::Result<T, ReadError>;

/// Reads every form in `text`.
pub fn read_all(file: FileId, text: &str) -> Result<Vec<Form>> {
    let mut reader = Reader { file, text, at: 0, depth: 0, short: None };
    let mut forms = Vec::new();
    while let Some(form) = reader.next()? {
        forms.push(form);
    }
    Ok(forms)
}

/// Reads the first form at or after `offset`, returning it with the offset after it.
pub fn read_one(file: FileId, text: &str, offset: usize) -> Result<Option<(Form, usize)>> {
    let mut reader = Reader { file, text, at: offset, depth: 0, short: None };
    Ok(reader.next()?.map(|form| (form, reader.at)))
}

/// A piece of the text that forms are written with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Token<'a> {
    /// White space and commas.
    Space(&'a str),
    /// From the semicolon to the end of the line.
    Comment(&'a str),
    /// What is in front of a form: `'`, `` ` ``, `~`, `~@`, `@`, `^`, `#_`, or the `#` of `#(...)`.
    Prefix(&'a str),
    /// A bracket, or `#{`.
    Open(&'a str),
    Close(&'a str),
    /// A name, number, string, character or keyword.
    Atom(&'a str),
}

impl<'a> Token<'a> {
    pub fn text(self) -> &'a str {
        match self {
            Token::Space(text)
            | Token::Comment(text)
            | Token::Prefix(text)
            | Token::Open(text)
            | Token::Close(text)
            | Token::Atom(text) => text,
        }
    }
}

/// Splits a text into tokens, which together are the whole text. Any text has some: what isn't
/// finished ends with the text.
pub fn tokens<'a>(text: &'a str) -> impl Iterator<Item = Token<'a>> {
    let mut rest = text;
    std::iter::from_fn(move || {
        let length = |rest: &str, is_part: &dyn Fn(char) -> bool| {
            rest.find(|c| !is_part(c)).unwrap_or(rest.len())
        };
        let first = rest.chars().next()?;
        let part = |c: char| !ends_token(c);
        let (make, size): (fn(&'a str) -> Token<'a>, usize) = match first {
            _ if is_space(first) => (Token::Space, length(rest, &is_space)),
            ';' => (Token::Comment, rest.find('\n').unwrap_or(rest.len())),
            '(' | '[' | '{' => (Token::Open, 1),
            '#' if rest.starts_with("#{") => (Token::Open, 2),
            ')' | ']' | '}' => (Token::Close, 1),
            '#' if rest.starts_with("#_") => (Token::Prefix, 2),
            '#' if rest.starts_with("#(") => (Token::Prefix, 1),
            '~' if rest.starts_with("~@") => (Token::Prefix, 2),
            '~' if rest.starts_with("~>") => (Token::Atom, 1 + length(&rest[1..], &part)),
            '\'' | '`' | '~' | '@' | '^' => (Token::Prefix, 1),
            '"' => {
                let mut is_escaped = false;
                let end = rest[1..].find(|c| {
                    let is_end = c == '"' && !is_escaped;
                    is_escaped = c == '\\' && !is_escaped;
                    is_end
                });
                (Token::Atom, end.map_or(rest.len(), |end| end + 2))
            }
            '\\' => {
                let size = rest[1..].chars().next().map_or(0, |c| match ends_token(c) {
                    true => c.len_utf8(),
                    false => length(&rest[1..], &part),
                });
                (Token::Atom, 1 + size)
            }
            _ => (Token::Atom, first.len_utf8() + length(&rest[first.len_utf8()..], &part)),
        };
        let (token, after) = rest.split_at(size);
        rest = after;
        Some(make(token))
    })
}

struct Reader<'a> {
    file: FileId,
    text: &'a str,
    at: usize,
    depth: usize,
    /// In `#(...)`, where each parameter is used first.
    short: Option<Vec<Option<Span>>>,
}

fn is_space(c: char) -> bool {
    c.is_whitespace() || c == ','
}

/// Whether a character ends the symbol, number or name before it.
fn ends_token(c: char) -> bool {
    is_space(c)
        || matches!(c, '(' | ')' | '[' | ']' | '{' | '}' | '"' | ';' | '@' | '^' | '`' | '~' | '\\')
}

impl Symbol {
    /// Whether it could have been read from source, or names a WIT interface.
    pub fn is_valid(&self) -> bool {
        let starts_well = |part: &str| {
            !part.is_empty() && !part.starts_with(|c: char| c.is_ascii_digit() || c == ':')
        };
        // `~>` is the only name with a character that otherwise ends names.
        let is_name = *self.name == *"~>" && self.namespace.is_none()
            || starts_well(&self.name)
                && !self.name.starts_with(['#', '\''])
                && !self.name.contains(ends_token)
                && (*self.name == *"/" || !self.name.contains('/'));
        // The names of interfaces contain `@` and `/`.
        let is_allowed = |c: char| !ends_token(c) || c == '@';
        let namespace = self.namespace.as_deref();
        is_name && namespace.is_none_or(|n| starts_well(n) && n.chars().all(is_allowed))
    }
}

impl<'a> Reader<'a> {
    fn peek(&self) -> Option<char> {
        self.text[self.at..].chars().next()
    }

    fn bump(&mut self) -> Option<char> {
        let c = self.peek()?;
        self.at += c.len_utf8();
        Some(c)
    }

    fn eat(&mut self, prefix: &str) -> bool {
        let found = self.text[self.at..].starts_with(prefix);
        if found {
            self.at += prefix.len();
        }
        found
    }

    fn span(&self, start: usize) -> Span {
        Span { file: self.file, start: start as u32, end: self.at as u32 }
    }

    fn error<T>(&self, start: usize, message: impl Into<String>, label: &str) -> Result<T> {
        let diagnostic = Diagnostic::at(self.span(start), message, label);
        Err(ReadError { diagnostic, incomplete: false })
    }

    fn incomplete<T>(&self, start: usize, what: &str) -> Result<T> {
        let span = Span { file: self.file, start: start as u32, end: start as u32 + 1 };
        let diagnostic =
            Diagnostic::at(span, format!("this {what} is never finished"), "it starts here");
        Err(ReadError { diagnostic, incomplete: true })
    }

    /// Skips space, comments and `#_` forms.
    fn skip(&mut self) -> Result<()> {
        loop {
            let start = self.at;
            match self.peek() {
                Some(c) if is_space(c) => {
                    self.bump();
                }
                Some(';') => {
                    let rest = &self.text[self.at..];
                    self.at += rest.find('\n').unwrap_or(rest.len());
                }
                Some('#') if self.eat("#_") => {
                    // What isn't read uses no parameters.
                    let short = self.short.clone();
                    self.required(start, "`#_`")?;
                    self.short = short;
                }
                _ => return Ok(()),
            }
        }
    }

    fn next(&mut self) -> Result<Option<Form>> {
        self.skip()?;
        match self.peek() {
            Some(_) => self.form().map(Some),
            None => Ok(None),
        }
    }

    /// Reads the form that a prefix such as `'` applies to.
    fn required(&mut self, start: usize, what: &str) -> Result<Form> {
        self.nested(start, |reader| match reader.next()? {
            Some(form) => Ok(form),
            None => reader.incomplete(start, what),
        })
    }

    fn nested<T>(&mut self, start: usize, read: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        if self.depth == MAX_DEPTH {
            return self.error(start, "forms are nested too deeply", "");
        }
        self.depth += 1;
        let result = read(self);
        self.depth -= 1;
        result
    }

    /// Reads one form. The next character is the start of it.
    fn form(&mut self) -> Result<Form> {
        let start = self.at;
        let c = self.bump().unwrap();
        let kind = match c {
            '(' => Kind::List(self.items(start, ')', "list")?),
            '[' => Kind::Vector(self.items(start, ']', "vector")?),
            '{' => {
                let items = self.items(start, '}', "map")?;
                if items.len() % 2 == 1 {
                    return self.error(start, "a map needs a value for every key", "");
                }
                self.unique(items.iter().step_by(2), "map key")?;
                Kind::Map(items)
            }
            ')' | ']' | '}' => {
                return self.error(start, format!("unexpected `{c}`"), "nothing is open here");
            }
            '"' => Kind::String(self.string(start)?),
            '\\' => Kind::Char(self.char(start)?),
            ':' => {
                let text = self.token();
                Kind::Keyword(self.symbol(start, text)?)
            }
            '\'' => return self.prefixed(start, "quote"),
            '`' => return self.prefixed(start, "syntax-quote"),
            '~' if self.eat("@") => return self.prefixed(start, "unquote-splicing"),
            // `~>` is an ordinary symbol, used in types.
            '~' if self.peek() != Some('>') => return self.prefixed(start, "unquote"),
            '@' => return self.prefixed(start, "deref"),
            '^' => return self.metadata(start),
            '#' if self.eat("{") => {
                let items = self.items(start, '}', "set")?;
                self.unique(items.iter(), "set element")?;
                Kind::Set(items)
            }
            '#' if self.eat("#") => match self.token() {
                "Inf" => Kind::Float("##Inf".into()),
                "-Inf" => Kind::Float("##-Inf".into()),
                "NaN" => Kind::Float("##NaN".into()),
                _ => {
                    return self.error(
                        start,
                        "unknown symbolic value",
                        "expected `##Inf`, `##-Inf` or `##NaN`",
                    );
                }
            },
            '#' if self.peek() == Some('(') => return self.short_function(start),
            '#' => return self.unsupported(start),
            _ => {
                self.token();
                let text = &self.text[start..self.at];
                let digits = text.strip_prefix(['+', '-']).unwrap_or(text);
                match text {
                    _ if digits.starts_with(|c: char| c.is_ascii_digit()) => {
                        self.number(start, text, digits)?
                    }
                    "true" => Kind::Bool(true),
                    "false" => Kind::Bool(false),
                    _ if self.short.is_some() && text.starts_with('%') => {
                        Kind::Symbol(self.short_parameter(start, text)?)
                    }
                    _ => Kind::Symbol(self.symbol(start, text)?),
                }
            }
        };
        Ok(Form::new(kind, self.span(start)))
    }

    /// Says what to write instead of what Clojure reads after `#`.
    fn unsupported<T>(&mut self, start: usize) -> Result<T> {
        let note = match self.peek() {
            Some('"') => {
                self.bump();
                self.string(start + 1)?;
                "there are no regular expressions; `abel.string` has `split`, `replace` and others"
            }
            Some('\'') => "definitions aren't values, so there is no `#'`: write the name itself",
            Some('?') => "there are no reader conditionals: a program runs only as WebAssembly",
            Some(':') => "write the whole name of each key",
            _ => "",
        };
        self.token();
        let diagnostic = Diagnostic::at(self.span(start), "unsupported `#` syntax", "");
        let diagnostic = if note.is_empty() { diagnostic } else { diagnostic.note(note) };
        Err(ReadError { diagnostic, incomplete: false })
    }

    /// Reads `#(f % %2)` as `(fn [%1 %2] (f %1 %2))`.
    fn short_function(&mut self, start: usize) -> Result<Form> {
        if self.short.is_some() {
            return self.error(
                start,
                "`#(...)` can't be in another one",
                "write one of them with `fn`",
            );
        }
        self.short = Some(Vec::new());
        let body = self.form();
        let params = self.short.take().unwrap();
        let body = body?;
        if body.list().is_some_and(<[Form]>::is_empty) {
            return self.error(start, "`#()` has nothing to call", "");
        }
        let sign = Span { end: start as u32 + 1, ..self.span(start) };
        let symbol = |name: &str, span| Form::new(Kind::Symbol(Symbol::plain(name)), span);
        let params = params.iter().enumerate();
        // One that isn't used has no place of its own.
        let params = params.map(|(i, used)| symbol(&format!("%{}", i + 1), used.unwrap_or(sign)));
        let params = Form::new(Kind::Vector(params.collect()), sign);
        Ok(Form::new(Kind::List(vec![symbol("fn", sign), params, body]), self.span(start)))
    }

    /// A name such as `%2` in `#(...)`. `%` is `%1`.
    fn short_parameter(&mut self, start: usize, text: &str) -> Result<Symbol> {
        let number = match &text[1..] {
            "" => Some(1),
            "&" => {
                let message = "`%&` isn't supported";
                return self.error(start, message, "functions have a fixed number of parameters");
            }
            digits => digits.parse().ok().filter(|n| (1..=MAX_SHORT).contains(n)),
        };
        let Some(number) = number else {
            let message = format!("`{text}` isn't a parameter");
            return self.error(start, message, "expected `%`, or `%1` to `%20`");
        };
        let span = self.span(start);
        let short = self.short.as_mut().unwrap();
        short.resize(short.len().max(number), None);
        short[number - 1].get_or_insert(span);
        Ok(Symbol::plain(&format!("%{number}")))
    }

    /// The rest of a symbol, number or name.
    fn token(&mut self) -> &'a str {
        let (text, start) = (self.text, self.at);
        while self.peek().is_some_and(|c| !ends_token(c)) {
            self.bump();
        }
        &text[start..self.at]
    }

    fn items(&mut self, start: usize, close: char, what: &str) -> Result<Vec<Form>> {
        self.nested(start, |reader| {
            let mut items = Vec::new();
            loop {
                reader.skip()?;
                let at = reader.at;
                match reader.peek() {
                    None => return reader.incomplete(start, what),
                    Some(c) if c == close => {
                        reader.bump();
                        return Ok(items);
                    }
                    Some(c @ (')' | ']' | '}')) => {
                        reader.bump();
                        let open =
                            Span { file: reader.file, start: start as u32, end: start as u32 + 1 };
                        let diagnostic = Diagnostic::at(
                            reader.span(at),
                            format!("expected `{close}`, found `{c}`"),
                            "",
                        )
                        .label(open, format!("this {what} is still open"));
                        return Err(ReadError { diagnostic, incomplete: false });
                    }
                    Some(_) => items.push(reader.form()?),
                }
            }
        })
    }

    fn unique<'f>(&self, forms: impl Iterator<Item = &'f Form>, what: &str) -> Result<()> {
        let mut seen: std::collections::HashMap<String, Span> = Default::default();
        for form in forms {
            if let Some(first) = seen.insert(form.to_string(), form.span) {
                let diagnostic = Diagnostic::at(form.span, format!("duplicate {what}"), "")
                    .label(first, "first used here");
                return Err(ReadError { diagnostic, incomplete: false });
            }
        }
        Ok(())
    }

    fn prefixed(&mut self, start: usize, name: &str) -> Result<Form> {
        let prefix = Form::new(Kind::Symbol(Symbol::plain(name)), self.span(start));
        let form = self.required(start, "prefix")?;
        Ok(Form::new(Kind::List(vec![prefix, form]), self.span(start)))
    }

    fn metadata(&mut self, start: usize) -> Result<Form> {
        let meta = self.required(start, "metadata")?;
        if !matches!(meta.kind, Kind::Symbol(_) | Kind::List(_) | Kind::Keyword(_) | Kind::Map(_)) {
            let message = format!("{} can't be metadata", meta.describe());
            let diagnostic =
                Diagnostic::at(meta.span, message, "expected a type, a keyword or a map");
            return Err(ReadError { diagnostic, incomplete: false });
        }
        let mut form = self.required(start, "metadata")?;
        let atom = matches!(
            form.kind,
            Kind::Bool(_)
                | Kind::Int(_)
                | Kind::Float(_)
                | Kind::Char(_)
                | Kind::String(_)
                | Kind::Keyword(_)
        );
        if atom {
            let message = format!("{} can't have metadata", form.describe());
            let diagnostic = Diagnostic::at(form.span, message, "").label(meta.span, "metadata");
            return Err(ReadError { diagnostic, incomplete: false });
        }
        form.meta.insert(0, meta);
        Ok(form)
    }

    fn symbol(&self, start: usize, text: &str) -> Result<Symbol> {
        let (namespace, name) = match text.split_once('/') {
            Some((ns, name)) if text != "/" => (Some(ns), name),
            _ => (None, text),
        };
        let valid = |part: &str| {
            !part.is_empty() && !part.starts_with(|c: char| c.is_ascii_digit() || c == ':')
        };
        if !valid(name) || !namespace.is_none_or(valid) {
            return self.error(start, format!("invalid name `{}`", &self.text[start..self.at]), "");
        }
        Ok(Symbol { namespace: namespace.map(Into::into), name: name.into() })
    }

    fn number(&self, start: usize, text: &str, digits: &str) -> Result<Kind> {
        let negative = text.starts_with('-');
        let radix = if let Some(hex) = digits.strip_prefix("0x").or(digits.strip_prefix("0X")) {
            Some((16, hex))
        } else {
            digits.split_once(['r', 'R']).and_then(|(radix, rest)| {
                let radix = radix.parse().ok().filter(|r| (2..=36).contains(r))?;
                Some((radix, rest))
            })
        };
        let (radix, plain) = radix.unwrap_or((10, digits));
        if !plain.is_empty() && plain.chars().all(|c| c.is_digit(radix)) {
            // No Abel integer type needs more than this.
            return match i128::from_str_radix(plain, radix) {
                Ok(value) => Ok(Kind::Int(if negative { -value } else { value })),
                Err(_) => self.error(start, "this integer is too large for any type", ""),
            };
        }
        let float = radix == 10
            && digits.ends_with(|c: char| c.is_ascii_digit())
            && digits
                .chars()
                .all(|c| c.is_ascii_digit() || matches!(c, '.' | 'e' | 'E' | '+' | '-'))
            && text.parse::<f64>().is_ok();
        match float {
            true if text.parse::<f64>().unwrap().is_infinite() => {
                self.error(start, "this number is too large for `f64`", "")
            }
            true => Ok(Kind::Float(text.into())),
            false => self.error(start, format!("invalid number `{text}`"), ""),
        }
    }

    /// Four hexadecimal digits after `\u`.
    fn unicode(&mut self, start: usize) -> Result<char> {
        let digits = self.text.get(self.at..self.at + 4);
        match digits.and_then(|d| u32::from_str_radix(d, 16).ok()).and_then(char::from_u32) {
            Some(c) => {
                self.at += 4;
                Ok(c)
            }
            None => self.error(start, "invalid Unicode escape", "expected four hexadecimal digits"),
        }
    }

    fn string(&mut self, start: usize) -> Result<Box<str>> {
        let mut value = String::new();
        loop {
            let at = self.at;
            match self.bump() {
                None => return self.incomplete(start, "string"),
                Some('"') => return Ok(value.into()),
                Some('\\') => value.push(match self.bump() {
                    None => return self.incomplete(start, "string"),
                    Some('n') => '\n',
                    Some('t') => '\t',
                    Some('r') => '\r',
                    Some('\\') => '\\',
                    Some('"') => '"',
                    Some('u') => self.unicode(at)?,
                    Some(c) => return self.error(at, format!("unknown escape `\\{c}`"), ""),
                }),
                Some(c) => value.push(c),
            }
        }
    }

    fn char(&mut self, start: usize) -> Result<char> {
        let Some(first) = self.bump() else { return self.incomplete(start, "character") };
        // Punctuation stands for itself, whatever follows.
        if ends_token(first) {
            return match first.is_whitespace() {
                true => self.error(start, "expected a character after `\\`", "use `\\space`"),
                false => Ok(first),
            };
        }
        self.token();
        let text = &self.text[start + 1..self.at];
        if text.chars().count() == 1 {
            return Ok(first);
        }
        if let Some((_, c)) = CHAR_NAMES.iter().find(|(name, _)| *name == text) {
            return Ok(*c);
        }
        let hex = text.strip_prefix('u').filter(|hex| (4..=6).contains(&hex.len()));
        match hex.and_then(|hex| u32::from_str_radix(hex, 16).ok()).and_then(char::from_u32) {
            Some(c) => Ok(c),
            None => self.error(start, format!("unknown character `\\{text}`"), ""),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Sources;

    fn read(text: &str) -> Result<Vec<Form>> {
        read_all(Sources::default().add("test", text), text)
    }

    fn printed(text: &str) -> String {
        let forms = read(text).unwrap_or_else(|e| panic!("{text}: {}", e.diagnostic.message));
        forms.iter().map(|f| f.to_string()).collect::<Vec<_>>().join(" ")
    }

    #[test]
    fn literals() {
        assert_eq!(printed("1 -2 +3 0xff -0x10 2r101 36rZ"), "1 -2 3 255 -16 5 35");
        assert_eq!(printed("1.5 -0.25 1e3 1.5e-3"), "1.5 -0.25 1e3 1.5e-3");
        assert_eq!(printed("##Inf ##-Inf ##NaN true false"), "##Inf ##-Inf ##NaN true false");
        assert_eq!(printed(r"\a \newline \( \u0041 \λ \space"), r"\a \newline \( \A \λ \space");
        assert_eq!(printed(r#""a\n\"\\\u0041é""#), r#""a\n\"\\Aé""#);
        assert_eq!(
            printed("a a/b / + - -> ~> name# x' :k :a/b"),
            "a a/b / + - -> ~> name# x' :k :a/b"
        );
        assert_eq!(read("18446744073709551615").unwrap()[0].kind, Kind::Int(u64::MAX.into()));
    }

    #[test]
    fn collections_and_prefixes() {
        assert_eq!(printed("(a [b, c] {:d 1} #{2 3} ())"), "(a [b c] {:d 1} #{2 3} ())");
        assert_eq!(
            printed("'a `(b ~c ~@d) @e"),
            "(quote a) (syntax-quote (b (unquote c) (unquote-splicing d))) (deref e)"
        );
        assert_eq!(printed("a ; comment\n #_(ignored #_twice) b #_ c"), "a b");
        assert_eq!(
            printed("#(f % %3 #_%4 [%1 \"%\"]) % #(g)"),
            "(fn [%1 %2 %3] (f %1 %3 [%1 \"%\"])) % (fn [] (g))"
        );
    }

    #[test]
    fn metadata() {
        let form = &read("^s64 ^:export ^{:a 1} ^(~> User) x").unwrap()[0];
        assert_eq!(form.to_string(), "^s64 ^:export ^{:a 1} ^(~> User) x");
        assert_eq!(form.meta.len(), 4);
        assert_ne!(form, &read("x").unwrap()[0]);
    }

    /// Printing and rereading gives an equal form.
    #[test]
    fn round_trips() {
        let text =
            r#"(defn f "doc\t\u0001" ^s64 [^u8 x] (if (< x 0x10) -1.50 \u00a0)) 'q @a #{\\ \"}"#;
        let forms = read(text).unwrap();
        let again: String = forms.iter().map(|f| format!("{f}\n")).collect();
        assert_eq!(read(&again).unwrap(), forms);
    }

    #[test]
    fn incomplete_is_not_invalid() {
        for text in [
            "(a", "[1 (2)", "{:a", "#{", "#(a", "\"abc", "\"a\\", "'", "^s64", "^", "#_",
            "(a ; b)", "\\",
        ] {
            assert!(read(text).unwrap_err().incomplete, "{text}");
        }
        for text in [
            ")",
            "(]",
            "{:a}",
            "{:a 1 :a 2}",
            "#{1 1}",
            "#(a #(b))",
            "#(a %&)",
            "#(a %0)",
            "#(a %21)",
            "#(a %x)",
            "#()",
            "1x",
            "1.",
            "1/2",
            "0x",
            "3r9",
            "\\foo",
            "\"\\q\"",
            "\\uD800",
            ":",
            "a/",
            "/a",
            "#foo",
            "^1 x",
            "^a 1",
            "1e999",
            "##foo",
            "999999999999999999999999999999999999999999",
        ] {
            assert!(!read(text).unwrap_err().incomplete, "{text}");
        }
        let deep = "(".repeat(100_000);
        assert!(!read(&deep).unwrap_err().incomplete);
    }

    #[test]
    fn spans_are_exact() {
        let mut sources = Sources::default();
        let text = "(a\n  ^t [é b])";
        let file = sources.add("test", text);
        let form = &read_all(file, text).unwrap()[0];
        let Kind::List(items) = &form.kind else { unreachable!() };
        assert_eq!(sources.snippet(items[1].span), "[é b]");
        assert_eq!(sources.location(items[1].span), "test:2:6");
        let Kind::Vector(items) = &items[1].kind else { unreachable!() };
        assert_eq!(sources.location(items[1].span), "test:2:9");
    }
}
