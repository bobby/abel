//! `abel.string`, compared with what Rust does.

use abel_compiler::NoLoader;
use abel_compiler::emit::Options;
use abel_session::Session;
use abel_syntax::read_all;
use abel_wit::Packages;
use std::fmt::Write;
use std::path::Path;

/// The tables of `library/case.abel`, from Rust's.
fn tables() -> String {
    let mut text = "\
;;; How characters change case, for `change-char` and `add-special`. Made from Rust's tables by
;;; `UPDATE_EXPECTED=1 cargo test -p abel-session --test strings`.
"
    .to_owned();
    let quoted = |c: char| match u32::from(c) {
        0x20..0x7f => c.to_string(),
        code @ ..0x10000 => format!("\\u{code:04x}"),
        _ => c.to_string(),
    };
    for (name, is_upper) in [("upper", true), ("lower", false)] {
        // First and last, what the first becomes, and the step.
        let mut ranges: Vec<(char, char, char, u32)> = Vec::new();
        let mut special = String::new();
        for c in '\0'..=char::MAX {
            let new: Vec<char> = match is_upper {
                true => c.to_uppercase().collect(),
                false => c.to_lowercase().collect(),
            };
            if let [a, b, ..] = new[..] {
                let third = new.get(2).copied().unwrap_or(' ');
                special.extend([c, a, b, third].map(quoted));
            } else if new[0] != c {
                let (code, target) = (u32::from(c), u32::from(new[0]));
                let last = ranges.last_mut().filter(|(first, last, to, known)| {
                    let step = code - u32::from(*last);
                    (step == *known || *known == 0 && step <= 2)
                        && target.wrapping_sub(code)
                            == u32::from(*to).wrapping_sub(u32::from(*first))
                });
                match last {
                    Some((_, last, _, step)) => {
                        *step = code - u32::from(*last);
                        *last = c;
                    }
                    None => ranges.push((c, c, new[0], 0)),
                }
            }
        }
        let ranges: String = ranges
            .iter()
            .flat_map(|(a, b, c, step)| {
                [quoted(*a), quoted(*b), quoted(*c), (*step).max(1).to_string()]
            })
            .collect();
        for (kind, table) in [("ranges", ranges), ("special", special)] {
            write!(text, "\n(defn ^:private {name}-{kind} ^string []\n  \"{table}\")\n").unwrap();
        }
    }
    text
}

#[test]
fn case_tables_are_those_of_rust() {
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("../abel-compiler/src/library/case.abel");
    let new = tables();
    if std::env::var_os("UPDATE_EXPECTED").is_some() {
        std::fs::write(&file, &new).unwrap();
    }
    assert!(std::fs::read_to_string(file).unwrap() == new, "update the tables");
}

fn session() -> Session {
    let options = Options { checked: true, fault: None, names: false, naive: false };
    let mut session =
        Session::with_options(Box::new(NoLoader), Packages::default(), options).unwrap();
    eval(&mut session, "(ns user (:require [abel.string :as s]))");
    session
}

fn eval(session: &mut Session, text: &str) -> String {
    let file = session.compiler.sources.add("test", text);
    let mut last = String::new();
    for form in read_all(file, text).unwrap() {
        last = match session.eval(&form) {
            Ok(found) => found.to_string(),
            Err(e) => panic!("{}", e.render(&session.compiler.sources, false)),
        };
        session.check_memory().unwrap();
    }
    last
}

fn quoted(text: &str) -> String {
    let text = text.chars().map(|c| match c {
        '"' | '\\' => format!("\\{c}"),
        c if c.is_control() => format!("\\u{:04x}", u32::from(c)),
        c => c.to_string(),
    });
    format!("\"{}\"", text.collect::<String>())
}

/// Each character is alone, because `Σ` depends on what is around it.
#[test]
fn every_character_changes_case_as_in_rust() {
    let session = &mut session();
    let all: Vec<char> = ('\0'..='\u{1ffff}').collect();
    for chunk in all.chunks(8000) {
        let text: String = chunk.iter().flat_map(|c| [*c, ' ']).collect();
        for (name, new) in
            [("upper-case", text.to_uppercase()), ("lower-case", text.to_lowercase())]
        {
            let form = format!("(= (s/{name} {}) {})", quoted(&text), quoted(&new));
            assert_eq!(eval(session, &form), "true : bool", "{name} from {:?}", chunk[0]);
        }
    }
}

/// Random numbers (xorshift), so that failures can be repeated.
struct Random(u64);

impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }

    fn text(&mut self, letters: &[&str], most: usize) -> String {
        (0..self.below(most + 1)).map(|_| letters[self.below(letters.len())]).collect()
    }
}

#[test]
fn functions_agree_with_rust() {
    let session = &mut session();
    let random = &mut Random(0x9e37_79b9_7f4a_7c15);
    let list = |items: Vec<&str>| {
        let items: Vec<_> = items.into_iter().map(quoted).collect();
        format!("[{}]", items.join(" "))
    };
    for _ in 0..250 {
        let text = random.text(&["a", "b", "é", "😀", ",", "ab"], 9);
        let part = random.text(&["a", "b", "é", "😀", ","], 2);
        let new = random.text(&["x", "a", "€"], 2);
        let lines = random.text(&["\n", "\r\n", "\r", "a", "é"], 6);
        let spaced = random.text(&[" ", "\t", "\n", "\u{3000}", "\u{a0}", "a", "é", "\r"], 7);
        let words = random.text(&["Σ", "ß", "a", "É", " ", "1", "σ", "Ǆ", "İ"], 7);
        let limit = random.below(4) + 1;
        let (t, p, n) = (quoted(&text), quoted(&part), quoted(&new));
        let mut checks = vec![
            (format!("(s/includes? {t} {p})"), text.contains(&part).to_string()),
            (format!("(s/starts-with? {t} {p})"), text.starts_with(&part).to_string()),
            (format!("(s/ends-with? {t} {p})"), text.ends_with(&part).to_string()),
            (format!("(s/replace {t} {p} {n})"), quoted(&text.replace(&part, &new))),
            (format!("(s/replace-first {t} {p} {n})"), quoted(&text.replacen(&part, &new, 1))),
            (
                format!("(s/split-once {t} {p})"),
                match text.split_once(&part) {
                    Some((a, b)) => format!("(some (tuple {} {}))", quoted(a), quoted(b)),
                    None => "(none)".to_owned(),
                },
            ),
            (format!("(s/split-lines {})", quoted(&lines)), list(lines.lines().collect())),
            (
                format!("(s/trim-newline {})", quoted(&lines)),
                quoted(lines.trim_end_matches(['\n', '\r'])),
            ),
            (format!("(s/trim {})", quoted(&spaced)), quoted(spaced.trim())),
            (format!("(s/triml {})", quoted(&spaced)), quoted(spaced.trim_start())),
            (format!("(s/trimr {})", quoted(&spaced)), quoted(spaced.trim_end())),
            (format!("(s/blank? {})", quoted(&spaced)), spaced.trim().is_empty().to_string()),
            (format!("(s/upper-case {})", quoted(&words)), quoted(&words.to_uppercase())),
            (format!("(s/lower-case {})", quoted(&words)), quoted(&words.to_lowercase())),
            (
                format!("(s/upper-case-ascii {})", quoted(&words)),
                quoted(&words.to_ascii_uppercase()),
            ),
            (
                format!("(s/lower-case-ascii {})", quoted(&words)),
                quoted(&words.to_ascii_lowercase()),
            ),
            (format!("(s/reverse {t})"), quoted(&text.chars().rev().collect::<String>())),
            (format!("(s/join {p} (s/split {t} {p}))"), t.clone()),
        ];
        if !part.is_empty() {
            checks.push((format!("(s/split {t} {p})"), list(text.split(&part).collect())));
            checks.push((
                format!("(s/split {t} {p} {limit})"),
                list(text.splitn(limit, &part).collect()),
            ));
        }
        let all: Vec<_> =
            checks.iter().map(|(form, expected)| format!("(= {form} {expected})")).collect();
        let found = eval(session, &format!("[{}]", all.join(" ")));
        let found = found.trim_start_matches('[').split([' ', ']']);
        for (found, check) in found.zip(&all) {
            assert_eq!(found, "true", "{check}");
        }
    }
}
