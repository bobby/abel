//! The formatter, tried on the code of this repository.

use abel_syntax::{Sources, Token, format, read_all, tokens};
use std::path::{Path, PathBuf};

fn files(directory: &Path, found: &mut Vec<PathBuf>) {
    for entry in directory.read_dir().unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            files(&path, found);
        } else if path.extension().is_some_and(|e| e == "abel") {
            found.push(path);
        }
    }
}

fn all(directories: &[&str]) -> Vec<(PathBuf, String)> {
    let root = match std::env::var_os("FORMAT_ROOT") {
        Some(root) => root.into(),
        None => Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."),
    };
    let mut found = Vec::new();
    directories.iter().for_each(|directory| files(&root.join(directory), &mut found));
    assert!(!found.is_empty());
    let read = |path: PathBuf| {
        let text = std::fs::read_to_string(&path).unwrap();
        (path, text)
    };
    found.into_iter().map(read).collect()
}

/// `UPDATE_EXPECTED=1` formats them.
#[test]
fn the_library_and_examples_are_formatted() {
    let mut wrong = Vec::new();
    for (path, text) in all(&["crates/abel-compiler/src/library", "examples"]) {
        let new = format(&text).unwrap();
        if new != text {
            match std::env::var_os("UPDATE_EXPECTED") {
                Some(_) => std::fs::write(&path, new).unwrap(),
                None => wrong.push(path),
            }
        }
    }
    assert!(wrong.is_empty(), "these aren't formatted: {wrong:#?}");
}

/// Spaces and line breaks are all that changes, and a second time changes nothing.
#[test]
fn formatting_keeps_the_code() {
    fn parts(text: &str) -> Vec<Token<'_>> {
        let part = |token: &Token| !matches!(token, Token::Space(_));
        let trimmed = |token| match token {
            Token::Comment(text) => Token::Comment(text.trim_end()),
            token => token,
        };
        tokens(text).filter(part).map(trimmed).collect()
    }
    for (path, text) in all(&["crates", "examples", "tests"]) {
        assert_eq!(tokens(&text).map(Token::text).collect::<String>(), text);
        let Ok(new) = format(&text) else { continue };
        assert_eq!(parts(&new), parts(&text), "{path:?}");
        let read = |text: &str| read_all(Sources::default().add("", text), text).unwrap();
        assert_eq!(read(&new), read(&text), "{path:?}");
        assert_eq!(format(&new).unwrap(), new, "{path:?}");
        // Wherever the lines were.
        let flat: String = tokens(&text)
            .map(|token| match token {
                Token::Space(space) if space.contains('\n') => "\n",
                token => token.text(),
            })
            .collect();
        let again = format(&format(&flat).unwrap()).unwrap();
        assert_eq!(parts(&again), parts(&text), "{path:?}");
    }
}

fn check(cases: &[(&str, &str)]) {
    for (text, expected) in cases {
        let found = format(text).unwrap();
        assert_eq!(found.trim_end(), *expected, "{text}");
        assert_eq!(format(&found).unwrap(), found, "{text}");
    }
}

#[test]
fn space_is_regular() {
    check(&[
        ("( a   b )[ c ]", "(a b) [c]"),
        ("(a)(b)\"c\"\\d", "(a) (b) \"c\" \\d"),
        ("{:a 1 , :b 2,}", "{:a 1, :b 2}"),
        ("^ s64   x ' y ~@ z #_ w", "^s64 x 'y ~@z #_w"),
        ("\r\n\r\n(a)\r\n\r\n\r\n\r\n(b)\r\n", "(a)\n\n(b)"),
        ("(a\n\n\n b\n\n)", "(a\n\n  b)"),
        ("(a \"x  \n   y\"   b)", "(a \"x  \n   y\" b)"),
        ("(a) ;  x  \n;; y\n(b)", "(a) ;  x\n;; y\n(b)"),
        ("(a b) ; x\n      c", "(a b) ; x\nc"),
    ]);
    assert_eq!(format("").unwrap(), "");
    assert_eq!(format("\n ; x").unwrap(), "; x\n");
    assert!(format("(a").is_err());
}

#[test]
fn comments_keep_brackets_off_their_line() {
    check(&[
        ("(a ; x\n)", "(a ; x\n  )"),
        ("[;; x\n a]", "[;; x\n a]"),
        ("(let [a 1 ; x\n b 2] a)", "(let [a 1 ; x\n      b 2] a)"),
    ]);
}

#[test]
fn lines_are_indented() {
    check(&[
        // Below the first argument, or by two if the author wants that or there is none.
        ("(f a\nb)", "(f a\n   b)"),
        ("(f a\n  b\nc)", "(f a\n  b\n  c)"),
        ("(f\na\nb)", "(f\n  a\n  b)"),
        ("((f) a\nb)", "((f) a\n b)"),
        ("[a\nb]", "[a\n b]"),
        ("#{a\nb}", "#{a\n  b}"),
        ("(map #( f  %\n% )\nx)", "(map #(f %\n         %)\n     x)"),
        ("(f ^s64 a\nb)", "(f ^s64 a\n   b)"),
        ("(f a\n  ; x\n  b)", "(f a\n  ; x\n  b)"),
        // Bodies.
        ("(when a\nb)", "(when a\n  b)"),
        ("(defn f [a]\nb)", "(defn f [a]\n  b)"),
        ("(deftest a\nb)", "(deftest a\n  b)"),
        ("(with-thing a\nb)", "(with-thing a\n  b)"),
        ("(extend A B\n(c [d]\ne))", "(extend A B\n  (c [d]\n    e))"),
        ("(do a\nb)", "(do a\n    b)"),
        ("(do\na\nb)", "(do\n  a\n  b)"),
        // The second of two that belong together.
        ("(cond a\nb\n:else\nc)", "(cond a\n        b\n      :else\n        c)"),
        ("(match a\n(b)\nc\n_ d)", "(match a\n  (b)\n    c\n  _ d)"),
        ("(match a\n#_x\n(b)\nc)", "(match a\n  #_x\n  (b)\n    c)"),
        ("(let [a\nb\nc d]\ne)", "(let [a\n        b\n      c d]\n  e)"),
        ("(f [a\nb\nc])", "(f [a\n    b\n    c])"),
        ("{:a\n1\n:b 2}", "{:a\n   1\n :b 2}"),
    ]);
}
