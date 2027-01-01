//! `abel.json` with the public cases for parsers of JSON. `tests/library/json-test.abel` has more.

use abel_compiler::NoLoader;
use abel_session::Session;
use abel_syntax::read_all;
use abel_wit::Packages;

const CASES: &str = include_str!("../../../tests/json-suite.txt");

/// The bytes that a line of the file writes.
fn bytes(text: &str) -> Vec<u8> {
    let mut all = Vec::new();
    let mut rest = text.as_bytes();
    while let [first, after @ ..] = rest {
        rest = after;
        match first {
            b'\\' => {
                let digits = std::str::from_utf8(&after[..2]).unwrap();
                all.push(u8::from_str_radix(digits, 16).unwrap());
                rest = &after[2..];
            }
            byte => all.push(*byte),
        }
    }
    all
}

#[test]
fn the_public_cases_for_parsers() {
    let mut session = Session::new(Box::new(NoLoader), Packages::wasi()).unwrap();
    let mut eval = |text: &str| {
        let file = session.compiler.sources.add("test", text);
        let form = read_all(file, text).unwrap().remove(0);
        session.eval(&form).map(|value| value.to_string()).unwrap_or_else(|error| {
            panic!("{}", error.render(&session.compiler.sources, false));
        })
    };
    eval("(ns user (:require [abel.json :as json]))");
    // Only text can be read, so bytes that aren't UTF-8 are refused before.
    eval(
        "(defn accepts [^(Array u8) all]
           (match (bytes->string all) (some text) (ok? (json/read text)) (none) false))",
    );
    let mut cases: Vec<(&str, &str, Vec<u8>)> = CASES
        .lines()
        .filter(|line| !line.starts_with('#'))
        .map(|line| {
            let (must, rest) = line.split_once(' ').unwrap();
            let (name, text) = rest.split_once(' ').unwrap_or((rest, ""));
            (must, name, bytes(text))
        })
        .collect();
    assert_eq!(cases.len(), 316);
    cases.push(("n", "structure_100000_opening_arrays", b"[".repeat(100_000)));
    cases.push(("n", "structure_open_array_object", b"[{\"\":".repeat(50_000)));
    let mut wrong = Vec::new();
    for (must, name, bytes) in cases {
        let (bytes, times) = match name {
            "structure_100000_opening_arrays" => (&bytes[..1], 100_000),
            "structure_open_array_object" => (&bytes[..5], 50_000),
            _ => (&bytes[..], 1),
        };
        let list: Vec<_> = bytes.iter().map(u8::to_string).collect();
        let text = format!(
            "(accepts (let [^(Array u8) part (array {})]
               (loop [i 0 ^(Array u8) all (array)]
                 (if (= i {times}) all (recur (inc i) (concat all part))))))",
            list.join(" ")
        );
        let accepts = eval(&text) == "true";
        if (must == "y" && !accepts) || (must == "n" && accepts) {
            wrong.push(format!("{must} {name}"));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}
