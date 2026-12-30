//! Compares inferred suspension with what can be reached in random call graphs.

use abel_compiler::{Compiler, NoLoader, NoWit};
use std::fmt::Write;

struct Random(u64);

impl Random {
    fn below(&mut self, limit: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0.wrapping_mul(0x2545_f491_4f6c_dd1d) >> 32) % limit as u64) as usize
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Result {
    Inferred,
    Suspends,
    Never,
}

#[test]
fn random_call_graphs() {
    const COUNT: usize = 7;
    let mut random = Random(0x9e37_79b9_7f4a_7c15);
    let (mut accepted, mut rejected, mut suspending) = (0, 0, 0);
    for _ in 0..600 {
        let results: Vec<_> = (0..COUNT)
            .map(|_| match random.below(10) {
                0 | 1 => Result::Suspends,
                2 | 3 => Result::Never,
                _ => Result::Inferred,
            })
            .collect();
        let calls: Vec<Vec<usize>> = (0..COUNT)
            .map(|_| (0..random.below(3)).map(|_| random.below(COUNT)).collect())
            .collect();
        let mut text = "(defn apply [f x] (f x)) (defn hold [f] (fn [x] (apply f x)))\n".to_owned();
        for i in 0..COUNT {
            let result = match results[i] {
                Result::Inferred => "",
                Result::Suspends => "^(~> s64) ",
                Result::Never => "^s64 ",
            };
            write!(text, "(defn f{i} {result}[^s64 x] (if (zero? x) 0 (+ x 1").unwrap();
            for callee in &calls[i] {
                let call = match random.below(5) {
                    0 => format!("(apply f{callee} x)"),
                    1 => format!("((hold f{callee}) x)"),
                    2 => format!("(let [g (fn [y] (f{callee} y))] (g x))"),
                    3 => format!("((if (zero? x) f{callee} inc) x)"),
                    _ => format!("(f{callee} x)"),
                };
                write!(text, " {call}").unwrap();
            }
            text.push_str(")))\n");
        }
        // Something suspends if it says so, or if it calls something that does.
        let mut suspends: Vec<_> = results.iter().map(|r| *r == Result::Suspends).collect();
        for _ in 0..COUNT {
            for i in 0..COUNT {
                suspends[i] |= results[i] == Result::Inferred
                    && calls[i].iter().any(|callee| suspends[*callee]);
            }
        }
        let broken: Vec<_> = (0..COUNT)
            .filter(|i| results[*i] == Result::Never && calls[*i].iter().any(|c| suspends[*c]))
            .collect();
        let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(NoWit));
        match compiler.load_file("test", &text) {
            Ok(_) => {
                assert!(broken.is_empty(), "{broken:?} should be errors:\n{text}");
                let state = compiler.state();
                for (i, suspends) in suspends.iter().enumerate() {
                    let name = format!("f{i}");
                    let (id, _) = state.defs().find(|(_, def)| def.name == name).unwrap();
                    let ty = if *suspends { "(Fn [s64] (~> s64))" } else { "(Fn [s64] s64)" };
                    assert_eq!(state.signature(id).to_string(), ty, "{name} in\n{text}");
                    suspending += *suspends as usize;
                }
                accepted += 1;
            }
            Err(errors) => {
                assert!(!broken.is_empty(), "{}\n{text}", errors[0].message);
                for error in errors {
                    let named = |i: &usize| error.message.starts_with(&format!("`f{i}` can't"));
                    assert!(broken.iter().any(named), "{}\n{text}", error.message);
                }
                rejected += 1;
            }
        }
    }
    println!("{accepted} accepted with {suspending} that suspend, {rejected} rejected");
    assert!(accepted > 100 && rejected > 100 && suspending > 100);
}
