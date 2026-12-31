//! Measures how long the released `abel` takes, and fails if it misses the targets of
//! `DESIGN.md`: `cargo bench -p abel-cli`. What doesn't depend on the computer is compared by
//! `crates/abel-session/tests/performance.rs`.
//!
//! Other programs only ever make this slower, so the fastest of several runs counts, and a
//! target is only missed if more runs don't help.

use std::io::Write;
use std::process::{Command, ExitCode, Stdio};
use std::time::{Duration, Instant};

const ROUNDS: usize = 15;
/// How often to try again when a target is missed.
const ATTEMPTS: usize = 4;
/// Forms in one session, to tell what one takes.
const FORMS: usize = 40;

/// Runs a session on some text.
fn session(text: &str) -> Duration {
    let start = Instant::now();
    let mut child = Command::new(env!("CARGO_BIN_EXE_abel"))
        .arg("repl")
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(text.as_bytes()).unwrap();
    assert!(child.wait().unwrap().success(), "{text}");
    start.elapsed()
}

fn repeated(form: impl Fn(usize) -> String) -> String {
    (0..FORMS).map(form).collect()
}

fn main() -> ExitCode {
    let small = repeated(|i| format!("(+ {i} 2)\n"));
    let function = repeated(|i| format!("(defn f{i} [x] (if (< x {i}) [x] (conj [] {i})))\n"));
    let sequence = repeated(|i| format!("(reduce + 0 (map inc [{i} 2 3]))\n"));
    let texts = ["", &small, &function, &sequence];
    let mut best = [Duration::MAX; 4];
    // The first run of a new program is slow, because the system checks it.
    session("");
    for attempt in 1..=ATTEMPTS {
        for _ in 0..ROUNDS {
            for (text, best) in texts.iter().zip(&mut best) {
                *best = session(text).min(*best);
            }
        }
        let start = best[0];
        let one = |i: usize| best[i].saturating_sub(start) / FORMS as u32;
        let measures = [
            ("start a session", start, 100),
            ("evaluate `(+ 1 2)`", one(1), 20),
            ("define a function", one(2), 20),
            ("evaluate a pipeline", one(3), 20),
        ];
        let is_met =
            |(_, time, limit): &(&str, Duration, u64)| *time < Duration::from_millis(*limit);
        let met = measures.iter().all(is_met);
        if met || attempt == ATTEMPTS {
            for measure in &measures {
                let (name, time, limit) = measure;
                let verdict = if is_met(measure) { "" } else { ", MISSED" };
                let ms = time.as_secs_f64() * 1000.0;
                println!("{name:20} {ms:6.1} ms of {limit}{verdict}");
            }
            return if met { ExitCode::SUCCESS } else { ExitCode::FAILURE };
        }
    }
    unreachable!()
}
