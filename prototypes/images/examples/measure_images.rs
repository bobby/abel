//! Measures how long making and restoring images takes: `cargo run --release -p images --example
//! measure_images`.

use abel_compiler::emit::Options;
use images::{Runtime, Session};
use std::time::{Duration, Instant};

fn best<T>(mut action: impl FnMut() -> T) -> Duration {
    let once = |action: &mut dyn FnMut() -> T| {
        let start = Instant::now();
        let result = action();
        let time = start.elapsed();
        drop(result);
        time
    };
    (0..20).map(|_| once(&mut action)).min().unwrap()
}

fn show(what: &str, session: &mut Session) {
    let image = session.runtime.image();
    let make = best(|| session.runtime.image());
    let restore = best(|| Runtime::restore(&session.engine, &image).unwrap());
    println!(
        "{what:28} {:6} modules {:9.2} MB   make {:8.3} ms   restore {:8.3} ms",
        image.modules(),
        image.bytes() as f64 / 1e6,
        make.as_secs_f64() * 1e3,
        restore.as_secs_f64() * 1e3,
    );
}

fn main() {
    let mut session = Session::new(Options::default());
    session.eval("(+ 1 2)", &mut []).unwrap();
    show("one form", &mut session);
    for count in [10, 100, 1000] {
        let missing = count - session.runtime.image().modules();
        for i in 0..missing {
            session
                .eval(&format!("(defn f{i} [^s64 x] (str \"text\" (+ x {i})))"), &mut [])
                .unwrap();
        }
        show("functions", &mut session);
    }
    let mut session = Session::new(Options::default());
    session.eval("(def data (atom [0]))", &mut []).unwrap();
    for count in [100_000, 1_000_000, 4_000_000] {
        session.eval(&format!("(do (reset! data (vec (range {count}))) 1)"), &mut []).unwrap();
        show("numbers in a vector", &mut session);
    }
}
