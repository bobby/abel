//! Measures calls as they are now and through an adapter: `cargo run --release -p adapters --example
//! measure_adapters`.

use abel_wit::Packages;
use adapters::bridge::Memory;
use adapters::{Host, Plain, build};
use std::time::{Duration, Instant};

const WIT: &str = "package demo:speed;
interface speed {
  record point { x: s64, name: string }
  add: func(a: s64, b: s64) -> s64;
  add-later: async func(a: s64, b: s64) -> s64;
  text: func(a: string) -> string;
  text-later: async func(a: string) -> string;
  points: func(all: list<point>) -> list<point>;
  points-later: async func(all: list<point>) -> list<point>;
  numbers: func(all: list<s64>) -> list<s64>;
  pass: async func(data: stream<u8>) -> stream<u8>;
}
world provider { export speed; }
world app { import speed; }";

const CODE: &str = "(ns provider)
(defn ^:export add [a b] (+ a b))
(defn ^:export add-later [a b] (+ a b))
(defn ^:export text [a] a)
(defn ^:export text-later [a] a)
(defn ^:export points [all] all)
(defn ^:export points-later [all] all)
(defn ^:export numbers [all] all)
(defn ^:export pass [data] data)";

fn main() {
    let provider = build(&Packages::parse(WIT, Some("provider")).unwrap(), CODE);
    let packages = Packages::parse(WIT, Some("app")).unwrap();
    let mut host = Host::new(&packages, "demo:speed/speed", &provider, |_| {}).unwrap();
    let mut memory = Plain::default();
    let hello = memory.allocate(5, 1).unwrap();
    memory.data()[hello as usize..][..5].copy_from_slice(b"hello");
    let points = memory.allocate(16_000, 8).unwrap();
    for i in 0..1000 {
        let at = (points + 16 * i) as usize;
        memory.data()[at..][..8].copy_from_slice(&u64::from(i).to_le_bytes());
        memory.data()[at + 8..][..4].copy_from_slice(&hello.to_le_bytes());
        memory.data()[at + 12..][..4].copy_from_slice(&5u32.to_le_bytes());
    }
    let calls: [(&str, [u64; 2], u32); 7] = [
        ("add", [1, 2], 2000),
        ("text", [hello.into(), 5], 2000),
        ("points", [points.into(), 1000], 20),
        ("numbers", [points.into(), 2000], 50),
        ("add-later", [1, 2], 2000),
        ("text-later", [hello.into(), 5], 2000),
        ("points-later", [points.into(), 1000], 20),
    ];
    for (name, args, count) in calls {
        let function = host.function(name).unwrap();
        let mut best = [Duration::MAX; 2];
        for _ in 0..40 {
            for (is_new, best) in [false, true].into_iter().zip(&mut best) {
                let start = Instant::now();
                for _ in 0..count {
                    let mut own = std::mem::take(&mut memory);
                    let to = function.room(&mut own).unwrap();
                    match is_new {
                        true => host.call(&function, &mut own, &args, to).unwrap(),
                        false => host.call_now(&function, &mut own, &args, to).unwrap(),
                    };
                    memory = own;
                    memory.free_after(points + 16_000);
                }
                *best = (*best).min(start.elapsed() / count);
            }
        }
        let [now, new] = best.map(|time| time.as_secs_f64() * 1e6);
        println!("{name:14} now {now:8.2} µs   adapter {new:8.2} µs   {:5.2}", new / now);
    }

    // As a session does it: what is read is copied to its memory.
    const CHUNK: usize = 1 << 16;
    let pass = host.function("pass").unwrap();
    let (given, got) = (host.stream("pass", 0).unwrap(), host.stream("pass", 1).unwrap());
    let data = vec![b'x'; CHUNK];
    let mut found = vec![0; CHUNK];
    let mut best = Duration::MAX;
    for _ in 0..10 {
        let [reader, writer] = host.make(given).unwrap();
        let to = pass.room(&mut memory).unwrap();
        host.call(&pass, &mut memory, &[reader.into()], to).unwrap();
        let same = memory.data()[to as usize].into();
        let start = Instant::now();
        for _ in 0..160 {
            let write = host.write(given, writer, &data).unwrap();
            let read = host.read(got, same, CHUNK as u32).unwrap();
            let answer = host.end(read).unwrap();
            assert_eq!(host.read_bytes(answer, &mut found).unwrap() >> 4, CHUNK as u32);
            let answer = host.end(write).unwrap();
            host.written(answer).unwrap();
        }
        best = best.min(start.elapsed());
        host.close(given, true, writer).unwrap();
        host.close(got, false, same).unwrap();
    }
    println!("streams: {:.0} MB/s", (160 * CHUNK) as f64 / 1e6 / best.as_secs_f64());
}
