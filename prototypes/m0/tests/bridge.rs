//! Runs one guest module through the session bridge and as a real component, with
//! the same host functions, and expects the same results.

use m0::abi::Abi;
use m0::forward::encode;
use m0::session::{Session, State};
use std::pin::Pin;
use std::task::{Context, Poll};
use std::time::Duration;
use wasmtime::component::{
    Component, ComponentType, Destination, Lift, Linker, Lower, Source, StreamAny, StreamConsumer,
    StreamProducer, StreamReader, StreamResult, Val as WitVal, VecBuffer,
};
use wasmtime::{Engine, Result, Store, StoreContextMut, Val};
use wit_parser::Resolve;

#[derive(ComponentType, Lift, Lower, Clone, Debug, PartialEq)]
#[component(record)]
struct Point {
    x: i32,
    label: String,
    tags: Vec<String>,
}

/// Delivers a few items at a time, pausing between them.
struct Slowly<T> {
    items: std::vec::IntoIter<T>,
    paused: bool,
}

impl<T: Clone + Unpin + Send + Sync + 'static, D> StreamProducer<D> for Slowly<T> {
    type Item = T;
    type Buffer = VecBuffer<T>;
    fn poll_produce<'a>(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        _: StoreContextMut<'a, D>,
        mut to: Destination<'a, T, VecBuffer<T>>,
        finish: bool,
    ) -> Poll<Result<StreamResult>> {
        self.paused = !self.paused;
        if self.paused && !finish {
            cx.waker().wake_by_ref();
            return Poll::Pending;
        }
        let items: Vec<T> = self.items.by_ref().take(7).collect();
        if items.is_empty() {
            return Poll::Ready(Ok(StreamResult::Dropped));
        }
        to.set_buffer(items.into());
        Poll::Ready(Ok(StreamResult::Completed))
    }
}

/// Accepts at most five bytes at a time, and reports the sum when dropped.
struct Summing {
    sum: u32,
    chunks: u32,
    done: Option<futures::channel::oneshot::Sender<(u32, u32)>>,
}

impl<D> StreamConsumer<D> for Summing {
    type Item = u8;
    fn poll_consume(
        mut self: Pin<&mut Self>,
        _: &mut Context<'_>,
        store: StoreContextMut<D>,
        mut source: Source<'_, u8>,
        _: bool,
    ) -> Poll<Result<StreamResult>> {
        let mut buffer = Vec::with_capacity(5);
        source.read(store, &mut buffer)?;
        self.sum += buffer.iter().map(|b| *b as u32).sum::<u32>();
        self.chunks += 1;
        Poll::Ready(Ok(StreamResult::Completed))
    }
}

impl Drop for Summing {
    fn drop(&mut self) {
        let _ = self.done.take().unwrap().send((self.sum, self.chunks));
    }
}

fn point(i: u32) -> Point {
    Point {
        x: i as i32,
        label: "l".repeat(i as usize % 5),
        tags: vec!["t".into(); i as usize % 3],
    }
}

fn host(engine: &Engine) -> Linker<State> {
    let mut linker = Linker::<State>::new(engine);
    let mut api = linker.instance("demo:bridge/api").unwrap();
    api.func_wrap("move-point", |mut store, (p, by): (Point, i32)| {
        store.data_mut().log.push(format!("{p:?} by {by}"));
        Ok((Point {
            x: p.x + by,
            label: p.label + "!",
            tags: [p.tags, vec!["new".into()]].concat(),
        },))
    })
    .unwrap();
    api.func_wrap("greet", |_, (name,): (String,)| {
        Ok((format!("hello {name}"),))
    })
    .unwrap();
    api.func_wrap_concurrent("slow-add", |_, (a, b): (u32, u32)| {
        Box::pin(async move {
            tokio::time::sleep(Duration::from_millis(100)).await;
            Ok((a + b,))
        })
    })
    .unwrap();
    api.func_wrap_concurrent("slow-greet", |_, (name,): (String,)| {
        Box::pin(async move { Ok((format!("hello {name}"),)) })
    })
    .unwrap();
    api.func_wrap_concurrent("bytes", |accessor, (n,): (u32,)| {
        Box::pin(async move {
            let items: Vec<u8> = (0..n).map(|i| (i % 251) as u8).collect();
            accessor.with(|store| {
                Ok((StreamReader::new(
                    store,
                    Slowly {
                        items: items.into_iter(),
                        paused: false,
                    },
                )?,))
            })
        })
    })
    .unwrap();
    api.func_wrap_concurrent("points", |accessor, (n,): (u32,)| {
        Box::pin(async move {
            let items: Vec<Point> = (0..n).map(point).collect();
            accessor.with(|store| {
                Ok((StreamReader::new(
                    store,
                    Slowly {
                        items: items.into_iter(),
                        paused: false,
                    },
                )?,))
            })
        })
    })
    .unwrap();
    api.func_wrap_concurrent("sum-bytes", |accessor, (stream,): (StreamReader<u8>,)| {
        Box::pin(async move {
            let (done, sum) = futures::channel::oneshot::channel();
            accessor.with(|store| {
                stream.pipe(
                    store,
                    Summing {
                        sum: 0,
                        chunks: 0,
                        done: Some(done),
                    },
                )
            })?;
            let (sum, chunks) = sum.await?;
            accessor.with(|mut s| {
                s.data_mut()
                    .log
                    .push(format!("many chunks: {}", chunks > 10))
            });
            Ok((sum,))
        })
    })
    .unwrap();
    linker
}

const OWN_MEMORY: &str = r#"
  (memory (export "memory") 1)
  (global $top (mut i32) (i32.const 1024))
  (func $realloc (export "cabi_realloc") (param i32 i32 i32 i32) (result i32)
    (global.set $top (i32.and (i32.add (global.get $top) (i32.const 7)) (i32.const -8)))
    (global.get $top)
    (global.set $top (i32.add (global.get $top) (local.get 3)))
    (if (i32.gt_u (global.get $top) (i32.mul (memory.size) (i32.const 65536)))
      (then (drop (memory.grow (i32.add (i32.const 1) (i32.shr_u (local.get 3) (i32.const 16))))))))"#;
const SESSION_MEMORY: &str = r#"
  (import "session" "memory" (memory 1))
  (import "session" "cabi_realloc" (func $realloc (param i32 i32 i32 i32) (result i32)))"#;

fn guest(memory: &str) -> Vec<u8> {
    let reader = |name, size: u32, max: u32, value| {
        include_str!("reader.wat")
            .replace("NAME", name)
            .replace("BUFFER", &(size * max).to_string())
            .replace("SIZE", &size.to_string())
            .replace("MAX", &max.to_string())
            .replace("VALUE", value)
    };
    // A point is x, label pointer and length, tags pointer and length.
    let readers = reader("bytes", 1, 64, "(i32.load8_u (local.get $p))")
        + &reader(
            "points",
            20,
            10,
            "(i32.add (i32.load (local.get $p)) (i32.add
               (i32.mul (i32.const 1000) (i32.load offset=8 (local.get $p)))
               (i32.mul (i32.const 100000) (i32.load offset=16 (local.get $p)))))",
        );
    let text = include_str!("guest.wat")
        .replace("@MEMORY@", memory)
        .replace("@READERS@", &readers);
    wat::parse_str(text).unwrap()
}

fn resolve() -> (Resolve, wit_parser::WorldId) {
    let mut resolve = Resolve::default();
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/wit/world.wit");
    let (package, _) = resolve.push_path(path).unwrap();
    let world = resolve.select_world(&[package], Some("guest")).unwrap();
    (resolve, world)
}

fn block_on<F: Future>(future: F) -> F::Output {
    tokio::runtime::Builder::new_current_thread()
        .enable_time()
        .build()
        .unwrap()
        .block_on(future)
}

fn number(val: WitVal) -> u32 {
    let WitVal::U32(n) = val else {
        panic!("expected u32, got {val:?}")
    };
    n
}

/// Adds up a returned `stream<u8>`. Resolves once the stream has ended.
fn sum_of(
    store: &mut Store<State>,
    stream: StreamAny,
) -> Result<futures::channel::oneshot::Receiver<(u32, u32)>> {
    let (done, sum) = futures::channel::oneshot::channel();
    let consumer = Summing {
        sum: 0,
        chunks: 0,
        done: Some(done),
    };
    stream
        .try_into_stream_reader::<u8>()?
        .pipe(store, consumer)?;
    Ok(sum)
}

struct Outcome {
    result: u32,
    log: Vec<String>,
    millis: u128,
}

async fn through_bridge(name: &str, n: u32) -> Result<Outcome> {
    let engine = Session::engine();
    let (resolve, world) = resolve();
    let mut session = Session::with_world(&engine, Abi::new(resolve), world, host(&engine)).await?;
    let instance = session.load(guest(SESSION_MEMORY)).await?;
    let start = std::time::Instant::now();
    let args = [Val::I32(n as i32)];
    let result = if name == "run-sync" {
        let f = instance.get_func(&mut session.store, name).unwrap();
        let mut out = [Val::I32(0)];
        f.call_async(&mut session.store, &args, &mut out).await?;
        out[0].unwrap_i32() as u32
    } else {
        let task = session.start(instance, name, &args).await?;
        match session.returned(task).await? {
            WitVal::Stream(stream) => {
                let sum = sum_of(&mut session.store, stream)?;
                // The task goes on writing after returning the stream.
                session.finish().await?;
                session.store.run_concurrent(async |_| sum.await).await??.0
            }
            other => number(other),
        }
    };
    session.finish().await?;
    let millis = start.elapsed().as_millis();
    let state = session.store.data_mut();
    assert_eq!(state.open_handles(), 0, "handles leaked");
    Ok(Outcome {
        result,
        log: std::mem::take(&mut state.log),
        millis,
    })
}

async fn through_component(name: &str, n: u32) -> Result<Outcome> {
    let engine = Engine::default();
    let (resolve, world) = resolve();
    let component = Component::new(&engine, encode(&mut guest(OWN_MEMORY), &resolve, world)?)?;
    let mut store = Store::new(&engine, State::default());
    let instance = host(&engine)
        .instantiate_async(&mut store, &component)
        .await?;
    let func = instance.get_func(&mut store, name).unwrap();
    let start = std::time::Instant::now();
    let mut out = [WitVal::Bool(false)];
    func.call_async(&mut store, &[WitVal::U32(n)], &mut out)
        .await?;
    let [val] = out;
    let result = match val {
        WitVal::Stream(stream) => {
            let sum = sum_of(&mut store, stream)?;
            store.run_concurrent(async |_| sum.await).await??.0
        }
        other => number(other),
    };
    let millis = start.elapsed().as_millis();
    Ok(Outcome {
        result,
        log: std::mem::take(&mut store.data_mut().log),
        millis,
    })
}

fn both(name: &str, n: u32, expected: u32) -> (Outcome, Outcome) {
    let component = block_on(through_component(name, n)).expect("as a component");
    let bridge = block_on(through_bridge(name, n)).expect("through the bridge");
    println!(
        "{name}({n}): component {}, bridge {}",
        component.result, bridge.result
    );
    assert_eq!(component.result, expected, "component result");
    assert_eq!(bridge.result, expected, "bridge result");
    assert_eq!(bridge.log, component.log);
    (component, bridge)
}

#[test]
fn sync_call_with_strings_and_a_record() {
    // Three tags, "pt!", x = 7 + 5, and "hello Abel".
    let (_, bridge) = both("run-sync", 7, 3_000_000 + 3 * 10_000 + 12 * 100 + 10);
    assert_eq!(
        bridge.log,
        [r#"Point { x: 7, label: "pt", tags: ["a", "bcd"] } by 5"#]
    );
}

#[test]
fn concurrent_async_calls() {
    let (component, bridge) = both("run", 1, 33);
    // Each call takes 100 ms, so running them in turn would take 200.
    assert!(component.millis < 190 && bridge.millis < 190);
}

#[test]
fn reads_a_byte_stream() {
    both("run-bytes", 1000, (0..1000).map(|i| i % 251).sum());
}

#[test]
fn reads_a_stream_of_records_the_bridge_has_no_type_for() {
    let expected = (0..100)
        .map(|i| i + 1000 * (i % 5) + 100_000 * (i % 3))
        .sum();
    both("run-points", 100, expected);
}

#[test]
fn writes_a_byte_stream_with_backpressure() {
    let (_, bridge) = both("feed", 1000, 1000);
    assert_eq!(bridge.log, ["many chunks: true"]);
}

#[test]
fn keeps_writing_after_returning_the_stream() {
    both("produce", 1000, 1000);
}
