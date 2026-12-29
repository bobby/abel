//! Cancels a suspended export at each of its suspension points and checks that its
//! frames and handles are released.

use m0::forward::encode;
use std::pin::Pin;
use std::task::{Context, Poll};
use std::time::Duration;
use tokio::time::{Sleep, sleep};
use wasmtime::component::{
    Component, Destination, Linker, Source, StreamConsumer, StreamProducer, StreamReader,
    StreamResult, Val, VecBuffer,
};
use wasmtime::{Engine, Result, Store, StoreContextMut};
use wit_parser::Resolve;

/// Three bytes after 20 ms, then the end.
struct ThreeBytes(Option<Pin<Box<Sleep>>>);

impl<D> StreamProducer<D> for ThreeBytes {
    type Item = u8;
    type Buffer = VecBuffer<u8>;
    fn poll_produce<'a>(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        _: StoreContextMut<'a, D>,
        mut to: Destination<'a, u8, VecBuffer<u8>>,
        finish: bool,
    ) -> Poll<Result<StreamResult>> {
        let Some(sleep) = &mut self.0 else {
            return Poll::Ready(Ok(StreamResult::Dropped));
        };
        if sleep.as_mut().poll(cx).is_pending() {
            return match finish {
                true => Poll::Ready(Ok(StreamResult::Cancelled)),
                false => Poll::Pending,
            };
        }
        self.0 = None;
        to.set_buffer(vec![1, 2, 3].into());
        Poll::Ready(Ok(StreamResult::Completed))
    }
}

/// Accepts everything, but only after 20 ms.
struct Late {
    sleep: Pin<Box<Sleep>>,
    sum: u32,
    done: Option<futures::channel::oneshot::Sender<u32>>,
}

impl<D> StreamConsumer<D> for Late {
    type Item = u8;
    fn poll_consume(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        store: StoreContextMut<D>,
        mut source: Source<'_, u8>,
        finish: bool,
    ) -> Poll<Result<StreamResult>> {
        if self.sleep.as_mut().poll(cx).is_pending() {
            return match finish {
                true => Poll::Ready(Ok(StreamResult::Cancelled)),
                false => Poll::Pending,
            };
        }
        let mut buffer = Vec::with_capacity(16);
        source.read(store, &mut buffer)?;
        self.sum += buffer.iter().map(|b| *b as u32).sum::<u32>();
        Poll::Ready(Ok(StreamResult::Completed))
    }
}

impl Drop for Late {
    fn drop(&mut self) {
        let _ = self.done.take().unwrap().send(self.sum);
    }
}

fn component(source: &str, name: &str) -> String {
    let mut resolve = Resolve::default();
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/wit/cancel.wit");
    let (package, _) = resolve.push_path(path).unwrap();
    let world = resolve.select_world(&[package], Some(name)).unwrap();
    let wasm = encode(&mut wat::parse_str(source).unwrap(), &resolve, world).unwrap();
    // Name the component so that it can be nested in another one.
    let text = wasmprinter::print_bytes(wasm).unwrap();
    text.replacen("(component", &format!("(component ${name}"), 1)
}

/// Both components, with the worker's exports connected to the boss's imports.
fn composed() -> String {
    let worker = component(include_str!("worker.wat"), "worker");
    let boss = component(include_str!("boss.wat"), "boss");
    format!(
        r#"(component
          (import "demo:cancel/host" (instance $host
            (export "gate" (func async (param "ms" u32) (result u32)))
            (export "source" (func async (result (stream u8))))
            (export "sink" (func async (param "s" (stream u8)) (result u32)))))
          {worker}
          {boss}
          (instance $w (instantiate $worker (with "demo:cancel/host" (instance $host))))
          (instance $b (instantiate $boss
            (with "demo:cancel/host" (instance $host))
            (with "demo:cancel/jobs" (instance $w "demo:cancel/jobs"))))
          (export "cancel-at" (func $b "cancel-at"))
          (export "live" (func $b "live")))"#
    )
}

#[test]
fn cancelling_at_each_suspension_point_releases_everything() -> Result<()> {
    const CANCELLED: u32 = 4;
    let engine = Engine::default();
    let component = Component::new(&engine, composed())?;
    let mut linker = Linker::<()>::new(&engine);
    let mut host = linker.instance("demo:cancel/host")?;
    let wait = |ms: u32| sleep(Duration::from_millis(ms.into()));
    host.func_wrap_concurrent("gate", move |_, (ms,): (u32,)| {
        Box::pin(async move {
            wait(ms).await;
            Ok((ms,))
        })
    })?;
    host.func_wrap_concurrent("source", move |accessor, (): ()| {
        Box::pin(async move {
            // Suspend here too, so that opening the stream can be cancelled.
            wait(5).await;
            let bytes = ThreeBytes(Some(Box::pin(wait(20))));
            accessor.with(|store| Ok((StreamReader::new(store, bytes)?,)))
        })
    })?;
    host.func_wrap_concurrent("sink", move |accessor, (stream,): (StreamReader<u8>,)| {
        Box::pin(async move {
            let (done, sum) = futures::channel::oneshot::channel();
            let late = Late { sleep: Box::pin(wait(20)), sum: 0, done: Some(done) };
            accessor.with(|store| stream.pipe(store, late))?;
            Ok((sum.await?,))
        })
    })?;

    // Time is simulated, so each cancellation lands at a known point.
    let runtime =
        tokio::runtime::Builder::new_current_thread().enable_time().start_paused(true).build()?;
    let cases = [
        (5, "both calls pending", CANCELLED),
        (20, "one call pending", CANCELLED),
        (32, "opening the source", CANCELLED),
        (45, "blocked reading", CANCELLED),
        (65, "blocked writing, with a call pending", CANCELLED),
        (500, "finished", 1000 + (10 + 30) + (1 + 2 + 3) + 4),
    ];
    for (ms, point, expected) in cases {
        let (outcome, live) = runtime.block_on(async {
            let mut store = Store::new(&engine, ());
            let instance = linker.instantiate_async(&mut store, &component).await?;
            let run = instance.get_typed_func::<(u32,), (u32,)>(&mut store, "cancel-at")?;
            let live = instance.get_func(&mut store, "live").unwrap();
            // Repeating it in one instance shows that nothing builds up.
            let mut outcome = 0;
            for _ in 0..3 {
                outcome = run.call_async(&mut store, (ms,)).await?.0;
            }
            let mut frames = [Val::U32(0)];
            live.call_async(&mut store, &[], &mut frames).await?;
            // Let the host side of dropped streams finish, then check that no
            // task, stream, waitable set or handle is left.
            store.run_concurrent(async |_| wait(100).await).await?;
            store.assert_concurrent_state_empty();
            Ok::<_, wasmtime::Error>((outcome, frames[0].clone()))
        })?;
        println!("cancel at {ms} ms, {point}: outcome {outcome}, live frames {live:?}");
        assert_eq!(outcome, expected, "{point}");
        assert_eq!(live, Val::U32(0), "{point}");
    }
    Ok(())
}
