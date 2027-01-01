//! Async calls that a session has started and that go on while its code doesn't run.
//!
//! The components' store does something only while its event loop runs. The session runs
//! it when all of its own code waits, and stops it once a call is done.

use crate::bridge::Signature;
use crate::flow::Flow;
use crate::host::{Host, Running};
use crate::standard::{self, Ready};
use crate::wasi::Wasi;
use abel_compiler::wit::Import;
use std::collections::HashMap;
use std::future::{Future, poll_fn};
use std::ops::Bound::{Excluded, Included, Unbounded};
use std::pin::{Pin, pin};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::task::Poll;
use tokio::sync::{Notify, oneshot};
use wasmtime::component::{Accessor, Func, Val};
use wasmtime::{Result, Trap, format_err};

/// Tells whoever waits that the user wants to stop.
#[derive(Default)]
pub struct Signal {
    count: AtomicU64,
    changed: Notify,
}

impl Signal {
    pub fn send(&self) {
        self.count.fetch_add(1, Ordering::SeqCst);
        self.changed.notify_waiters();
    }

    /// How often it was sent.
    pub fn count(&self) -> u64 {
        self.count.load(Ordering::SeqCst)
    }

    /// Waits until it has been sent more often than this.
    async fn after(&self, count: u64) {
        loop {
            // This must exist before the check, or it could miss a change.
            let changed = self.changed.notified();
            if self.count() > count {
                return;
            }
            changed.await;
        }
    }
}

/// What `stop` waits for, by the number of the call.
pub type Stops = Arc<Mutex<HashMap<u32, oneshot::Receiver<()>>>>;

/// A call that has started. The session knows it by a small number, which another can have
/// once this has ended.
pub struct Call {
    /// The number that no other call has, for `stop`.
    ticket: u32,
    pub import: Import,
    pub expected: Expected,
    /// Where the session wants the result.
    pub to: u32,
    /// For a write, the resources in the items, by their numbers.
    lent: Option<Vec<u32>>,
    /// The set of the session that it is in, or zero.
    pub set: u32,
    result: oneshot::Receiver<Result<Vec<Val>>>,
    stop: Option<oneshot::Sender<()>>,
}

/// What a call returns.
#[derive(Clone)]
pub enum Expected {
    /// The result of an import.
    Result(Arc<Signature>),
    /// What an operation of a stream or future did.
    Items(Arc<Flow>),
    /// Bytes of standard input.
    Input,
}

/// A call that starts.
pub struct New {
    pub id: u32,
    pub ticket: u32,
    pub import: Import,
    pub expected: Expected,
    pub to: u32,
    pub lent: Option<Vec<u32>>,
}

/// A call that has ended, with its result unless it was cancelled.
pub type Ended = (u32, Result<Option<Val>>);

/// The function that callers import to learn that a call must be cancelled.
pub fn stop(stops: &Stops, ticket: u32) -> impl Future<Output = Result<()>> + Send + use<> {
    let stopped = stops.lock().unwrap().remove(&ticket);
    async move {
        // Callers rely on having to wait.
        tokio::task::yield_now().await;
        if let Some(stopped) = stopped
            && stopped.await.is_ok()
        {
            return Ok(());
        }
        std::future::pending().await
    }
}

impl Host {
    /// Starts a call, returning its number.
    pub fn begin(
        &self,
        running: &mut Running,
        import: &Import,
        (func, signature): (Func, Arc<Signature>),
        mut args: Vec<Val>,
        to: u32,
    ) -> Result<u32> {
        self.give(running, &signature, &mut args)?;
        let (id, ticket) = (running.new_id(), running.next_ticket());
        let args = signature.caller_args(ticket, args);
        let import = import.clone();
        let expected = Expected::Result(signature);
        self.spawn(running, New { id, ticket, import, expected, to, lent: None }, func, args)?;
        Ok(id)
    }

    /// Starts a call of a function that also waits for `stop`.
    pub fn spawn(&self, running: &mut Running, new: New, func: Func, args: Vec<Val>) -> Result<()> {
        let New { id, ticket, import, expected, to, lent } = new;
        let (done, result) = oneshot::channel();
        let (stop, stopped) = oneshot::channel();
        self.stops.lock().unwrap().insert(ticket, stopped);
        running.store.spawn(async move |accessor: &Accessor<Wasi>| {
            let mut results = [Val::Bool(false)];
            let ended = func.call_concurrent(accessor, &args, &mut results).await;
            // If nobody waits for it, the session has given up.
            let _ = done.send(ended.map(|()| results.to_vec()));
            Ok(())
        })?;
        let call = Call { ticket, import, expected, to, lent, set: 0, result, stop: Some(stop) };
        running.calls.insert(id, call);
        Ok(())
    }

    /// Starts to read standard input into memory at `to`.
    pub fn read_input(&self, running: &mut Running, to: u32, ready: Ready) -> Result<()> {
        let (done, result) = oneshot::channel();
        running.store.spawn(async move |_: &Accessor<Wasi>| {
            // Bytes that nobody wants any more must stay for the next read.
            while !done.is_closed() {
                if let Some(read) = ready.read(standard::ROOM) {
                    let bytes = read.unwrap_or_default().into_iter().map(Val::U8).collect();
                    let _ = done.send(Ok(vec![Val::List(bytes)]));
                    break;
                }
                tokio::time::sleep(standard::PAUSE).await;
            }
            Ok(())
        })?;
        let import = Import { module: "abel".into(), name: "read-line".into(), suspends: true };
        let ticket = running.next_ticket();
        let expected = Expected::Input;
        let call = Call { ticket, import, expected, to, lent: None, set: 0, result, stop: None };
        running.calls.insert(standard::INPUT, call);
        Ok(())
    }

    /// Runs the components until one of the calls that `is_wanted` accepts has ended.
    /// Returns `None` if `signal` is sent before that.
    ///
    /// Calls have turns. New ones get the lowest free numbers, so if the lowest number always went
    /// first, a busy session would never get to the others, and would keep what they returned.
    pub fn next_ended(
        &self,
        running: &mut Running,
        is_wanted: impl Fn(u32, &Call) -> bool,
        (signal, count): (&Signal, u64),
    ) -> Result<Option<Ended>> {
        let Running { store, calls, last_ended, .. } = running;
        store.set_epoch_deadline(1);
        let next = store.run_concurrent(async |_| {
            let mut stopped = pin!(signal.after(count));
            poll_fn(|cx| {
                let last = *last_ended;
                for range in [(Excluded(last), Unbounded), (Unbounded, Included(last))] {
                    let calls = calls.range_mut(range);
                    for (id, call) in calls.filter(|(id, call)| is_wanted(**id, call)) {
                        if let Poll::Ready(result) = Pin::new(&mut call.result).poll(cx) {
                            let result = result.unwrap_or_else(|_| Err(format_err!("it was lost")));
                            *last_ended = *id;
                            return Poll::Ready(Some((*id, result)));
                        }
                    }
                }
                stopped.as_mut().poll(cx).map(|()| None)
            })
            .await
        });
        let Some((id, result)) = self.runtime.block_on(next)? else { return Ok(None) };
        // A call that returned at once never asked for this.
        self.stops.lock().unwrap().remove(&calls[&id].ticket);
        let signature = match calls[&id].expected.clone() {
            Expected::Input => return Ok(Some((id, result.map(|mut values| values.pop())))),
            Expected::Result(signature) => signature,
            Expected::Items(flow) => {
                let lent = calls.get_mut(&id).unwrap().lent.take();
                let finish = |mut values: Vec<Val>| {
                    values.pop().map(|value| flow.finish(running, lent, value)).transpose()
                };
                return Ok(Some((id, result.and_then(finish))));
            }
        };
        let has_result = signature.has_result();
        let result = result.map(|mut values| match values.pop() {
            // A function without a result returns an item that means nothing.
            Some(Val::List(mut items)) => match (items.pop(), has_result) {
                (Some(item), true) => Some(item),
                (Some(_), false) => Some(Val::Tuple(Vec::new())),
                (None, _) => None,
            },
            _ => unreachable!("callers return lists"),
        });
        let result = match result {
            Ok(Some(mut value)) => {
                self.take(running, &signature, &mut value)?;
                Ok(Some(value))
            }
            result => result,
        };
        Ok(Some((id, result)))
    }

    /// Cancels a call and waits until it has ended. It may have returned before that.
    pub fn cancel(
        &self,
        running: &mut Running,
        id: u32,
        (signal, count): (&Signal, u64),
    ) -> Result<Option<Val>> {
        if let Some(stop) = running.calls.get_mut(&id).and_then(|call| call.stop.take()) {
            let _ = stop.send(());
        }
        let turn = running.last_ended;
        let ended = self.next_ended(running, |other, _| other == id, (signal, count))?;
        running.last_ended = turn;
        match ended {
            Some((_, result)) => result,
            None => Err(Trap::Interrupt.into()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use abel_compiler::{Compiler, NoLoader};
    use abel_wit::Packages;
    use std::sync::atomic::AtomicU32;
    use std::time::Duration;
    use tokio::time::sleep;

    const WIT: &str = include_str!("../tests/suspend/wait.wit");

    /// Counts the calls of the host that are active.
    struct Active(Arc<AtomicU32>);

    impl Active {
        fn new(count: &Arc<AtomicU32>) -> Self {
            count.fetch_add(1, Ordering::SeqCst);
            Self(count.clone())
        }
    }

    impl Drop for Active {
        fn drop(&mut self) {
            self.0.fetch_sub(1, Ordering::SeqCst);
        }
    }

    fn host(engine: &wasmtime::Engine) -> (Host, Arc<AtomicU32>) {
        let mut host = Host::new(engine);
        let active = Arc::new(AtomicU32::new(0));
        let mut source = host.linker.instance("demo:wait/source").unwrap();
        let count = active.clone();
        source
            .func_wrap_concurrent("fetch", move |_, (key,): (String,)| {
                let active = Active::new(&count);
                Box::pin(async move {
                    // `slow` never comes back by itself.
                    sleep(Duration::from_millis(if key.contains("slow") { 1 << 40 } else { 1 }))
                        .await;
                    drop(active);
                    Ok((key.to_uppercase(),))
                })
            })
            .unwrap();
        source
            .func_wrap_concurrent("pick", |_, (a, all, n): (String, Vec<String>, i64)| {
                Box::pin(async move {
                    Ok((match all.get(..n as usize) {
                        Some(found) => Ok(found.to_vec()),
                        None => Err(format!("{a} has no {n}")),
                    },))
                })
            })
            .unwrap();
        source
            .func_wrap_concurrent("pause", |_, (ms,): (u32,)| {
                Box::pin(async move {
                    sleep(Duration::from_millis(ms.into())).await;
                    Ok(())
                })
            })
            .unwrap();
        (host, active)
    }

    fn text(text: &str) -> Val {
        Val::String(text.into())
    }

    /// The host's calls, and those of a component that calls the host, are cancelled
    /// through their callers. Others go on.
    #[test]
    fn calls_can_be_cancelled() {
        let app = Packages::parse(WIT, Some("plain")).unwrap();
        let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(app.clone()));
        compiler.load_file("app.abel", include_str!("../tests/suspend/app.abel")).unwrap();
        let app = app.build(&compiler).unwrap().bytes;
        let engine = wasmtime::Engine::default();
        let (mut host, active) = host(&engine);
        host.add("app", &app).unwrap();
        let packages = Packages::parse(WIT, None).unwrap();
        let running = &mut host.start(&packages).unwrap();
        let import = |module: &str, name: &str| Import {
            module: format!("demo:wait/{module}"),
            name: name.into(),
            suspends: true,
        };
        let signal = (&Signal::default(), 0);
        let begin = |host: &mut Host, running: &mut Running, import: Import, args| {
            let found = host.find(running, &import, &packages).unwrap();
            host.begin(running, &import, found, args, 0).unwrap()
        };
        let next = |host: &Host, running: &mut Running| {
            let (id, result) = host.next_ended(running, |_, _| true, signal).unwrap().unwrap();
            running.calls.remove(&id);
            (id, result.unwrap())
        };
        let count = || active.load(Ordering::SeqCst);

        let host = &mut host;
        let first = standard::INPUT + 1;
        begin(host, running, import("source", "fetch"), vec![text("a")]);
        assert_eq!(next(host, running), (first, Some(text("A"))));
        begin(host, running, import("jobs", "greet"), vec![text("al")]);
        assert_eq!(next(host, running), (first, Some(text("hello al, KEY-AL and al"))));
        begin(host, running, import("source", "pause"), vec![Val::U32(1)]);
        assert_eq!(next(host, running), (first, Some(Val::Tuple(Vec::new()))));
        let names = Val::List(vec![text("a"), text("b")]);
        let args = vec![text("x"), names.clone(), Val::S64(2)];
        begin(host, running, import("source", "pick"), args);
        let found = Val::Result(Ok(Some(Box::new(names))));
        assert_eq!(next(host, running), (first, Some(found)));

        for (module, name) in [("source", "fetch"), ("jobs", "greet"), ("jobs", "nested")] {
            let slow = begin(host, running, import(module, name), vec![text("slow")]);
            let other = begin(host, running, import("source", "fetch"), vec![text("b")]);
            assert_eq!(next(host, running), (other, Some(text("B"))));
            assert_eq!(count(), 1, "{name}");
            assert_eq!(host.cancel(running, slow, signal).unwrap(), None);
            running.calls.remove(&slow);
            assert_eq!(count(), 0, "{name}");
        }
        // Cancelling comes too late for this one.
        let quick = begin(host, running, import("source", "fetch"), vec![text("c")]);
        let other = begin(host, running, import("source", "pause"), vec![Val::U32(20)]);
        let (_, result) = host.next_ended(running, |id, _| id == other, signal).unwrap().unwrap();
        result.unwrap();
        assert_eq!(host.cancel(running, quick, signal).unwrap(), Some(text("C")));
        assert_eq!(host.stops.lock().unwrap().len(), 0);
    }

    /// A call that has ended gets its turn, even if others start and end all the time.
    #[test]
    fn calls_have_turns() {
        let (mut host, _) = host(&wasmtime::Engine::default());
        let packages = Packages::parse(WIT, None).unwrap();
        let running = &mut host.start(&packages).unwrap();
        let signal = (&Signal::default(), 0);
        let begin = |host: &mut Host, running: &mut Running, name: &str, arg| {
            let module = "demo:wait/source".into();
            let import = Import { module, name: name.into(), suspends: true };
            let found = host.find(running, &import, &packages).unwrap();
            host.begin(running, &import, found, vec![arg], 0).unwrap()
        };
        let all: Vec<_> = (0..4).map(|_| begin(&mut host, running, "fetch", text("a"))).collect();
        let mut ended = Vec::new();
        for _ in &all {
            // After this, all others have ended.
            let turn = running.last_ended;
            let pause = begin(&mut host, running, "pause", Val::U32(30));
            host.next_ended(running, |id, _| id == pause, signal).unwrap().unwrap().1.unwrap();
            running.calls.remove(&pause);
            running.last_ended = turn;

            let (id, _) = host.next_ended(running, |_, _| true, signal).unwrap().unwrap();
            running.calls.remove(&id);
            ended.push(id);
            // A new one has the number of the last one.
            assert_eq!(begin(&mut host, running, "fetch", text("b")), id);
        }
        assert_eq!(ended, all);
    }
}
