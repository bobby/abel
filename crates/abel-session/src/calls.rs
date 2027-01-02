//! Async calls that a session has started and that go on while its code doesn't run.
//!
//! A store of components does something only while its event loop runs. The session runs those of
//! all stores when all of its own code waits, and stops them once a call is done.

use crate::adapter::{CANCELLED, UNSTARTED};
use crate::copy::{Handle, Memory, Passed};
use crate::flow::Lent;
use crate::host::{Callee, Found, Host, OPERATION, Running, allow, failed};
use crate::standard::{self, Ready};
use crate::wasi::Wasi;
use abel_compiler::wit::Import;
use std::collections::HashMap;
use std::future::{Future, poll_fn};
use std::ops::Bound::{Excluded, Included, Unbounded};
use std::pin::{Pin, pin};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll};
use tokio::sync::{Notify, oneshot};
use wasmtime::component::{Accessor, ComponentNamedList, Lower, TypedFunc};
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
    /// The number by which the session knows it, or did.
    pub id: u32,
    /// The number that no other call has, for `stop`.
    pub ticket: u32,
    /// The group of the adapter that makes it, and its store.
    pub group: usize,
    pub store: usize,
    pub import: Import,
    pub expected: Expected,
    /// Where the session wants the result.
    pub to: u32,
    /// What the function gets, unless the call never starts.
    given: Vec<(Handle, u32)>,
    /// The set of the session that it is in, or zero.
    pub set: u32,
    reply: Reply,
    stop: Option<oneshot::Sender<()>>,
}

/// What a call returns.
pub enum Expected {
    /// The result of an import.
    Result(Found),
    /// What an operation of a stream or future did. A write has what it was lent.
    Items { source: usize, is_future: bool, lent: Option<Lent> },
    /// Bytes of standard input.
    Input,
}

/// What an adapter says about a call that has ended, or what was read from standard input.
pub enum Answer {
    Value(u64),
    /// What the session is told, if no adapter was asked.
    Event([i32; 2]),
    Bytes(Vec<u8>),
}

/// A call that starts.
pub struct New {
    pub id: u32,
    pub group: usize,
    pub import: Import,
    pub expected: Expected,
    pub to: u32,
    pub given: Vec<(Handle, u32)>,
}

/// The function that adapters import to learn that a call must be cancelled.
pub fn stop(stops: &Stops, ticket: u32) -> impl Future<Output = Result<()>> + Send + use<> {
    let stopped = stops.lock().unwrap().remove(&ticket);
    async move {
        // Adapters rely on having to wait.
        tokio::task::yield_now().await;
        if let Some(stopped) = stopped
            && stopped.await.is_ok()
        {
            return Ok(());
        }
        std::future::pending().await
    }
}

/// A call that ends the event loops: one that something waits for, or one that nothing does, by its
/// place.
#[derive(Clone, Copy)]
enum Ended {
    Call(u32),
    Forgotten(usize),
}

/// Where the answer of a call is.
enum Reply {
    Waiting(oneshot::Receiver<Result<Answer>>),
    Here(Result<Answer>),
    Taken,
}

impl Call {
    /// Finds out whether the answer is there.
    fn is_ready(&mut self, cx: &mut Context<'_>) -> bool {
        if let Reply::Waiting(answer) = &mut self.reply
            && let Poll::Ready(answer) = Pin::new(answer).poll(cx)
        {
            self.reply = Reply::Here(answer.unwrap_or_else(|_| Err(format_err!("it was lost"))));
        }
        matches!(self.reply, Reply::Here(_))
    }

    /// One that has ended before it began, with its ticket and store.
    pub fn ended((ticket, store): (u32, usize), new: New, answer: Answer) -> Self {
        let New { id, group, import, expected, to, given } = new;
        let (reply, stop) = (Reply::Here(Ok(answer)), None);
        Self { id, ticket, group, store, import, expected, to, given, set: 0, reply, stop }
    }

    /// Lets its adapter cancel it.
    pub fn ask_to_stop(&mut self) {
        if let Some(stop) = self.stop.take() {
            let _ = stop.send(());
        }
    }

    fn take(&mut self) -> Result<Answer> {
        match std::mem::replace(&mut self.reply, Reply::Taken) {
            Reply::Here(answer) => answer,
            _ => unreachable!("the answer is there"),
        }
    }
}

impl Running {
    /// Lets calls go on that nothing waits for.
    pub fn forget(&mut self, is_needed: impl Fn(u32, &Call) -> bool) {
        let forgotten = self.calls.extract_if(.., |id, call| !is_needed(*id, call));
        // The one for standard input leaves what nobody wants.
        let goes_on = |call: &Call| {
            !matches!(call.reply, Reply::Taken) && !matches!(call.expected, Expected::Input)
        };
        self.forgotten.extend(forgotten.map(|(_, call)| call).filter(goes_on));
    }
}

impl Host {
    /// Calls a function that isn't async for the session's code. Returns its result unless that
    /// belongs in memory.
    pub fn call_sync(
        &self,
        running: &mut Running,
        import: &Import,
        found: &Found,
        params: &[u64],
        memory: &mut dyn Memory,
    ) -> Result<Option<u64>> {
        let Callee::Sync(func) = found.func else { unreachable!("it isn't async") };
        let (group, called) = (found.group, found.called());
        let mut passed = Passed::arguments(&called.params, memory.data(), &params[..called.count])?;
        self.give(running, group, &mut passed)?;
        let (bytes, at, addresses) = passed.finish();
        let (freed_at, freed) = self.take_freed(running, group)?;
        let args = (bytes, at, addresses, freed_at, freed);
        let (answer,) = self.call(running, group, (import, func), args)?;
        let Some(result) = &called.result else { return Ok(None) };
        if called.is_in_memory {
            let to = (memory, params[called.count] as u32);
            self.take_result(running, (group, result), answer, to)?;
            return Ok(None);
        }
        Ok(Some(match result.only_handle() {
            Some(handle) => running.add(group, handle, answer as u32).into(),
            None => answer,
        }))
    }

    /// Starts a call of an async function, returning its number.
    pub fn begin(
        &self,
        running: &mut Running,
        import: &Import,
        found: Found,
        params: &[u64],
        memory: &mut dyn Memory,
    ) -> Result<u32> {
        let Callee::Async(func) = found.func else { unreachable!("it is async") };
        let (group, called) = (found.group, found.called());
        let mut passed = Passed::arguments(&called.params, memory.data(), &params[..called.count])?;
        let to = if called.is_in_memory { params[called.count] as u32 } else { 0 };
        let given = self.give(running, group, &mut passed)?;
        let (bytes, at, addresses) = passed.finish();
        let (freed_at, freed) = self.take_freed(running, group)?;
        let (id, import) = (running.new_id(), import.clone());
        let new = New { id, group, import, expected: Expected::Result(found), to, given };
        self.spawn(running, new, func, |ticket| (ticket, bytes, at, addresses, freed_at, freed))?;
        Ok(id)
    }

    /// Starts a call of an adapter that also waits for `stop`. `args` gets the number for that.
    pub fn spawn<P: ComponentNamedList + Lower + Send + Sync + 'static>(
        &self,
        running: &mut Running,
        new: New,
        func: TypedFunc<P, (u64,)>,
        args: impl FnOnce(u32) -> P,
    ) -> Result<()> {
        let New { id, group, import, expected, to, given } = new;
        let (ticket, number) = (running.next_ticket(), running.live[&group].store);
        let (done, answer) = oneshot::channel();
        let (stop, stopped) = oneshot::channel();
        self.stops.lock().unwrap().insert(ticket, stopped);
        let args = args(ticket);
        running.store(self, number).spawn(async move |accessor: &Accessor<Wasi>| {
            let answer = func.call_concurrent(accessor, args).await;
            // If nobody waits for it, its store is gone.
            let _ = done.send(answer.map(|(answer,)| Answer::Value(answer)));
            Ok(())
        })?;
        let (store, reply, stop) = (number, Reply::Waiting(answer), Some(stop));
        let call =
            Call { id, ticket, group, store, import, expected, to, given, set: 0, reply, stop };
        running.calls.insert(id, call);
        Ok(())
    }

    /// Starts to read standard input into memory at `to`.
    pub fn read_input(&self, running: &mut Running, to: u32, ready: Ready) -> Result<()> {
        let (done, answer) = oneshot::channel();
        running.store(self, 0).spawn(async move |_: &Accessor<Wasi>| {
            // Bytes that nobody wants any more must stay for the next read.
            while !done.is_closed() {
                if let Some(read) = ready.read(standard::ROOM) {
                    let _ = done.send(Ok(Answer::Bytes(read.unwrap_or_default())));
                    break;
                }
                tokio::time::sleep(standard::PAUSE).await;
            }
            Ok(())
        })?;
        let import = Import { module: OPERATION.into(), name: "read-line".into(), suspends: true };
        let (ticket, expected) = (running.next_ticket(), Expected::Input);
        // No adapter makes this one.
        let (group, store, given, reply) = (usize::MAX, 0, Vec::new(), Reply::Waiting(answer));
        let call = Call {
            id: standard::INPUT,
            ticket,
            group,
            store,
            import,
            expected,
            to,
            given,
            set: 0,
            reply,
            stop: None,
        };
        running.calls.insert(standard::INPUT, call);
        Ok(())
    }

    /// Runs the components until one of the calls that `is_wanted` accepts has ended, and returns
    /// its number and answer. Returns `None` if `signal` is sent before that. If this fails, a store
    /// is lost.
    pub fn next_ended(
        &self,
        running: &mut Running,
        is_wanted: impl Fn(u32, &Call) -> bool,
        (signal, count): (&Signal, u64),
    ) -> Result<Option<(u32, Answer)>> {
        loop {
            running.stores.values_mut().for_each(allow);
            let (ended, failures) =
                self.runtime.block_on(run(running, &is_wanted, (signal, count)));
            let mut failure = None;
            // What has ended elsewhere comes the next time.
            for (number, error) in failures {
                // It isn't known because of which call.
                let first = running.calls.values().find(|call| call.store == number);
                let import = first.map(|call| call.import.clone()).unwrap_or(Import {
                    module: OPERATION.into(),
                    name: "task".into(),
                    suspends: true,
                });
                running.lose(self, number, &import);
                failure.get_or_insert(failed(&import, error));
            }
            if let Some(failure) = failure {
                return Err(failure);
            }
            let (ticket, store, import, answer) = match ended {
                None => return Ok(None),
                Some(Ended::Call(id)) => {
                    let call = running.calls.get_mut(&id).expect("it has ended");
                    (call.ticket, call.store, call.import.clone(), call.take())
                }
                Some(Ended::Forgotten(index)) => {
                    let call = &mut running.forgotten[index];
                    (call.ticket, call.store, call.import.clone(), call.take())
                }
            };
            // A call that returned at once never asked for this.
            self.stops.lock().unwrap().remove(&ticket);
            let answer = answer.map_err(|error| {
                running.lose(self, store, &import);
                failed(&import, error)
            })?;
            match ended {
                Some(Ended::Forgotten(index)) => {
                    let call = running.forgotten.swap_remove(index);
                    self.end_forgotten(running, call, answer)?;
                }
                Some(Ended::Call(id)) => return Ok(Some((id, answer))),
                None => unreachable!("this was handled above"),
            }
        }
    }

    fn end_forgotten(&self, running: &mut Running, call: Call, answer: Answer) -> Result<()> {
        let answer = self.settle(running, &call, answer)?;
        self.discard(running, call, answer)
    }

    /// Cancels a call and waits until it has ended. Returns `None` if it didn't return before that.
    pub fn cancel(
        &self,
        running: &mut Running,
        id: u32,
        (signal, count): (&Signal, u64),
    ) -> Result<Option<Answer>> {
        if let Some(call) = running.calls.get_mut(&id) {
            call.ask_to_stop();
        }
        let turn = running.last_ended;
        let ended = self.next_ended(running, |other, _| other == id, (signal, count))?;
        running.last_ended = turn;
        let Some((_, answer)) = ended else {
            // It doesn't want to end.
            let call = &running.calls[&id];
            let (number, import) = (call.store, call.import.clone());
            running.lose(self, number, &import);
            return Err(Trap::Interrupt.into());
        };
        let call = running.calls.remove(&id).expect("it has ended");
        let answer = self.settle(running, &call, answer);
        running.calls.insert(id, call);
        answer
    }

    /// Finds out whether a call was cancelled. Drops what it was given if it never started.
    fn settle(&self, running: &mut Running, call: &Call, answer: Answer) -> Result<Option<Answer>> {
        match (&call.expected, &answer) {
            (Expected::Result(_), Answer::Value(value)) => match *value as u32 {
                CANCELLED => Ok(None),
                UNSTARTED => self.drop_given(running, call.group, &call.given).map(|()| None),
                _ => Ok(Some(answer)),
            },
            _ => Ok(Some(answer)),
        }
    }
}

/// Runs the event loops of all stores at the same time, until something has ended or the signal is
/// sent. Each loop is asked to end, because one that is dropped may be in the middle of something.
///
/// Calls have turns. New ones get the lowest free numbers, so if the lowest number always went
/// first, a busy session would never get to the others, and would keep what they returned.
async fn run(
    running: &mut Running,
    is_wanted: impl Fn(u32, &Call) -> bool,
    (signal, count): (&Signal, u64),
) -> (Option<Ended>, Vec<(usize, wasmtime::Error)>) {
    let Running { stores, calls, forgotten, last_ended, .. } = running;
    let is_over = &AtomicBool::new(false);
    let loops = stores.iter_mut().map(|(number, store)| {
        let ends = move |_: &mut Context<'_>| match is_over.load(Ordering::Relaxed) {
            true => Poll::Ready(()),
            false => Poll::Pending,
        };
        (*number, Some(Box::pin(store.run_concurrent(async move |_| poll_fn(ends).await))))
    });
    let mut loops: Vec<_> = loops.collect();
    let mut stopped = pin!(signal.after(count));
    let (mut ended, mut failures) = (None, Vec::new());
    poll_fn(|cx| {
        // What happens in one doesn't wake the others.
        loop {
            let was_over = is_over.load(Ordering::Relaxed);
            for (number, one) in &mut loops {
                if let Some(Poll::Ready(result)) = one.as_mut().map(|one| one.as_mut().poll(cx)) {
                    *one = None;
                    if let Err(error) = result {
                        is_over.store(true, Ordering::Relaxed);
                        failures.push((*number, error));
                    }
                }
            }
            if was_over {
                let are_done = loops.iter().all(|(_, one)| one.is_none());
                return if are_done { Poll::Ready(()) } else { Poll::Pending };
            }
            if is_over.load(Ordering::Relaxed) {
                continue;
            }
            let last = *last_ended;
            let mut ranges = [(Excluded(last), Unbounded), (Unbounded, Included(last))];
            ended = ranges.iter_mut().find_map(|range| {
                calls.range_mut(*range).find_map(|(id, call)| {
                    (is_wanted(*id, call) && call.is_ready(cx)).then_some(Ended::Call(*id))
                })
            });
            match ended {
                Some(Ended::Call(id)) => *last_ended = id,
                _ => {
                    let ready = forgotten.iter_mut().position(|call| call.is_ready(cx));
                    ended = ready.map(Ended::Forgotten);
                }
            }
            if ended.is_none() && stopped.as_mut().poll(cx).is_pending() {
                return Poll::Pending;
            }
            is_over.store(true, Ordering::Relaxed);
        }
    })
    .await;
    (ended, failures)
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

    /// Memory in which a test puts arguments, and finds results.
    #[derive(Default)]
    struct Heap(Vec<u8>);

    impl Memory for Heap {
        fn data(&mut self) -> &mut [u8] {
            &mut self.0
        }

        fn allocate(&mut self, size: u32, align: u32) -> Result<u32> {
            let at = self.0.len().next_multiple_of(align as usize);
            self.0.resize(at + size as usize, 0);
            Ok(at as u32)
        }
    }

    impl Heap {
        fn text(&mut self, text: &str) -> [u64; 2] {
            let at = self.0.len();
            self.0.extend(text.bytes());
            [at as u64, text.len() as u64]
        }

        fn words(&mut self, words: &[u64]) -> u64 {
            let at = self.allocate(0, 8).unwrap();
            self.0.extend(words.iter().flat_map(|word| (*word as u32).to_le_bytes()));
            at.into()
        }

        fn word(&self, at: u32) -> u32 {
            u32::from_le_bytes(self.0[at as usize..][..4].try_into().unwrap())
        }

        fn text_at(&self, at: u32) -> &str {
            let [from, size] = [at, at + 4].map(|at| self.word(at) as usize);
            std::str::from_utf8(&self.0[from..from + size]).unwrap()
        }
    }

    struct Test {
        host: Host,
        running: Running,
        packages: Packages,
        active: Arc<AtomicU32>,
        memory: Heap,
        signal: Signal,
    }

    const SOURCE: &str = "demo:wait/source";

    impl Test {
        fn new(component: Option<&[u8]>) -> Self {
            let (mut host, active) = host(&wasmtime::Engine::default());
            if let Some(component) = component {
                host.add("app", component).unwrap();
            }
            let packages = Packages::parse(WIT, None).unwrap();
            let (running, memory) = (host.start(), Heap::default());
            Self { host, running, packages, active, memory, signal: Signal::default() }
        }

        /// Starts a call whose result has up to 16 bytes.
        fn begin(&mut self, module: &str, name: &str, args: &[u64]) -> u32 {
            let import = Import { module: module.into(), name: name.into(), suspends: true };
            let found = self.host.find(&mut self.running, &import, &self.packages).unwrap();
            let to = self.memory.allocate(16, 8).unwrap();
            let args = [args, &[to.into()]].concat();
            self.host.begin(&mut self.running, &import, found, &args, &mut self.memory).unwrap()
        }

        /// Starts a call with a text.
        fn ask(&mut self, module: &str, name: &str, text: &str) -> u32 {
            let text = self.memory.text(text);
            self.begin(module, name, &text)
        }

        fn end(&mut self, id: u32, answer: Answer) -> u32 {
            let Answer::Value(answer) = answer else { panic!("it is a call") };
            let call = self.running.calls.remove(&id).unwrap();
            let Expected::Result(found) = &call.expected else { panic!("it is an import") };
            if let Some(result) = &found.called().result {
                let to = (&mut self.memory as &mut dyn Memory, call.to);
                let result = (found.group, result);
                self.host.take_result(&mut self.running, result, answer, to).unwrap();
            }
            call.to
        }

        /// Waits for the next call, and returns where its result is.
        fn next(&mut self) -> (u32, u32) {
            let signal = (&self.signal, 0);
            let (id, answer) =
                self.host.next_ended(&mut self.running, |_, _| true, signal).unwrap().unwrap();
            (id, self.end(id, answer))
        }

        fn next_text(&mut self) -> (u32, &str) {
            let (id, at) = self.next();
            (id, self.memory.text_at(at))
        }

        fn cancel(&mut self, id: u32) -> Option<Answer> {
            self.host.cancel(&mut self.running, id, (&self.signal, 0)).unwrap()
        }

        fn active(&self) -> u32 {
            self.active.load(Ordering::SeqCst)
        }

        /// How many blocks the adapters still have, apart from those that the next call gives up.
        fn blocks(&self) -> u32 {
            let count = |live: &crate::host::Live| {
                let memory = live.view.as_le_slice(&self.running.stores[&live.store]);
                let arenas = crate::host::Live::arenas(memory).unwrap();
                let all = arenas.iter().map(|(at, _)| {
                    crate::copy::number(memory, at + crate::adapter::arena::COUNT, 4).unwrap()
                });
                all.sum::<u32>() - live.freed.iter().map(|(_, count)| count).sum::<u32>()
            };
            self.running.live.values().map(count).sum()
        }
    }

    const FIRST: u32 = standard::INPUT + 1;

    /// The host's calls, and those of a component that calls the host, are cancelled
    /// through their adapters. Others go on.
    #[test]
    fn calls_can_be_cancelled() {
        let app = Packages::parse(WIT, Some("plain")).unwrap();
        let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(app.clone()));
        compiler.load_file("app.abel", include_str!("../tests/suspend/app.abel")).unwrap();
        let app = app.build(&compiler).unwrap().bytes;
        let test = &mut Test::new(Some(&app));
        test.ask(SOURCE, "fetch", "a");
        assert_eq!(test.next_text(), (FIRST, "A"));
        test.ask("demo:wait/jobs", "greet", "al");
        assert_eq!(test.next_text(), (FIRST, "hello al, KEY-AL and al"));
        test.begin(SOURCE, "pause", &[1]);
        assert_eq!(test.next().0, FIRST);
        // These arguments have to be in memory.
        let (x, a, b) = (test.memory.text("x"), test.memory.text("a"), test.memory.text("b"));
        let names = test.memory.words(&[a, b].concat());
        let args = test.memory.words(&[x[0], x[1], names, 2, 2, 0]);
        test.begin(SOURCE, "pick", &[args]);
        let (_, at) = test.next();
        assert_eq!([0, 8].map(|offset| test.memory.word(at + offset)), [0, 2]);
        let list = test.memory.word(at + 4);
        assert_eq!([list, list + 8].map(|at| test.memory.text_at(at)), ["a", "b"]);

        for (module, name) in
            [(SOURCE, "fetch"), ("demo:wait/jobs", "greet"), ("demo:wait/jobs", "nested")]
        {
            let slow = test.ask(module, name, "slow");
            let other = test.ask(SOURCE, "fetch", "b");
            assert_eq!(test.next_text(), (other, "B"));
            assert_eq!(test.active(), 1, "{name}");
            assert!(test.cancel(slow).is_none());
            test.running.calls.remove(&slow);
            assert_eq!(test.active(), 0, "{name}");
        }
        // Cancelling comes too late for this one.
        let quick = test.ask(SOURCE, "fetch", "c");
        let other = test.begin(SOURCE, "pause", &[20]);
        let signal = (&test.signal, 0);
        let ended = test.host.next_ended(&mut test.running, |id, _| id == other, signal);
        assert_eq!(ended.unwrap().unwrap().0, other);
        test.running.calls.remove(&other);
        let answer = test.cancel(quick).unwrap();
        let at = test.end(quick, answer);
        assert_eq!(test.memory.text_at(at), "C");
        assert_eq!(test.host.stops.lock().unwrap().len(), 0);
        assert_eq!(test.blocks(), 0);
    }

    /// A call that has ended gets its turn, even if others start and end all the time.
    #[test]
    fn calls_have_turns() {
        let test = &mut Test::new(None);
        let all: Vec<_> = (0..4).map(|_| test.ask(SOURCE, "fetch", "a")).collect();
        let mut ended = Vec::new();
        for _ in &all {
            // After this, all others have ended.
            let turn = test.running.last_ended;
            let pause = test.begin(SOURCE, "pause", &[30]);
            let signal = (&test.signal, 0);
            let found = test.host.next_ended(&mut test.running, |id, _| id == pause, signal);
            assert_eq!(found.unwrap().unwrap().0, pause);
            test.running.calls.remove(&pause);
            test.running.last_ended = turn;

            let (id, _) = test.next();
            ended.push(id);
            // A new one has the number of the last one.
            assert_eq!(test.ask(SOURCE, "fetch", "b"), id);
        }
        assert_eq!(ended, all);
    }

    /// Memory of an adapter is free again although a call stays open, and a call that nothing waits
    /// for gives up what it returns.
    #[test]
    fn open_calls_keep_only_their_own_memory() {
        let test = &mut Test::new(None);
        let slow = test.ask(SOURCE, "fetch", "slow");
        let long = "x".repeat(50_000);
        let mut size = 0;
        for round in 0..200 {
            test.memory.0.clear();
            let all = [0; 3].map(|_| test.ask(SOURCE, "fetch", &long));
            for _ in all {
                assert_eq!(test.next_text().1.len(), long.len());
            }
            let live = test.running.live.values().next().unwrap();
            if round == 5 {
                size = live.view.len();
            }
            assert!(round < 5 || live.view.len() == size, "round {round}");
        }
        // Its own block and what it was passed.
        assert_eq!(test.blocks(), 2);
        test.ask(SOURCE, "fetch", "forgotten");
        test.running.forget(|id, _| id == slow);
        test.begin(SOURCE, "pause", &[20]);
        test.next();
        test.begin(SOURCE, "pause", &[1]);
        test.next();
        assert!(test.running.forgotten.is_empty());
        assert!(test.cancel(slow).is_none());
        assert_eq!(test.blocks(), 0);
    }
}
