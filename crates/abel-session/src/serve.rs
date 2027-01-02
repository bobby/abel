//! Answers HTTP requests with a component.
//!
//! All requests have the same instance, so they share the values of atoms, and those that wait go on
//! at the same time. A trap ends the instance with the requests that are open in it. The next ones get
//! a new one.

use crate::component::Program;
use crate::session::{Error, Session};
use crate::wasi::Wasi;
use abel_syntax::read_all;
use futures::future::{Either, select};
use futures::stream::{FuturesUnordered, StreamExt};
use http::header::{HOST, HeaderValue};
use http::uri::{Authority, Scheme};
use http::{Response, StatusCode};
use http_body_util::{BodyExt, Full};
use hyper::body::Incoming;
use hyper::service::service_fn;
use std::future::poll_fn;
use std::pin::pin;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::task::Poll;
use std::time::Duration;
use tokio::net::TcpListener;
use tokio::sync::{mpsc, oneshot, watch};
use wasmtime::component::{Accessor, Linker, Resource, ResourceType};
use wasmtime::{StoreContextMut, format_err};
use wasmtime_wasi_http::io::TokioIo;
use wasmtime_wasi_http::p3::bindings::{Service, ServicePre};
use wasmtime_wasi_http::{FieldMap, WasiBody, WasiHttpView, p3};

/// How long open requests can take once the server is to stop.
const PATIENCE: Duration = Duration::from_secs(2);

/// Something that the one who serves may want to know.
#[derive(Debug)]
pub enum Event {
    /// A request has an answer, which can still be on its way.
    Answered,
    /// The instance stopped, with all requests that were open in it.
    Stopped(wasmtime::Error),
    /// The handler returned this error instead of an answer.
    Failed(String),
}

/// A request with where its answer goes. Without one, something went wrong.
pub(crate) struct Call {
    pub request: http::Request<Incoming>,
    pub authority: Authority,
    pub answer: oneshot::Sender<Response<WasiBody>>,
}

impl Program {
    /// Answers requests until `stop` changes. Open ones then have a short time to finish.
    pub fn serve(
        &self,
        listener: std::net::TcpListener,
        stop: watch::Receiver<bool>,
        mut event: impl FnMut(Event),
    ) -> wasmtime::Result<()> {
        let service = ServicePre::new(self.host.prepare(&self.joined()?)?)?;
        self.host.block_on(async {
            listener.set_nonblocking(true)?;
            let listener = TcpListener::from_std(listener)?;
            let (calls, mut waiting) = mpsc::channel(64);
            let server = tokio::spawn(listen(listener, stop, calls));
            loop {
                let mut store = self.host.store();
                let instance = match service.instantiate_async(&mut store).await {
                    Ok(instance) => instance,
                    Err(error) => {
                        // It would fail again.
                        server.abort();
                        return Err(error);
                    }
                };
                let answering = store
                    .run_concurrent(async |store| {
                        answer_all(store, &instance, &mut waiting, &mut event).await
                    })
                    .await;
                match answering.flatten() {
                    Ok(()) => return Ok(()),
                    Err(error) => event(Event::Stopped(error)),
                }
            }
        })
    }
}

/// Answers all requests, until nobody can ask any more.
async fn answer_all(
    store: &Accessor<Wasi>,
    instance: &Service,
    waiting: &mut mpsc::Receiver<Call>,
    event: &mut impl FnMut(Event),
) -> wasmtime::Result<()> {
    let mut open = FuturesUnordered::new();
    loop {
        let next = pin!(waiting.recv());
        let call = match open.is_empty() {
            true => next.await,
            false => match select(next, open.next()).await {
                Either::Left((call, _)) => call,
                Either::Right((done, _)) => {
                    event(done.expect("one was open")?);
                    continue;
                }
            },
        };
        match call {
            Some(call) => open.push(answer(store, instance, call)),
            None => return Ok(()),
        }
    }
}

async fn answer(
    store: &Accessor<Wasi>,
    instance: &Service,
    Call { request, authority, answer }: Call,
) -> wasmtime::Result<Event> {
    let request = store.with(|mut store| incoming(store.data_mut(), request, authority));
    match instance.handle(store, request).await? {
        Ok(response) => {
            let response = store.with(|store| response.into_http(store, async { Ok(()) }))?;
            // The client can have left.
            let _ = answer.send(response);
            Ok(Event::Answered)
        }
        Err(error) => Ok(Event::Failed(format!("{error:?}"))),
    }
}

/// A request as components see it.
fn incoming(
    wasi: &mut Wasi,
    request: http::Request<Incoming>,
    authority: Authority,
) -> p3::Request {
    let (parts, body) = request.into_parts();
    let headers = FieldMap::new_immutable(wasi.http().hooks, parts.headers);
    let path = parts.uri.path_and_query().cloned();
    let (scheme, authority) = (Some(Scheme::HTTP), Some(authority));
    // What became of the request's body is only for whoever sends one.
    p3::Request::new(parts.method, scheme, authority, path, headers, None, body).0
}

/// Takes connections until `stop` changes, and passes on their requests.
pub(crate) async fn listen(
    listener: TcpListener,
    mut stop: watch::Receiver<bool>,
    calls: mpsc::Sender<Call>,
) {
    let mut connections = tokio::task::JoinSet::new();
    loop {
        let accepted = match select(pin!(listener.accept()), pin!(stop.changed())).await {
            Either::Left((accepted, _)) => accepted,
            Either::Right(_) => break,
        };
        // Those that are done needn't be kept.
        while connections.try_join_next().is_some() {}
        let Ok((stream, _)) = accepted else {
            // There can be too many open files for a while.
            tokio::time::sleep(Duration::from_millis(50)).await;
            continue;
        };
        let (calls, mut stop) = (calls.clone(), stop.clone());
        connections.spawn(async move {
            let service = service_fn(move |request| respond(request, calls.clone()));
            let connection = hyper::server::conn::http1::Builder::new()
                .serve_connection(TokioIo::new(stream), service);
            let mut connection = pin!(connection);
            let is_stopping = match select(connection.as_mut(), pin!(stop.changed())).await {
                // Clients leave as they like.
                Either::Left(_) => false,
                Either::Right(_) => true,
            };
            if is_stopping {
                connection.as_mut().graceful_shutdown();
                let _ = connection.await;
            }
        });
    }
    drop(calls);
    let all = async { while connections.join_next().await.is_some() {} };
    let _ = tokio::time::timeout(PATIENCE, all).await;
}

async fn respond(
    request: http::Request<Incoming>,
    calls: mpsc::Sender<Call>,
) -> Result<Response<WasiBody>, std::convert::Infallible> {
    let host = request.headers().get(HOST).map(HeaderValue::as_bytes);
    let host = host.and_then(|host| Authority::try_from(host).ok());
    let Some(authority) = request.uri().authority().cloned().or(host) else {
        return Ok(plain(StatusCode::BAD_REQUEST, "The request has no valid `Host`.\n"));
    };
    let (answer, answered) = oneshot::channel();
    let sent = calls.send(Call { request, authority, answer }).await;
    let answer = match sent {
        Ok(()) => answered.await.ok(),
        Err(_) => None,
    };
    let wrong = || {
        let text = "Something went wrong. The server knows more.\n";
        plain(StatusCode::INTERNAL_SERVER_ERROR, text)
    };
    Ok(answer.unwrap_or_else(wrong))
}

fn plain(status: StatusCode, text: &'static str) -> Response<WasiBody> {
    let body = Full::new(text.into()).map_err(|never| match never {}).boxed_unsync();
    let mut response = Response::new(body);
    *response.status_mut() = status;
    response
}

// Sessions

/// The interface that `abel.serve` gets requests from.
const EXCHANGES: &str = "abel:serve/exchanges@0.1.0";
/// The namespace of what a session evaluates to answer requests.
const NAMESPACE: &str = "abel.session";

/// What the host and the code that answers requests in a session have in common.
#[derive(Default)]
pub struct Exchanges {
    /// This is locked only for a moment, since a task that asks can be paused.
    waiting: Mutex<Option<mpsc::Receiver<Call>>>,
    /// The number of the task that asks for requests, or will do so once tasks go on, or 0.
    asking: watch::Sender<u64>,
    last: AtomicU64,
    /// Errors that handlers returned.
    failures: Mutex<Vec<String>>,
}

/// A request in a session. If this is gone without a response, the client hears that something went
/// wrong.
struct Exchange {
    request: Option<p3::Request>,
    answer: Option<oneshot::Sender<Response<WasiBody>>>,
}

impl Exchanges {
    /// Whether a handler has returned an error since the last time.
    pub(crate) fn has_failures(&self) -> bool {
        !self.failures.lock().unwrap().is_empty()
    }

    /// Whether a task asks for requests.
    pub(crate) fn is_asking(&self) -> bool {
        *self.asking.borrow() != 0
    }

    /// Makes another task the one that asks for requests, or none with 0. Returns which one was.
    pub(crate) fn replace_asking(&self, number: u64) -> u64 {
        self.asking.send_replace(number)
    }

    /// Notes that no task asks for requests any more, or that a certain one doesn't.
    pub(crate) fn stop_asking(&self, only: Option<u64>) {
        self.asking.send_if_modified(|asking| {
            let is_changed = only.is_none_or(|only| only == *asking);
            if is_changed {
                *asking = 0;
            }
            is_changed
        });
    }
}

/// Notes that a task doesn't ask for requests any more, unless one came or another task does now.
struct Asking<'a>(Option<(&'a Exchanges, u64)>);

impl Drop for Asking<'_> {
    fn drop(&mut self) {
        if let Some((exchanges, number)) = self.0 {
            exchanges.stop_asking(Some(number));
        }
    }
}

/// Lets components get the requests.
pub(crate) fn add_exchanges(
    linker: &mut Linker<Wasi>,
    exchanges: &Arc<Exchanges>,
) -> wasmtime::Result<()> {
    type Own<T> = Resource<T>;
    let mut interface = linker.instance(EXCHANGES)?;
    interface.resource("exchange", ResourceType::host::<Exchange>(), |mut store, number| {
        store.data_mut().table().delete(Own::<Exchange>::new_own(number))?;
        Ok(())
    })?;
    interface.func_wrap_concurrent(
        "[method]exchange.request",
        |store: &Accessor<Wasi>, (exchange,): (Own<Exchange>,)| {
            let taken = store.with(|mut store| {
                let table = store.data_mut().table();
                let request = table.get_mut(&exchange)?.request.take();
                let request = request.ok_or_else(|| format_err!("the request was taken before"))?;
                wasmtime::Result::Ok((table.push(request)?,))
            });
            Box::pin(async move { taken })
        },
    )?;
    interface.func_wrap(
        "[method]exchange.respond",
        |mut store: StoreContextMut<Wasi>,
         (exchange, response): (Own<Exchange>, Own<p3::Response>)| {
            let table = store.data_mut().table();
            let response = table.delete(response)?;
            let answer = table.get_mut(&exchange)?.answer.take();
            let response = response.into_http(&mut store, async { Ok(()) })?;
            if let Some(answer) = answer {
                // The client can have left.
                let _ = answer.send(response);
            }
            Ok(())
        },
    )?;
    let own = exchanges.clone();
    interface.func_wrap(
        "[method]exchange.fail",
        move |_: StoreContextMut<Wasi>, (_, reason): (Own<Exchange>, String)| {
            own.failures.lock().unwrap().push(reason);
            Ok(())
        },
    )?;
    let own = exchanges.clone();
    interface.func_wrap_concurrent("next", move |store: &Accessor<Wasi>, (): ()| {
        let own = own.clone();
        Box::pin(async move {
            let mut current = own.asking.subscribe();
            let number = *current.borrow_and_update();
            let mut asking = Asking(Some((&own, number)));
            let call = {
                // The task can be cancelled, and then another one gets the next request.
                let is_over = pin!(current.wait_for(|current| *current != number));
                let next = poll_fn(|cx| match &mut *own.waiting.lock().unwrap() {
                    Some(waiting) => waiting.poll_recv(cx),
                    None => Poll::Ready(None),
                });
                match select(is_over, next).await {
                    Either::Left(_) => None,
                    Either::Right((call, _)) => call,
                }
            };
            let Some(Call { request, authority, answer }) = call else {
                // There will never be one for this task.
                return std::future::pending().await;
            };
            asking.0 = None;
            let exchange = store.with(|mut store| {
                let request = Some(incoming(store.data_mut(), request, authority));
                store.data_mut().table().push(Exchange { request, answer: Some(answer) })
            })?;
            Ok((exchange,))
        })
    })?;
    Ok(())
}

impl Session {
    /// Answers what comes to a listener with the session's handler, once there is one. Call
    /// `keep_serving` whenever that can have changed.
    pub fn serve(&self, listener: std::net::TcpListener) -> std::io::Result<()> {
        listener.set_nonblocking(true)?;
        let runtime = tokio::runtime::Builder::new_current_thread().enable_all().build()?;
        let (calls, waiting) = mpsc::channel(64);
        std::thread::spawn(move || {
            runtime.block_on(async {
                let (_go_on, stop) = watch::channel(false);
                match TcpListener::from_std(listener) {
                    Ok(listener) => listen(listener, stop, calls).await,
                    Err(error) => eprintln!("error: {error}"),
                }
            });
        });
        let exchanges = self.exchanges();
        *exchanges.waiting.lock().unwrap() = Some(waiting);
        Ok(())
    }

    /// Starts the tasks that answer requests, unless they run, and makes them use the current
    /// handler. Returns whether there is one.
    pub fn keep_serving(&mut self) -> Result<bool, Error> {
        let Some((namespace, name)) = self.compiler.state().http_handler() else {
            return Ok(false);
        };
        let handler = format!("{namespace}/{name}");
        let asking = *self.exchanges().asking.borrow();
        let is_current = self.served.as_ref() == Some(&handler);
        if asking != 0 && is_current {
            return Ok(true);
        }
        let (namespace, name) = handler.split_once('/').expect("it was put there");
        let mut text = String::new();
        if asking != 0 {
            // Code that runs already calls what it was compiled for.
            text += "(cancel server)";
        }
        text += &format!(
            "(ns {NAMESPACE} (:require [abel.serve :as serve] [{namespace} :as app]))
             (defn the-handler [request] (app/{name} request))
             (def server (spawn (serve/answer-all (fn [request] (the-handler request)))))"
        );
        let exchanges = self.exchanges();
        let number = exchanges.last.fetch_add(1, Ordering::SeqCst) + 1;
        exchanges.asking.send_replace(number);
        let result = self.start_server(&text, asking != 0);
        match &result {
            Ok(()) => self.served = Some(handler),
            Err(_) => self.exchanges().stop_asking(None),
        }
        result.map(|()| true)
    }

    /// Evaluates the code that answers requests. If it stops another server, that is defined already.
    pub(crate) fn start_server(&mut self, text: &str, stops_other: bool) -> Result<(), Error> {
        self.record_server(text, stops_other);
        let before = self.compiler.namespace().to_owned();
        if stops_other {
            self.compiler.enter(NAMESPACE);
        }
        let file = self.compiler.sources.add("the server", text);
        let forms = read_all(file, text).expect("this is valid");
        // The value of `*1` is the user's.
        let keeps_last = std::mem::take(&mut self.compiler.keep_last);
        let result = forms.iter().try_for_each(|form| self.eval(form).map(drop));
        self.compiler.keep_last = keeps_last;
        self.compiler.enter(&before);
        result
    }

    /// The errors that the handler returned since the last call.
    pub fn take_handler_failures(&mut self) -> Vec<String> {
        std::mem::take(&mut self.exchanges().failures.lock().unwrap())
    }
}
