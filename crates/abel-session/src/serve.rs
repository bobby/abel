//! Answers HTTP requests with a component.
//!
//! All requests have the same instance, so they share the values of atoms, and those that wait go on
//! at the same time. A trap ends the instance with the requests that are open in it. The next ones get
//! a new one.

use crate::component::Program;
use crate::wasi::Wasi;
use futures::future::{Either, select};
use futures::stream::{FuturesUnordered, StreamExt};
use http::header::{HOST, HeaderValue};
use http::uri::{Authority, Scheme};
use http::{Response, StatusCode};
use http_body_util::{BodyExt, Full};
use hyper::body::Incoming;
use hyper::service::service_fn;
use std::pin::pin;
use std::time::Duration;
use tokio::net::TcpListener;
use tokio::sync::{mpsc, oneshot, watch};
use wasmtime::component::Accessor;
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
    let (parts, body) = request.into_parts();
    let (request, sent) = store.with(|mut store| {
        let headers = FieldMap::new_immutable(store.data_mut().http().hooks, parts.headers);
        let path = parts.uri.path_and_query().cloned();
        let (scheme, authority) = (Some(Scheme::HTTP), Some(authority));
        p3::Request::new(parts.method, scheme, authority, path, headers, None, body)
    });
    // What became of the request's body is only for whoever sends one.
    drop(sent);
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
