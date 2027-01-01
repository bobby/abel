//! Serves HTTP with an instance of one component for each request. All of them share a single
//! instance of another component, such as a store.
//!
//! Nothing here knows what the components do, or which languages they are written in.

use http_body_util::{BodyExt, Full};
use hyper::body::Incoming;
use hyper::{Request, Response, StatusCode, header, server::conn::http1, service::service_fn};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use tokio::net::TcpListener;
use tokio::sync::{mpsc, oneshot};
use wasmtime::component::types::ComponentItem;
use wasmtime::component::{Component, Func, Linker, ResourceTable, Val};
use wasmtime::{Engine, Result, Store, format_err};
use wasmtime_wasi::{WasiCtx, WasiCtxView, WasiView};
use wasmtime_wasi_http::p3::{self, bindings::ServicePre};
use wasmtime_wasi_http::{WasiBody, WasiHttpCtx, WasiHttpCtxView, WasiHttpView, io::TokioIo};

/// What the host keeps for each instance.
#[derive(Default)]
struct State {
    wasi: WasiCtx,
    http: WasiHttpCtx,
    table: ResourceTable,
}

impl WasiView for State {
    fn ctx(&mut self) -> WasiCtxView<'_> {
        WasiCtxView { ctx: &mut self.wasi, table: &mut self.table }
    }
}

impl WasiHttpView for State {
    fn http(&mut self) -> WasiHttpCtxView<'_> {
        let hooks = wasmtime_wasi_http::default_hooks();
        WasiHttpCtxView { ctx: &mut self.http, table: &mut self.table, hooks }
    }
}

/// A call of the shared instance, and where its results go.
type Call = (Func, Vec<Val>, usize, oneshot::Sender<Result<Vec<Val>>>);

pub struct Host {
    engine: Engine,
    handler: ServicePre<State>,
    /// How many instances of the handler there have been.
    instances: AtomicU64,
}

impl Host {
    /// Starts the shared component, and links the handler to it.
    pub async fn new(shared: &[u8], handler: &[u8]) -> Result<Arc<Self>> {
        let engine = Engine::default();
        let mut linker = Linker::new(&engine);
        wasmtime_wasi::p2::add_to_linker_async(&mut linker)?;
        wasmtime_wasi::p3::add_to_linker(&mut linker)?;
        p3::add_to_linker(&mut linker)?;
        share(&engine, &mut linker, &Component::new(&engine, shared)?).await?;
        let handler = linker.instantiate_pre(&Component::new(&engine, handler)?)?;
        Ok(Arc::new(Self { engine, handler: ServicePre::new(handler)?, instances: 0.into() }))
    }

    /// Answers requests until the listener fails.
    pub async fn serve(self: Arc<Self>, listener: TcpListener) -> Result<()> {
        loop {
            let (stream, _) = listener.accept().await?;
            let host = self.clone();
            tokio::spawn(async move {
                let answer = service_fn(|request| host.clone().answer(request));
                let connection =
                    http1::Builder::new().serve_connection(TokioIo::new(stream), answer);
                // Clients leave as they like.
                let _ = connection.await;
            });
        }
    }

    async fn answer(self: Arc<Self>, request: Request<Incoming>) -> Result<Response<WasiBody>> {
        let number = self.instances.fetch_add(1, Ordering::Relaxed) + 1;
        let (answer, answered) = oneshot::channel();
        tokio::spawn(async move {
            if let Err(error) = self.handle(request, answer).await {
                eprintln!("instance {number} stopped: {error:?}");
            }
        });
        let mut response = answered.await.unwrap_or_else(|_| {
            // The instance is gone, and with it only this request.
            let text = Full::new("Something went wrong.\n".into());
            let mut response = Response::new(text.map_err(|never| match never {}).boxed_unsync());
            *response.status_mut() = StatusCode::INTERNAL_SERVER_ERROR;
            response
        });
        response.headers_mut().insert("x-instance", number.into());
        Ok(response)
    }

    /// Answers a request with a new instance, which is gone once the response has been sent.
    async fn handle(
        &self,
        mut request: Request<Incoming>,
        answer: oneshot::Sender<Response<WasiBody>>,
    ) -> Result<()> {
        // Components expect the address in one place.
        let host = request.headers().get(header::HOST).and_then(|host| host.to_str().ok());
        let path = request.uri().path_and_query().map_or("/", |path| path.as_str());
        *request.uri_mut() = format!("http://{}{path}", host.unwrap_or("localhost")).parse()?;

        let mut store = Store::new(&self.engine, State::default());
        let handler = self.handler.instantiate_async(&mut store).await?;
        let (request, _) = p3::Request::from_http(wasmtime_wasi_http::default_hooks(), request);
        let handling = store.run_concurrent(async |store| {
            let response = handler.handle(store, request).await??;
            let response = store.with(|store| response.into_http(store, async { Ok(()) }))?;
            // The instance can write the body only while this runs, so it waits until the body is gone,
            // and `sent` with it.
            let (sent, is_sent) = oneshot::channel::<()>();
            let keep = move |frame| {
                let _ = &sent;
                frame
            };
            let _ = answer.send(response.map(|body| body.map_frame(keep).boxed_unsync()));
            let _ = is_sent.await;
            Ok(())
        });
        handling.await?
    }
}

/// Starts a component, and lets others import the interfaces that it exports. Their functions must be
/// async, and can't have resources or streams, which belong to one store.
async fn share(engine: &Engine, linker: &mut Linker<State>, component: &Component) -> Result<()> {
    let mut store = Store::new(engine, State::default());
    let instance = linker.instantiate_async(&mut store, component).await?;
    let (calls, waiting) = mpsc::channel::<Call>(64);
    for (name, item) in component.component_type().exports(engine) {
        let ComponentItem::ComponentInstance(interface) = item.ty else { continue };
        let index = instance.get_export_index(&mut store, None, name);
        let mut linked = linker.instance(name)?;
        for (name, item) in interface.exports(engine) {
            let ComponentItem::ComponentFunc(_) = item.ty else { continue };
            let func = instance.get_export_index(&mut store, index.as_ref(), name);
            let func = func.and_then(|func| instance.get_func(&mut store, func));
            let func = func.ok_or_else(|| format_err!("`{name}` is missing"))?;
            let calls = calls.clone();
            linked.func_new_concurrent(name, move |_, _, args, results| {
                let calls = calls.clone();
                Box::pin(async move {
                    let (answer, answered) = oneshot::channel();
                    calls.send((func, args.to_vec(), results.len(), answer)).await?;
                    results.clone_from_slice(&answered.await??);
                    Ok(())
                })
            })?;
        }
    }
    tokio::spawn(keep(store, waiting));
    Ok(())
}

/// Runs the shared instance, one call after the other. That is a task of its own, so if an instance of
/// the handler stops during a call, this one goes on.
async fn keep(mut store: Store<State>, mut waiting: mpsc::Receiver<Call>) {
    while let Some((func, args, count, answer)) = waiting.recv().await {
        let mut results = vec![Val::Bool(false); count];
        let done = func.call_async(&mut store, &args, &mut results).await;
        let _ = answer.send(done.map(|()| results));
    }
}
