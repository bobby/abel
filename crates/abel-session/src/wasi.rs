//! What components can use of the computer that they run on.

use crate::standard::{PAUSE, Source};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::io::Write;
use std::path::PathBuf;
use std::pin::Pin;
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, ready};
use std::time::Instant;
use tokio::io::{AsyncRead, AsyncWrite, ReadBuf};
use tokio::time::{Sleep, sleep};
use wasmtime::component::{Accessor, Linker, ResourceTable};
use wasmtime::{Engine, Result};
use wasmtime_wasi::cli::{IsTerminal, StdinStream, StdoutStream};
use wasmtime_wasi::p3::bindings::sockets::{ip_name_lookup, types::IpAddress};
use wasmtime_wasi::sockets::{WasiSockets, WasiSocketsView};
use wasmtime_wasi::{FsPerms, WasiCtx, WasiCtxBuilder, WasiCtxView, WasiView};
use wasmtime_wasi_http::{
    RequestOptions, WasiBody, WasiHttpCtx, WasiHttpCtxView, WasiHttpHooks, WasiHttpView,
    default_send_request,
};

/// What a store of components has.
pub struct Wasi {
    ctx: WasiCtx,
    http: WasiHttpCtx,
    requests: Requests,
    net: bool,
    table: ResourceTable,
    /// When its code noticed an interrupt.
    pub(crate) interrupted: Option<Instant>,
}

/// What happens to the HTTP requests that components make.
struct Requests {
    allowed: bool,
    denied: Denied,
}

/// Something that components can only use if it is granted.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Access {
    Http,
    Net,
}

/// What components tried to use although it wasn't granted.
#[derive(Clone, Default)]
pub struct Denied(Arc<Mutex<BTreeSet<Access>>>);

impl Denied {
    fn note(&self, access: Access) {
        self.0.lock().unwrap().insert(access);
    }

    /// Everything that was denied since this was last called.
    pub fn take(&self) -> BTreeSet<Access> {
        std::mem::take(&mut self.0.lock().unwrap())
    }
}

type HttpError = wasmtime_wasi_http::Error;
type Sent = Box<dyn Future<Output = Result<(), HttpError>> + Send>;

impl WasiHttpHooks for Requests {
    fn send_request(
        &mut self,
        request: http::Request<WasiBody>,
        options: Option<RequestOptions>,
        _: Sent,
    ) -> Box<dyn Future<Output = Result<(http::Response<WasiBody>, Sent), HttpError>> + Send> {
        let allowed = self.allowed;
        if !allowed {
            self.denied.note(Access::Http);
        }
        Box::new(async move {
            if !allowed {
                return Err(HttpError::HttpRequestDenied);
            }
            let (response, sent) = default_send_request(request, options).await?;
            let response = response.map(http_body_util::BodyExt::boxed_unsync);
            Ok((response, Box::new(sent) as Sent))
        })
    }
}

impl Wasi {
    pub(crate) fn table(&mut self) -> &mut ResourceTable {
        &mut self.table
    }
}

impl WasiHttpView for Wasi {
    fn http(&mut self) -> WasiHttpCtxView<'_> {
        WasiHttpCtxView { hooks: &mut self.requests, table: &mut self.table, ctx: &mut self.http }
    }
}

impl WasiView for Wasi {
    fn ctx(&mut self) -> WasiCtxView<'_> {
        WasiCtxView { ctx: &mut self.ctx, table: &mut self.table }
    }
}

/// A directory that components can use, with everything in it.
pub struct Directory {
    pub path: PathBuf,
    /// What components call it.
    pub name: String,
    /// Whether they can change anything there.
    pub writable: bool,
}

/// What components are given, besides the standard streams, clocks and random values.
#[derive(Default)]
pub struct Grants {
    /// The program's name and its arguments.
    pub args: Vec<String>,
    pub env: Vec<(String, String)>,
    pub dirs: Vec<Directory>,
    /// Whether they can make HTTP requests.
    pub http: bool,
    /// Whether they can use sockets and look up names.
    pub net: bool,
    pub denied: Denied,
    /// What they use in place of the standard streams of this process.
    pub streams: Option<Streams>,
    /// Changes the rest. Tests replace the standard streams with it.
    #[allow(clippy::type_complexity)]
    pub change: Option<Box<dyn Fn(&mut WasiCtxBuilder) + Send + Sync>>,
}

/// Standard streams for components.
#[derive(Clone)]
pub struct Streams {
    pub input: Arc<dyn Source>,
    pub output: Written,
    pub error: Written,
}

/// Something that several components write to, one after the other.
#[derive(Clone)]
pub struct Written(pub Arc<Mutex<dyn Write + Send>>);

impl IsTerminal for Written {
    fn is_terminal(&self) -> bool {
        false
    }
}

impl StdoutStream for Written {
    fn async_stream(&self) -> Box<dyn AsyncWrite + Send + Sync> {
        Box::new(self.clone())
    }
}

impl AsyncWrite for Written {
    fn poll_write(
        self: Pin<&mut Self>,
        _: &mut Context<'_>,
        bytes: &[u8],
    ) -> Poll<std::io::Result<usize>> {
        Poll::Ready(self.0.lock().unwrap().write(bytes))
    }

    fn poll_flush(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<std::io::Result<()>> {
        Poll::Ready(self.0.lock().unwrap().flush())
    }

    fn poll_shutdown(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<std::io::Result<()>> {
        Poll::Ready(Ok(()))
    }
}

struct Input(Arc<dyn Source>);

impl IsTerminal for Input {
    fn is_terminal(&self) -> bool {
        false
    }
}

impl StdinStream for Input {
    fn async_stream(&self) -> Box<dyn AsyncRead + Send + Sync> {
        Box::new(Reads { source: self.0.clone(), pause: Mutex::new(Box::pin(sleep(PAUSE))) })
    }
}

/// Looks for input again after each pause.
struct Reads {
    source: Arc<dyn Source>,
    pause: Mutex<Pin<Box<Sleep>>>,
}

impl AsyncRead for Reads {
    fn poll_read(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        to: &mut ReadBuf<'_>,
    ) -> Poll<std::io::Result<()>> {
        loop {
            if let Some(read) = self.source.read(to.remaining()) {
                to.put_slice(&read?);
                return Poll::Ready(Ok(()));
            }
            let mut pause = self.pause.lock().unwrap();
            ready!(pause.as_mut().poll(cx));
            pause.set(sleep(PAUSE));
        }
    }
}

impl Grants {
    pub(crate) fn wasi(&self) -> Wasi {
        let mut builder = WasiCtx::builder();
        builder.args(&self.args).envs(&self.env);
        match &self.streams {
            Some(Streams { input, output, error }) => {
                builder.stdin(Input(input.clone())).stdout(output.clone()).stderr(error.clone())
            }
            None => builder.inherit_stdio(),
        };
        let (allowed, denied) = (self.net, self.denied.clone());
        builder.allow_ip_name_lookup(allowed).allow_tcp(true).allow_udp(true);
        builder.socket_addr_check(move |_, _| {
            if !allowed {
                denied.note(Access::Net);
            }
            Box::pin(async move { allowed })
        });
        for Directory { path, name, writable } in &self.dirs {
            let access = if *writable { FsPerms::ReadWrite } else { FsPerms::ReadOnly };
            // One that isn't there any more is like one that was never given.
            let _ = builder.preopened_dir(path, name, access);
        }
        if let Some(change) = &self.change {
            change(&mut builder);
        }
        Wasi {
            ctx: builder.build(),
            http: WasiHttpCtx::new(),
            requests: Requests { allowed: self.http, denied: self.denied.clone() },
            net: self.net,
            table: ResourceTable::new(),
            interrupted: None,
        }
    }
}

/// A linker that has all of WASI. What isn't granted fails when it is used. Components from
/// other languages often import WASI 0.2.
pub(crate) fn linker(engine: &Engine) -> Result<Linker<Wasi>> {
    let mut linker = Linker::new(engine);
    wasmtime_wasi::p2::add_to_linker_async(&mut linker)?;
    wasmtime_wasi::p3::add_to_linker(&mut linker)?;
    wasmtime_wasi_http::p3::add_to_linker(&mut linker)?;
    linker.allow_shadowing(true);
    linker
        .instance("wasi:sockets/ip-name-lookup@0.3.0")?
        .func_wrap_concurrent("resolve-addresses", |store, (name,): (String,)| {
            Box::pin(async move { Ok((look_up(store, name).await?,)) })
        })?;
    linker.allow_shadowing(false);
    Ok(linker)
}

type Found = std::result::Result<Vec<IpAddress>, ip_name_lookup::ErrorCode>;

/// Finds the addresses of a name. Wasmtime's own function doesn't say if this isn't allowed.
async fn look_up(store: &Accessor<Wasi>, name: String) -> Result<Found> {
    let is_allowed = store.with(|mut store| {
        let wasi = store.get();
        if !wasi.net {
            wasi.requests.denied.note(Access::Net);
        }
        wasi.net
    });
    if !is_allowed {
        return Ok(Err(ip_name_lookup::ErrorCode::AccessDenied));
    }
    let sockets = store.with_getter::<WasiSockets>(|wasi| wasi.sockets());
    <WasiSockets as ip_name_lookup::HostWithStore<Wasi>>::resolve_addresses(&sockets, name).await
}
