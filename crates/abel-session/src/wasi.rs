//! What components can use of the computer that they run on.

use std::path::PathBuf;
use wasmtime::component::{Linker, ResourceTable};
use wasmtime::{Engine, Result};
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
    table: ResourceTable,
}

/// What happens to the HTTP requests that components make.
struct Requests {
    allowed: bool,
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
    /// Changes the rest. Tests replace the standard streams with it.
    #[allow(clippy::type_complexity)]
    pub change: Option<Box<dyn Fn(&mut WasiCtxBuilder) + Send + Sync>>,
}

impl Grants {
    pub(crate) fn wasi(&self) -> Wasi {
        let mut builder = WasiCtx::builder();
        builder.inherit_stdio().args(&self.args).envs(&self.env);
        if self.net {
            builder.inherit_network().allow_ip_name_lookup(true).allow_tcp(true).allow_udp(true);
        }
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
            requests: Requests { allowed: self.http },
            table: ResourceTable::new(),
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
    Ok(linker)
}
