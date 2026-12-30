//! What components can use of the computer that they run on.

use wasmtime::component::{Linker, ResourceTable};
use wasmtime::{Engine, Result};
use wasmtime_wasi::{WasiCtx, WasiCtxBuilder, WasiCtxView, WasiView};

/// What a store of components has.
pub struct Wasi {
    ctx: WasiCtx,
    table: ResourceTable,
}

impl WasiView for Wasi {
    fn ctx(&mut self) -> WasiCtxView<'_> {
        WasiCtxView { ctx: &mut self.ctx, table: &mut self.table }
    }
}

/// What components are given, besides the standard streams, clocks and random values.
#[derive(Default)]
pub struct Grants {
    /// The program's name and its arguments.
    pub args: Vec<String>,
    pub env: Vec<(String, String)>,
    /// Changes the rest. Tests replace the standard streams with it.
    #[allow(clippy::type_complexity)]
    pub change: Option<Box<dyn Fn(&mut WasiCtxBuilder) + Send + Sync>>,
}

impl Grants {
    pub(crate) fn wasi(&self) -> Wasi {
        let mut builder = WasiCtx::builder();
        builder.inherit_stdio().args(&self.args).envs(&self.env);
        if let Some(change) = &self.change {
            change(&mut builder);
        }
        Wasi { ctx: builder.build(), table: ResourceTable::new() }
    }
}

/// A linker that has all of WASI. What isn't granted fails when it is used. Components from
/// other languages often import WASI 0.2.
pub(crate) fn linker(engine: &Engine) -> Result<Linker<Wasi>> {
    let mut linker = Linker::new(engine);
    wasmtime_wasi::p2::add_to_linker_async(&mut linker)?;
    wasmtime_wasi::p3::add_to_linker(&mut linker)?;
    Ok(linker)
}
