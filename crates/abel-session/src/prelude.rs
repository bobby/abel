//! The library and what it needs, compiled when Abel is built.
//!
//! A program that embeds this starts without compiling the library. Nothing depends on it:
//! whatever is missing, or was compiled for another processor or version of Wasmtime, is
//! compiled when it is needed.

use crate::{Host, MacroHost};
use abel_compiler::emit::{self, Holder, Output, Site};
use abel_compiler::{Precompiled, snapshot};
use abel_wit::Packages;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use wasmtime::component::Component;
use wasmtime::{Config, Engine, Module, Result, format_err};

/// The settings of sessions.
pub(crate) fn config() -> Config {
    let mut config = Config::new();
    config.epoch_interruption(true);
    config
}

/// What `build` writes.
#[derive(Serialize, Deserialize)]
struct Written<'a> {
    snapshot: &'a [u8],
    /// The library's modules with their details.
    #[serde(borrow)]
    modules: Vec<(&'a [u8], &'a [u8])>,
    /// WebAssembly with its native code.
    #[serde(borrow)]
    native: Vec<(&'a [u8], &'a [u8])>,
}

/// What a session must know about a module that it loads.
#[derive(Serialize, Deserialize)]
pub(crate) struct Details {
    pub sites: Vec<Site>,
    pub tags: BTreeMap<u32, String>,
    pub holders: Vec<(u32, Holder)>,
    pub restores: Vec<u32>,
}

struct Prelude {
    modules: Vec<(&'static [u8], &'static [u8])>,
    native: HashMap<&'static [u8], &'static [u8]>,
}

static PRELUDE: OnceLock<Prelude> = OnceLock::new();

/// Makes sessions and compilers of this process use what `build` returned. This must come before
/// the first of them. Returns whether that can be used.
///
/// # Safety
///
/// The bytes must come from `build`, because they contain native code.
pub unsafe fn provide(bytes: &'static [u8]) -> bool {
    let Ok(written) = postcard::from_bytes::<Written>(bytes) else { return false };
    let native = written.native.into_iter().collect();
    abel_compiler::provide(written.snapshot);
    PRELUDE.set(Prelude { modules: written.modules, native }).is_ok()
}

/// The number of modules that the library has.
pub(crate) fn module_count() -> usize {
    PRELUDE.get().map_or(0, |prelude| prelude.modules.len())
}

/// One of the library's modules.
pub(crate) fn library(engine: &Engine, index: u32) -> Result<(Module, Details)> {
    let (wasm, details) = PRELUDE.get().expect("the compiler has it too").modules[index as usize];
    let details =
        postcard::from_bytes(details).map_err(|e| format_err!("the library is damaged: {e}"))?;
    Ok((module(engine, wasm)?, details))
}

/// How many modules and components of the library this process loaded, and how many it had to
/// compile, apart from those that sessions make.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    pub loaded: usize,
    pub compiled: usize,
}

static LOADED: AtomicUsize = AtomicUsize::new(0);
static COMPILED: AtomicUsize = AtomicUsize::new(0);

pub fn counts() -> Counts {
    Counts { loaded: LOADED.load(Relaxed), compiled: COMPILED.load(Relaxed) }
}

fn count<T>(known: Option<T>, compile: impl FnOnce() -> Result<T>) -> Result<T> {
    let counter = if known.is_some() { &LOADED } else { &COMPILED };
    counter.fetch_add(1, Relaxed);
    known.map_or_else(compile, Ok)
}

fn native(wasm: &[u8]) -> Option<&'static [u8]> {
    PRELUDE.get()?.native.get(wasm).copied()
}

/// Loads a module, which is compiled only if that hasn't been done.
pub(crate) fn module(engine: &Engine, wasm: &[u8]) -> Result<Module> {
    // SAFETY: `provide` requires that `build` made it.
    let known = native(wasm).and_then(|native| unsafe { Module::deserialize(engine, native) }.ok());
    count(known, || Module::new(engine, wasm))
}

/// The same for a component.
pub(crate) fn component(engine: &Engine, wasm: &[u8]) -> Result<Component> {
    // SAFETY: As above.
    let known =
        native(wasm).and_then(|native| unsafe { Component::deserialize(engine, native) }.ok());
    count(known, || Component::new(engine, wasm))
}

/// What `build` makes native code for.
#[derive(Clone, Copy, Debug)]
pub enum Native<'a> {
    /// The processor of this computer.
    Here,
    /// Any computer of a target, such as `aarch64-apple-darwin`.
    For(&'a str),
    /// Nothing: only checking the library is done in advance.
    None,
}

/// Compiles the library.
pub fn build(native: Native) -> Result<Vec<u8>> {
    let engine = |mut config: Config| {
        if let Native::For(target) = native {
            config.target(target)?;
        }
        Engine::new(&config)
    };
    let (sessions, macros) = (engine(config())?, engine(MacroHost::config())?);
    let packages = Packages::wasi();
    let text = |errors: Vec<abel_syntax::Diagnostic>| {
        let errors = errors.iter().map(|e| format!("{}: {:?}\n", e.message, e.labels));
        let errors: String = errors.collect();
        format_err!("the library has mistakes:\n{errors}")
    };
    let macros_host = Box::new(MacroHost::new()?);
    let library = Precompiled::new(Box::new(packages.clone()), macros_host).map_err(text)?;
    let mut compiler = library.compiler;
    compiler.require_all().map_err(text)?;

    let is_wanted = !matches!(native, Native::None);
    let mut native: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
    let mut add = |wasm: &[u8], compile: &dyn Fn(&[u8]) -> Result<Vec<u8>>| -> Result<()> {
        if is_wanted && !native.iter().any(|(known, _)| known == wasm) {
            native.push((wasm.to_owned(), compile(wasm)?));
        }
        Ok(())
    };
    let of_session = |wasm: &[u8]| sessions.precompile_module(wasm);
    let mut modules = Vec::new();
    for Output { wasm, sites, tags, holders, restores, .. } in library.modules {
        add(&wasm, &of_session)?;
        let details = Details { sites, tags, holders, restores };
        modules.push((wasm, snapshot::write(&details)));
    }
    add(&emit::support(emit::Options::default()), &of_session)?;
    let state = compiler.state();
    for id in state.macros() {
        add(&emit::macro_module(state, id).wasm, &|wasm| macros.precompile_module(wasm))?;
    }
    // What calls the functions of WASI that the library uses.
    let mut host = Host::new(&Engine::new(&config())?);
    let mut running = host.start(&packages)?;
    for import in state.library_imports() {
        host.find(&mut running, &import, &packages)?;
    }
    for wasm in host.helpers() {
        add(wasm, &|wasm| sessions.precompile_component(wasm))?;
    }

    fn borrow(all: &[(Vec<u8>, Vec<u8>)]) -> Vec<(&[u8], &[u8])> {
        all.iter().map(|(a, b)| (&a[..], &b[..])).collect()
    }
    let written =
        Written { snapshot: &library.snapshot, modules: borrow(&modules), native: borrow(&native) };
    Ok(postcard::to_allocvec(&written)?)
}
