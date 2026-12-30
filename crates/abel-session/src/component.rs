use crate::host::Host;
use crate::session::Error;
use crate::trap::explain;
use abel_compiler::State;
use abel_compiler::emit::Site;
use abel_syntax::{Diagnostic, Sources};
use wasmtime::component::types::ComponentFunc;
use wasmtime::component::{Component, Func, Val};
use wasmtime::{Config, Engine, Store};

/// What a component was compiled from, for explaining traps.
pub type Source<'a> = (&'a State, &'a Sources, &'a [Site]);

/// A component that can be called from the command line and from tests.
pub struct Program {
    engine: Engine,
    component: Component,
    /// What the component can import.
    pub host: Host,
}

impl Program {
    pub fn new(bytes: &[u8]) -> wasmtime::Result<Self> {
        let mut config = Config::new();
        config.epoch_interruption(true);
        let engine = Engine::new(&config)?;
        let component = Component::new(&engine, bytes)?;
        let host = Host::new(&engine);
        Ok(Self { engine, component, host })
    }

    /// Incrementing this engine's epoch from another thread interrupts a call.
    pub fn engine(&self) -> &Engine {
        &self.engine
    }

    /// Calls a function in a new instance with values that are ready to pass.
    pub fn invoke(
        &self,
        path: &str,
        args: &[Val],
        source: Option<Source>,
    ) -> Result<Option<Val>, Error> {
        self.run(path, source, |_, _| Ok(args.to_vec()))
    }

    /// Calls a function in a new instance. `call` has the form `name(1, true)`, where
    /// the name can include an interface, as in `demo:math/api#add(1, 2)`.
    ///
    /// `source` explains traps, if the component was just compiled.
    pub fn call(&self, call: &str, source: Option<Source>) -> Result<Option<String>, Error> {
        let fail = |message: String| Error::Trap(Diagnostic::new(message));
        let (path, args) = call
            .split_once('(')
            .and_then(|(name, args)| Some((name.trim(), args.trim().strip_suffix(')')?)))
            .ok_or_else(|| fail(format!("expected a call such as `add(1, 2)`, found `{call}`")))?;
        let args = split_args(args);
        let result = self.run(path, source, |path, ty| {
            if args.len() != ty.params().len() {
                let (expected, found) = (ty.params().len(), args.len());
                return Err(fail(format!("`{path}` needs {expected} arguments, found {found}")));
            }
            (ty.params().zip(&args))
                .map(|((name, ty), text)| {
                    Val::from_wave(&ty, text)
                        .map_err(|e| fail(format!("invalid argument `{text}` for `{name}`: {e:#}")))
                })
                .collect()
        })?;
        result.map(|v| v.to_wave().map_err(|e| fail(format!("{e:#}")))).transpose()
    }

    fn run(
        &self,
        path: &str,
        source: Option<Source>,
        args: impl FnOnce(&str, &ComponentFunc) -> Result<Vec<Val>, Error>,
    ) -> Result<Option<Val>, Error> {
        let fail = |message: String| Error::Trap(Diagnostic::new(message));
        let explained = |e: wasmtime::Error| match source {
            Some((state, sources, sites)) => {
                Error::Trap(explain(&e, state, sources, |_| Some(sites)))
            }
            None => match e.root_cause().downcast_ref::<wasmtime::Trap>() {
                Some(trap) => fail(trap.to_string()),
                None => fail(format!("{e:#}")),
            },
        };
        let mut running = self.host.start().map_err(|e| fail(format!("{e:#}")))?;
        let store = &mut running.store;
        let instance =
            running.linker.instantiate(&mut *store, &self.component).map_err(explained)?;
        let func = self.find(store, &instance, path).map_err(fail)?;
        let ty = func.ty(&*store);
        let args = args(path, &ty)?;
        let mut results = vec![Val::Bool(false); ty.results().len()];
        let called = match ty.async_() {
            true => futures::executor::block_on(func.call_async(&mut *store, &args, &mut results)),
            false => func.call(&mut *store, &args, &mut results),
        };
        called.map_err(explained)?;
        Ok(results.pop())
    }

    fn find(
        &self,
        store: &mut Store<()>,
        instance: &wasmtime::component::Instance,
        path: &str,
    ) -> Result<Func, String> {
        if let Some((interface, name)) = path.split_once('#') {
            let interface = instance.get_export_index(&mut *store, None, interface);
            return interface
                .and_then(|i| instance.get_export_index(&mut *store, Some(&i), name))
                .and_then(|f| instance.get_func(&mut *store, f))
                .ok_or_else(|| format!("the component doesn't export `{path}`"));
        }
        if let Some(func) = instance.get_func(&mut *store, path) {
            return Ok(func);
        }
        // A plain name also finds a function in an interface, if only one has it.
        let mut found = Vec::new();
        for (name, _) in self.component.component_type().exports(&self.engine) {
            let interface = instance.get_export_index(&mut *store, None, name);
            let func = interface
                .and_then(|i| instance.get_export_index(&mut *store, Some(&i), path))
                .and_then(|f| instance.get_func(&mut *store, f));
            found.extend(func.map(|f| (name.to_owned(), f)));
        }
        match &found[..] {
            [(_, func)] => Ok(*func),
            [] => Err(format!("the component doesn't export `{path}`")),
            _ => {
                let paths: Vec<_> = found.iter().map(|(i, _)| format!("`{i}#{path}`")).collect();
                Err(format!("`{path}` is ambiguous; choose {}", paths.join(" or ")))
            }
        }
    }
}

/// Splits at commas outside quotes and brackets.
fn split_args(text: &str) -> Vec<&str> {
    let mut args = Vec::new();
    let (mut start, mut quoted, mut escaped, mut depth) = (0, None, false, 0);
    for (i, c) in text.char_indices() {
        match c {
            _ if escaped => escaped = false,
            '\\' if quoted.is_some() => escaped = true,
            '\'' | '"' if quoted.is_none() => quoted = Some(c),
            _ if quoted.is_some() => {
                if quoted == Some(c) {
                    quoted = None;
                }
            }
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            ',' if depth == 0 => {
                args.push(text[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    let last = text[start..].trim();
    if !last.is_empty() {
        args.push(last);
    }
    args
}
