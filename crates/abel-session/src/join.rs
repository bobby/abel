//! Joins components that import from each other into one.
//!
//! The host could also pass on each call itself, but not while another is waiting: a host
//! function can't enter Wasmtime's event loop again. In one component, calls go directly
//! from one part to another, and so do cancellations.

use std::collections::HashMap;
use wac_graph::types::{ItemKind, Package};
use wac_graph::{CompositionGraph, EncodeOptions};
use wasmtime::{Result, format_err};

/// Joins components with their names. Each import gets what the first component with such
/// an export has. What none has is imported from the host.
///
/// The result exports what `main` does, or without it, what any component does.
pub fn join(components: &[(String, Vec<u8>)], main: Option<&[u8]>) -> Result<Vec<u8>> {
    Ok(link(components, main)?.0)
}

/// Joins a program with the components that it needs, and returns which those are.
pub fn compose(components: &[(String, Vec<u8>)], main: &[u8]) -> Result<(Vec<u8>, Vec<usize>)> {
    link(components, Some(main))
}

fn link(components: &[(String, Vec<u8>)], main: Option<&[u8]>) -> Result<(Vec<u8>, Vec<usize>)> {
    match (components, main) {
        ([], Some(bytes)) => return Ok((bytes.to_owned(), Vec::new())),
        ([(_, bytes)], None) => return Ok((bytes.clone(), vec![0])),
        _ => {}
    }
    let mut graph = CompositionGraph::new();
    let mut waiting = Vec::new();
    let all = components.iter().map(|(name, bytes)| (&name[..], &bytes[..]));
    for (i, (name, bytes)) in all.chain(main.map(|main| ("the program", main))).enumerate() {
        let package = Package::from_bytes(&format!("part:c{i}"), None, bytes, graph.types_mut())
            .map_err(|e| format_err!("reading {name}: {e:#}"))?;
        let world = &graph.types()[package.ty()];
        let names = |items: &mut dyn Iterator<Item = &String>| items.cloned().collect::<Vec<_>>();
        let imports = names(&mut world.imports.keys());
        let is_usable = |kind: &ItemKind| matches!(kind, ItemKind::Func(_) | ItemKind::Instance(_));
        let exports = world.exports.iter().filter(|(_, kind)| is_usable(kind));
        let exports = names(&mut exports.map(|(name, _)| name));
        let package =
            graph.register_package(package).map_err(|e| format_err!("reading {name}: {e}"))?;
        waiting.push((i, name, package, imports, exports));
    }
    let mut provided = HashMap::new();
    for (i, .., exports) in waiting.iter().filter(|(i, ..)| *i < components.len()) {
        for export in exports {
            provided.entry(export.clone()).or_insert(*i);
        }
    }
    if main.is_some() {
        let mut needed = vec![components.len()];
        let mut next = 0;
        while let Some(i) = needed.get(next) {
            let providers = waiting[*i].3.iter().filter_map(|import| provided.get(import));
            let new: Vec<_> = providers.copied().filter(|i| !needed.contains(i)).collect();
            // It can have several of the imports.
            new.into_iter().for_each(|i| {
                if !needed.contains(&i) {
                    needed.push(i)
                }
            });
            next += 1;
        }
        waiting.retain(|(i, ..)| needed.contains(i));
    }
    for (_, name, _, imports, _) in &waiting {
        for import in imports.iter().filter(|import| !provided.contains_key(*import)) {
            let is_other = |export: &&String| {
                import.contains('/')
                    && !import.starts_with("wasi:")
                    && plain(export) == plain(import)
            };
            if let Some(other) = provided.keys().filter(is_other).min() {
                let provider = &components[provided[other]].0;
                return Err(format_err!(
                    "{name} needs `{import}`, but {provider} has another version: `{other}`"
                ));
            }
        }
    }
    let used = waiting.iter().map(|(i, ..)| *i).filter(|i| *i < components.len()).collect();
    if let (1, Some(main)) = (waiting.len(), main) {
        return Ok((main.to_owned(), used));
    }
    let mut instances = HashMap::new();
    while !waiting.is_empty() {
        let is_ready = |imports: &[String]| {
            imports.iter().filter_map(|i| provided.get(i)).all(|i| instances.contains_key(i))
        };
        let Some(next) = waiting.iter().position(|(.., imports, _)| is_ready(imports)) else {
            let names: Vec<_> = waiting.iter().map(|(_, name, ..)| format!("`{name}`")).collect();
            return Err(format_err!("components import each other: {}", names.join(", ")));
        };
        let (i, name, package, imports, exports) = waiting.remove(next);
        let failed = |e: String| format_err!("starting {name}: {e}");
        let instance = graph.instantiate(package);
        for import in imports {
            let Some(provider) = provided.get(&import) else { continue };
            graph
                .alias_instance_export(instances[provider], &import)
                .map_err(|e| failed(e.to_string()))
                .and_then(|value| {
                    let set = graph.set_instantiation_argument(instance, &import, value);
                    set.map_err(|e| failed(reasons(&e)))
                })?;
        }
        for export in exports {
            let is_shown = match main {
                Some(_) => i == components.len(),
                None => provided[&export] == i,
            };
            if is_shown {
                let value = graph.alias_instance_export(instance, &export);
                let value = value.map_err(|e| failed(e.to_string()))?;
                graph.export(value, export).map_err(|e| failed(e.to_string()))?;
            }
        }
        instances.insert(i, instance);
    }
    let bytes = graph.encode(EncodeOptions::default());
    let bytes = bytes.map_err(|e| format_err!("can't join the components: {}", reasons(&e)))?;
    Ok((bytes, used))
}

/// The name of an interface without its version.
fn plain(name: &str) -> &str {
    name.split_once('@').map_or(name, |(name, _)| name)
}

/// An error with everything that led to it.
fn reasons(error: &dyn std::error::Error) -> String {
    let all = std::iter::successors(Some(error), |error| error.source());
    all.map(|error| error.to_string()).collect::<Vec<_>>().join(": ")
}
