//! Shows what makes a component large.

use abel_compiler::emit::Part;
use std::collections::BTreeMap;

/// How many definitions to name.
const SHOWN: usize = 25;

/// A table of what a module's code consists of: first by namespace, then the definitions with
/// the most code.
pub fn report(parts: &[Part], module_size: usize) -> String {
    let code: usize = parts.iter().map(|part| part.size).sum();
    let compiler = "the compiler";
    let mut namespaces = BTreeMap::<&str, usize>::new();
    let mut origins = BTreeMap::<(&str, &str), (usize, usize)>::new();
    for part in parts {
        let namespace = part.namespace.as_deref().unwrap_or(compiler);
        *namespaces.entry(namespace).or_default() += part.size;
        let (size, count) = origins.entry((namespace, &part.origin)).or_default();
        *size += part.size;
        *count += 1;
    }
    let line = |size: usize, name: &str| {
        format!("{size:>9}  {:>4.1}%  {name}\n", size as f64 / module_size.max(1) as f64 * 100.0)
    };
    let mut text = format!("\n{:>9}         from\n", "bytes");
    let mut namespaces: Vec<_> = namespaces.into_iter().collect();
    namespaces.sort_by_key(|(name, size)| (std::cmp::Reverse(*size), *name));
    for (name, size) in namespaces {
        text += &line(size, name);
    }
    text += &line(module_size.saturating_sub(code), "types, names, data and the like");
    text += &format!("\n{:>9}         for\n", "bytes");
    let mut origins: Vec<_> = origins.into_iter().collect();
    origins.sort_by_key(|(name, (size, _))| (std::cmp::Reverse(*size), *name));
    for ((namespace, origin), (size, count)) in origins.iter().take(SHOWN) {
        let name = match *namespace == compiler {
            true => (*origin).to_owned(),
            false => format!("{namespace}/{origin}"),
        };
        let functions = if *count == 1 { "function" } else { "functions" };
        text += &line(*size, &format!("{name} ({count} {functions})"));
    }
    let rest = origins.get(SHOWN..).unwrap_or_default();
    if !rest.is_empty() {
        let size = rest.iter().map(|(_, (size, _))| size).sum();
        text += &line(size, &format!("{} others", rest.len()));
    }
    text
}
