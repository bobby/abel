//! The WIT packages of WASI, which come with Abel.

use std::collections::HashSet;
use std::path::{Path, PathBuf};
use wit_component::DecodedWasm;
use wit_parser::{PackageName, Resolve, UnresolvedPackageGroup};

/// Each after those that it needs.
const PACKAGES: [(&str, &str); 7] = [
    ("clocks", include_str!("../wit/clocks.wit")),
    ("random", include_str!("../wit/random.wit")),
    ("filesystem", include_str!("../wit/filesystem.wit")),
    ("sockets", include_str!("../wit/sockets.wit")),
    ("cli", include_str!("../wit/cli.wit")),
    ("http", include_str!("../wit/http.wit")),
    // This one isn't WASI's: sessions get HTTP requests with it.
    ("serve", include_str!("../wit/serve.wit")),
];

/// Adds the packages of WASI, except those that are there already in some version, and those
/// that need something else than what is there.
fn add(resolve: &mut Resolve, is_known: impl Fn(&str) -> bool) {
    for (name, text) in PACKAGES.iter().filter(|(name, _)| !is_known(name)) {
        let group = UnresolvedPackageGroup::parse(format!("{name}.wit"), text);
        let group = group.map_err(|(_, e)| e).expect("WASI's packages are valid");
        let mut needs = group.main.foreign_deps.keys();
        if !needs.all(|name| resolve.package_names.contains_key(name)) {
            continue;
        }
        // Another one of the same version may lack something. A failure leaves half of it.
        let before = resolve.clone();
        if resolve.push_group(group).is_err() {
            *resolve = before;
        }
    }
}

/// The packages of WASI, without those that some WIT packages have themselves.
pub fn before(own: &[impl AsRef<Path>]) -> Resolve {
    let own = own.iter().flat_map(|path| names(path.as_ref())).collect();
    let mut resolve = Resolve::default();
    add(&mut resolve, |name| has(&own, name));
    resolve
}

/// Adds those packages of WASI that need some of the project's.
pub fn after(resolve: &mut Resolve) {
    let own = resolve.package_names.keys().cloned().collect();
    add(resolve, |name| has(&own, name));
}

fn has(all: &HashSet<PackageName>, name: &str) -> bool {
    let namespace = if name == "serve" { "abel" } else { "wasi" };
    all.iter().any(|known| known.namespace == namespace && known.name == name)
}

/// The names of the packages in a file, or in a directory and those that it needs. What can't
/// be read has none, and is reported later.
pub fn names(path: &Path) -> Vec<PackageName> {
    let mut names = Vec::new();
    let mut add = |path: PathBuf| {
        let group = match path.extension().and_then(|e| e.to_str()) {
            _ if path.is_dir() => UnresolvedPackageGroup::parse_dir(&path).ok(),
            Some("wasm" | "wat") => {
                let bytes = std::fs::read(&path).unwrap_or_default();
                if let Ok(DecodedWasm::WitPackage(resolve, _)) = wit_component::decode(&bytes) {
                    names.extend(resolve.package_names.into_keys());
                }
                None
            }
            _ => std::fs::read_to_string(&path)
                .ok()
                .and_then(|text| UnresolvedPackageGroup::parse(&path, &text).ok()),
        };
        if let Some(group) = group {
            names.extend(group.nested.into_iter().chain([group.main]).map(|package| package.name));
        }
    };
    add(path.to_owned());
    if let Ok(entries) = std::fs::read_dir(path.join("deps")) {
        entries.filter_map(Result::ok).for_each(|entry| add(entry.path()));
    }
    names
}
