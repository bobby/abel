//! The WASI packages that come with Abel, next to those of projects.

use abel_wit::Packages;
use std::path::{Path, PathBuf};

fn write(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = std::fs::remove_dir_all(&root);
    for (file, text) in files {
        let path = root.join(file);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    root
}

fn names(packages: &Packages) -> Vec<String> {
    let mut names: Vec<_> =
        packages.resolve().package_names.keys().map(|name| name.to_string()).collect();
    names.sort();
    names
}

/// Those of WASI, and the one with which sessions get HTTP requests.
const ALL: [&str; 7] = [
    "abel:serve@0.1.0",
    "wasi:cli@0.3.0",
    "wasi:clocks@0.3.0",
    "wasi:filesystem@0.3.0",
    "wasi:http@0.3.0",
    "wasi:random@0.3.0",
    "wasi:sockets@0.3.0",
];

#[test]
fn wasi_is_always_there() {
    assert_eq!(names(&Packages::wasi()), ALL);
    // A project can use it without having it.
    let wit =
        "package a:b; world w { import wasi:http/types@0.3.0; include wasi:cli/imports@0.3.0; }";
    let root = write("uses", &[("w.wit", wit)]);
    let packages = Packages::load(&[root], &[], &[], None).unwrap();
    assert_eq!(names(&packages)[1..], ALL);
}

#[test]
fn what_a_project_has_itself_wins() {
    let main = "package a:b; world w { import wasi:clocks/mine@0.3.0; }";
    let clocks = "package wasi:clocks@0.3.0; interface mine { f: func(); }";
    let root = write("own", &[("w.wit", main), ("deps/clocks.wit", clocks)]);
    let packages = Packages::load(&[root], &[], &[], None).unwrap();
    // Those that need more than this one has are left out.
    let expected = ["a:b", "wasi:clocks@0.3.0", "wasi:random@0.3.0"];
    assert_eq!(names(&packages), expected);

    let clocks = include_str!("../wit/clocks.wit");
    let main = "package a:b; world w { import wasi:clocks/system-clock@0.3.0; }";
    let root = write("same", &[("w.wit", main), ("deps/clocks/clocks.wit", clocks)]);
    let packages = Packages::load(&[root], &[], &[], None).unwrap();
    assert_eq!(names(&packages)[1..], ALL);

    // Another version is the only one too.
    let clocks = clocks.replace("0.3.0", "0.2.0");
    let main = "package a:b; world w { import wasi:clocks/system-clock@0.2.0; }";
    let root = write("older", &[("w.wit", main), ("deps/clocks.wit", &clocks)]);
    let packages = Packages::load(&[root], &[], &[], None).unwrap();
    assert!(names(&packages).contains(&"wasi:clocks@0.2.0".to_owned()));
    assert!(!names(&packages).contains(&"wasi:clocks@0.3.0".to_owned()));
}

#[test]
fn mistakes_in_a_project_are_reported() {
    let root = write("wrong", &[("w.wit", "package a:b; world w { import wasi:no/such; }")]);
    let error = Packages::load(&[root], &[], &[], None).err().unwrap();
    assert!(error.contains("wasi:no"), "{error}");
}
