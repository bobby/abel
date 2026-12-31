//! Compiles Abel's library, so that `abel` needn't do that whenever it starts.

use abel_session::prelude::{self, Native};
use std::path::Path;
use std::{env, fs};

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    let target = env::var("TARGET").unwrap();
    // Naming the target leaves out what the user's processor might lack.
    let prelude = prelude::build(Native::For(&target)).or_else(|error| {
        println!("cargo::warning=the library can't be compiled for {target}: {error:#}");
        println!("cargo::warning=`abel` will compile it when it is used");
        prelude::build(Native::None)
    });
    let path = Path::new(&env::var("OUT_DIR").unwrap()).join("prelude");
    fs::write(path, prelude.expect("the library has no mistakes")).unwrap();
}
