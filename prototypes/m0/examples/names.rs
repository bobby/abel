//! Prints the core names and signatures `wit-component` expects for a world.
use wit_component::dummy_module;
use wit_parser::{LiftLowerAbi, ManglingAndAbi, Resolve};
fn main() {
    let path = std::env::args().nth(1).expect("usage: names <file.wit>");
    let mut resolve = Resolve::default();
    let (pkg, _) = resolve.push_path(&path).unwrap();
    let world = resolve.select_world(&[pkg], None).unwrap();
    let wasm = dummy_module(
        &resolve,
        world,
        ManglingAndAbi::Legacy(LiftLowerAbi::AsyncCallback),
    );
    let module = wasmtime::Module::new(&wasmtime::Engine::default(), wasm).unwrap();
    for i in module.imports() {
        println!("import {:?} {:?} {:?}", i.module(), i.name(), i.ty());
    }
    for e in module.exports() {
        println!("export {:?} {:?}", e.name(), e.ty());
    }
}
