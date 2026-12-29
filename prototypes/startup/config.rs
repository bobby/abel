/// Settings shared by the build script, which compiles the library, and the program,
/// which loads it. Wasmtime rejects precompiled code if they differ.
fn config() -> wasmtime::Config {
    let mut config = wasmtime::Config::new();
    config.epoch_interruption(true);
    config
}
