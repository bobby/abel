//! `embedding <shared.wasm> <handler.wasm>`: serves HTTP on port 8080.

use wasmtime::{Result, format_err};

#[tokio::main]
async fn main() -> Result<()> {
    let [_, shared, handler] = &std::env::args().collect::<Vec<_>>()[..] else {
        return Err(format_err!("usage: embedding <shared.wasm> <handler.wasm>"));
    };
    let host = embedding::Host::new(&std::fs::read(shared)?, &std::fs::read(handler)?).await?;
    let listener = tokio::net::TcpListener::bind("127.0.0.1:8080").await?;
    println!("Listening on http://localhost:8080");
    host.serve(listener).await
}
