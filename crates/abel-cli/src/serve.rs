//! `abel serve`: answers HTTP requests with a program.

use crate::{Result, hints, plain, use_color};
use abel_session::{Event, Program, Source, stopped};
use abel_syntax::Sources;
use std::net::{SocketAddr, TcpListener};
use std::process::ExitCode;
use std::time::Duration;
use tokio::sync::watch;

/// Where requests come from, unless the user says something else.
pub const ADDRESS: &str = "127.0.0.1:8080";

/// What the process ends with if it doesn't stop by itself. The signal has this number.
const INTERRUPTED: i32 = 130;

pub fn run(
    program: &Program,
    address: &str,
    source: Option<Source>,
    sources: &Sources,
) -> Result<ExitCode> {
    if !program.has_handler() {
        let why = match program.has_main() {
            true => "this is a program that runs once: use `abel run`",
            false => "nothing answers HTTP requests here: mark a function with `^:http-handler`",
        };
        return Err(plain(why));
    }
    let listener = listen(address)?;
    let (ask, stop) = watch::channel(false);
    ctrlc::set_handler(move || {
        if ask.send_replace(true) {
            std::process::exit(INTERRUPTED);
        }
        // Code that never waits can't be asked to stop.
        std::thread::spawn(|| {
            std::thread::sleep(Duration::from_secs(4));
            std::process::exit(INTERRUPTED);
        });
    })
    .map_err(plain)?;
    let served = program.serve(listener, stop, |event| {
        match event {
            Event::Answered => {}
            Event::Stopped(error) => {
                let error = stopped(&error, source);
                eprintln!("{}", error.render(sources, use_color(std::io::stderr())).trim_end());
                eprintln!(
                    "note: the program starts again with the next request, with new values of atoms"
                );
            }
            Event::Failed(error) => {
                eprintln!("{}", plain(format!("the handler returned the error `{error}`")));
            }
        }
        for hint in hints(&program.host.grants) {
            eprintln!("{hint}");
        }
    });
    served.map_err(|e| stopped(&e, source).render(sources, use_color(std::io::stderr())))?;
    Ok(ExitCode::SUCCESS)
}

/// Listens, and says where.
pub fn listen(address: &str) -> Result<TcpListener> {
    let address = match address.parse::<u16>() {
        Ok(port) => format!("127.0.0.1:{port}"),
        Err(_) => address.to_owned(),
    };
    let listener = TcpListener::bind(&address).map_err(|e| match e.kind() {
        std::io::ErrorKind::AddrInUse => {
            plain(format!("something else listens on {address}: choose another port with `--addr`"))
        }
        _ => plain(format!("{address}: {e}")),
    })?;
    let own = listener.local_addr().map_err(plain)?;
    println!("Listening on http://{}", shown(own));
    if !own.ip().is_loopback() {
        println!("Other computers can use it too. Nothing that they send or receive is encrypted.");
    }
    Ok(listener)
}

/// How a browser can write an address.
fn shown(address: SocketAddr) -> String {
    match address.ip().is_loopback() || address.ip().is_unspecified() {
        true => format!("localhost:{}", address.port()),
        false => address.to_string(),
    }
}
