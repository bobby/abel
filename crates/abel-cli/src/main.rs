//! The `abel` command.

mod fmt;
mod lint;
mod listen;
mod mcp;
mod repl;
mod serve;
mod sizes;
mod test;

use abel_compiler::Compiler;
use abel_session::{Directory, Error, Host, MacroHost, Program, Project, Source, prelude, wasi};
use abel_syntax::Sources;
use abel_wit::{Component, Packages};
use clap::{Parser, Subcommand};
use std::io::IsTerminal;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

/// Abel: a small, statically typed Lisp for WebAssembly components.
#[derive(Parser)]
#[command(version)]
struct Args {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Start an interactive session, loading the current project if there is one
    Repl {
        /// Let editors connect, by default only from this computer
        #[arg(
            long,
            value_name = "ADDRESS",
            num_args = 0..=1,
            default_missing_value = "127.0.0.1:0"
        )]
        listen: Option<String>,
        /// Answer HTTP requests with the current function that is marked `^:http-handler`
        #[arg(
            long,
            value_name = "ADDRESS",
            num_args = 0..=1,
            default_missing_value = serve::ADDRESS
        )]
        serve: Option<String>,
        /// Write what happens to `.abel/sessions`
        #[arg(
            long,
            value_name = "WHAT",
            num_args = 0..=1,
            require_equals = true,
            default_missing_value = "events"
        )]
        log: Option<repl::Log>,
        #[command(flatten)]
        access: Access,
    },
    /// Let an agent use a session, as an MCP server over standard input and output. It is the session
    /// of `abel repl --listen` in this project, or else a new one that has what the flags give
    Mcp {
        #[command(flatten)]
        access: Access,
    },
    /// Show what happened in a session that wrote a log, by default the last one
    Log {
        /// A directory in `.abel/sessions`
        session: Option<PathBuf>,
    },
    /// Do again what a session did that wrote a log with `--log=effects`, by default the last one,
    /// without reaching anything outside. At a terminal, a prompt follows
    Replay {
        /// A directory in `.abel/sessions`
        session: Option<PathBuf>,
    },
    /// Run a source file, a component, or the current project
    Run {
        /// An `.abel` file or a component
        file: Option<PathBuf>,
        /// The function to call, with its arguments, such as 'add(1, 2)', instead of the one
        /// that is marked `^:main`
        #[arg(long, value_name = "CALL")]
        invoke: Option<String>,
        #[command(flatten)]
        access: Access,
        /// The program's own arguments, after `--`
        #[arg(last = true)]
        args: Vec<String>,
    },
    /// Answer HTTP requests with a source file, a component, or the current project
    Serve {
        /// An `.abel` file or a component, with a function that is marked `^:http-handler`
        file: Option<PathBuf>,
        /// Where to listen: an address with a port, or only a port
        #[arg(long, value_name = "ADDRESS", default_value = serve::ADDRESS)]
        addr: String,
        #[command(flatten)]
        access: Access,
    },
    /// Compile a source file or the current project to a component
    Build {
        /// An `.abel` file
        file: Option<PathBuf>,
        /// Where to write the component
        #[arg(short, long, value_name = "FILE")]
        output: Option<PathBuf>,
        /// Show what makes the component large
        #[arg(long)]
        sizes: bool,
        /// Import what the project's `:components` implement, instead of including them
        #[arg(long)]
        no_components: bool,
    },
    /// Run the tests of a source file or the current project
    Test {
        /// An `.abel` file
        file: Option<PathBuf>,
        /// Only run tests whose full name, such as `shop.pricing-test/discounts`, contains this
        #[arg(short, long, value_name = "TEXT")]
        filter: Vec<String>,
        #[command(flatten)]
        access: Access,
    },
    /// Format source files, or those of the current project
    Fmt {
        /// `.abel` files, or directories with them. `-` formats standard input
        files: Vec<PathBuf>,
        /// Change nothing, and fail if something would change
        #[arg(long)]
        check: bool,
    },
    /// Find what compiles but is likely a mistake, or has a simpler form, in a source file or
    /// the current project
    Lint {
        /// An `.abel` file
        file: Option<PathBuf>,
        /// Change what can be changed without changing what the code does
        #[arg(long)]
        fix: bool,
    },
    /// Help an editor, as a language server over standard input and output
    Lsp,
    /// Report errors without writing anything
    Check {
        /// An `.abel` file
        file: Option<PathBuf>,
    },
}

/// What programs can use besides the standard streams, clocks and random values.
#[derive(Clone, clap::Args)]
#[command(next_help_heading = "Access")]
struct Access {
    /// A directory that programs can read and change, with everything in it. They can know it
    /// by another name
    #[arg(long, value_name = "PATH[::NAME]")]
    dir: Vec<String>,
    /// A directory that programs can only read
    #[arg(long, value_name = "PATH[::NAME]")]
    read_dir: Vec<String>,
    /// An environment variable that programs can see. Without a value, it has that which
    /// `abel` sees
    #[arg(long, value_name = "NAME[=VALUE]")]
    env: Vec<String>,
    /// Let programs make HTTP requests
    #[arg(long)]
    http: bool,
    /// Let programs connect to other computers, look up names and listen for connections
    #[arg(long)]
    net: bool,
}

impl Access {
    /// Gives this to what the host runs.
    fn grant(&self, host: &mut Host) -> Result<()> {
        let variable = |text: &String| match text.split_once('=') {
            Some((name, value)) => Some((name.to_owned(), value.to_owned())),
            None => Some((text.clone(), std::env::var(text).ok()?)),
        };
        host.grants.env = self.env.iter().filter_map(variable).collect();
        host.grants.http = self.http;
        host.grants.net = self.net;
        let all = self.dir.iter().map(|text| (text, true));
        for (text, writable) in all.chain(self.read_dir.iter().map(|text| (text, false))) {
            let (path, name) = text.split_once("::").unwrap_or((text, text));
            std::fs::read_dir(path).map_err(|e| plain(format!("{path}: {e}")))?;
            host.grants.dirs.push(wasi::Directory {
                path: path.into(),
                name: name.into(),
                writable,
            });
        }
        Ok(())
    }
}

/// An error that is ready to print.
type Result<T> = std::result::Result<T, String>;

/// The library, which `build.rs` compiled.
static PRELUDE: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/prelude"));

fn main() -> ExitCode {
    // SAFETY: The build script got it from `prelude::build`.
    let is_usable = unsafe { prelude::provide(PRELUDE) };
    debug_assert!(is_usable, "it has the format of this version");
    let args = Args::parse();
    // Long expressions nest deeply, so leave plenty of stack for the compiler.
    let thread = std::thread::Builder::new().stack_size(256 << 20).spawn(move || run(args.command));
    match thread.unwrap().join() {
        Ok(Ok(code)) => code,
        Ok(Err(message)) => {
            eprintln!("{}", message.trim_end());
            ExitCode::FAILURE
        }
        // The panic has been reported already.
        Err(_) => ExitCode::from(101),
    }
}

fn run(command: Command) -> Result<ExitCode> {
    match command {
        Command::Repl { listen, serve, log, access } => {
            return repl::run(&access, listen.as_deref(), serve.as_deref(), log);
        }
        Command::Mcp { access } => return mcp::run(access),
        Command::Log { session } => return repl::show_log(session),
        Command::Replay { session } => return repl::replay(session),
        Command::Test { file, filter, access } => {
            return test::run(file.as_deref(), &filter, &access);
        }
        Command::Run { file, invoke, access, args } => {
            return with_program(file.as_deref(), &access, args, |program, source, sources| {
                start(program, invoke.as_deref(), source, sources)
            });
        }
        Command::Serve { file, addr, access } => {
            return with_program(
                file.as_deref(),
                &access,
                Vec::new(),
                |program, source, sources| serve::run(program, &addr, source, sources),
            );
        }
        Command::Build { file, output, sizes, no_components } => {
            let built = Built::new(file.as_deref())?;
            let output = output.unwrap_or(built.output);
            if let Some(directory) = output.parent() {
                std::fs::create_dir_all(directory)
                    .map_err(|e| plain(format!("{}: {e}", directory.display())))?;
            }
            let (bytes, included) = match &built.project {
                Some(project) if !no_components => {
                    project.compose(&built.component.bytes).map_err(|e| plain(format!("{e:#}")))?
                }
                _ => (built.component.bytes.clone(), Vec::new()),
            };
            std::fs::write(&output, &bytes)
                .map_err(|e| plain(format!("{}: {e}", output.display())))?;
            let with = match included.is_empty() {
                true => String::new(),
                false => format!(", with {}", included.join(", ")),
            };
            println!(
                "wrote {} ({} bytes, of which {} are code{with})",
                output.display(),
                bytes.len(),
                built.component.core_size
            );
            if sizes {
                let component = &built.component;
                print!("{}", sizes::report(&component.parts, component.core_size));
            }
            if built.component.known_hashes {
                eprintln!(
                    "note: whoever chooses the keys of its maps can make them slow; the world \
                     can prevent that with `import wasi:random/insecure-seed@0.3.0;`"
                );
            }
        }
        Command::Fmt { files, check } => return fmt::run(&files, check),
        Command::Lint { file, fix } => return lint::run(file.as_deref(), fix),
        Command::Lsp => {
            let input = std::io::BufReader::new(std::io::stdin());
            let version = env!("CARGO_PKG_VERSION");
            let has_left = abel_tools::server::serve(input, std::io::stdout(), version);
            let has_left = has_left.map_err(|e| plain(e.to_string()))?;
            return Ok(ExitCode::from(!has_left as u8));
        }
        Command::Check { file } => {
            Built::new(file.as_deref())?;
        }
    }
    Ok(ExitCode::SUCCESS)
}

/// Whether to color output written to a stream.
fn use_color(stream: impl IsTerminal) -> bool {
    stream.is_terminal() && std::env::var_os("NO_COLOR").is_none_or(|v| v.is_empty())
}

fn plain(message: impl std::fmt::Display) -> String {
    match use_color(std::io::stderr()) {
        true => format!("\x1b[1;31merror\x1b[0m: {message}"),
        false => format!("error: {message}"),
    }
}

fn is_source(path: &Path) -> bool {
    path.extension().is_some_and(|e| e == "abel")
}

fn read(path: &Path) -> Result<Vec<u8>> {
    std::fs::read(path).map_err(|e| plain(format!("{}: {e}", path.display())))
}

fn read_source(path: &Path) -> Result<String> {
    String::from_utf8(read(path)?).map_err(|_| plain(format!("{} isn't UTF-8", path.display())))
}

/// Opens the project around the current directory.
fn open_project() -> Result<Project> {
    Project::open(&project_root()?, use_color(std::io::stderr()))
}

fn project_root() -> Result<PathBuf> {
    let current = std::env::current_dir().map_err(plain)?;
    Project::find(&current)
        .ok_or_else(|| plain("name a file, or run this in a directory with `abel.edn`"))
}

/// A program's arguments, the first of which is its own name.
fn arguments(file: Option<&Path>, args: Vec<String>) -> Vec<String> {
    let name = file.map_or("program".into(), |file| file.display().to_string());
    std::iter::once(name).chain(args).collect()
}

/// Says which flags allow what was denied since the last time.
fn hints(grants: &wasi::Grants) -> Vec<&'static str> {
    grants.denied.take().into_iter().map(hint).collect()
}

fn hint(access: wasi::Access) -> &'static str {
    match access {
        wasi::Access::Http => "note: an HTTP request was denied; `--http` allows them",
        wasi::Access::Net => "note: the use of the network was denied; `--net` allows it",
    }
}

/// Uses a component, or what a source file or the current project is compiled to.
fn with_program(
    file: Option<&Path>,
    access: &Access,
    args: Vec<String>,
    run: impl FnOnce(&Program, Option<Source>, &Sources) -> Result<ExitCode>,
) -> Result<ExitCode> {
    if let Some(file) = file.filter(|file| !is_source(file)) {
        let bytes = read(file)?;
        let mut program =
            Program::new(&bytes).map_err(|e| plain(format!("{}: {e:#}", file.display())))?;
        access.grant(&mut program.host)?;
        program.host.grants.args = arguments(Some(file), args);
        return run(&program, None, &Sources::default());
    }
    let built = Built::new(file)?;
    let mut program = Program::new(&built.component.bytes).map_err(|e| plain(format!("{e:#}")))?;
    if let Some(project) = &built.project {
        project.provide(&mut program.host).map_err(|e| plain(format!("{e:#}")))?;
    }
    let source =
        Some((built.compiler.state(), &built.compiler.sources, &built.component.sites[..]));
    access.grant(&mut program.host)?;
    program.host.grants.args = arguments(file, args);
    run(&program, source, &built.compiler.sources)
}

/// Runs a program and prints what a function returns.
fn start(
    program: &Program,
    invoke: Option<&str>,
    source: Option<Source>,
    sources: &Sources,
) -> Result<ExitCode> {
    if invoke.is_none() && !program.has_main() && program.has_handler() {
        return Err(plain("this answers HTTP requests: use `abel serve`"));
    }
    let result = match invoke {
        None if program.has_main() => program.main(source),
        _ => program.call(invoke.unwrap_or("main()"), source).map(|value| {
            value.into_iter().for_each(|value| println!("{value}"));
            0
        }),
    };
    for hint in hints(&program.host.grants) {
        eprintln!("{hint}");
    }
    match result {
        // Systems have no larger ones.
        Ok(status) | Err(Error::Exit(status)) => Ok(ExitCode::from(status as u8)),
        Err(error) => Err(error.render(sources, use_color(std::io::stderr()))),
    }
}

/// A compiled program.
struct Built {
    compiler: Compiler,
    component: Component,
    project: Option<Project>,
    /// Where `abel build` writes it by default.
    output: PathBuf,
}

impl Built {
    /// Compiles a file, or the project around the current directory.
    fn new(file: Option<&Path>) -> Result<Self> {
        match file {
            Some(file) => Self::file(file),
            None => Self::project(),
        }
    }

    fn finish(compiler: Compiler, project: Option<Project>, output: PathBuf) -> Result<Self> {
        let packages = project.as_ref().map(|p| p.packages.clone()).unwrap_or_else(Packages::wasi);
        match packages.build(&compiler) {
            Ok(component) => Ok(Self { compiler, component, project, output }),
            Err(errors) => Err(render(&compiler, errors)),
        }
    }

    fn file(file: &Path) -> Result<Self> {
        let text = read_source(file)?;
        let directory = Directory::around(file, &text);
        let mut compiler = Compiler::new(Box::new(directory), Box::new(Packages::wasi()));
        compiler.macros = Box::new(MacroHost::new().map_err(plain)?);
        let unit = compiler
            .load_file(&file.display().to_string(), &text)
            .map_err(|errors| render(&compiler, errors))?;
        warn(&compiler.sources, unit.warnings);
        Self::finish(compiler, None, file.with_extension("wasm"))
    }

    fn project() -> Result<Self> {
        let project = open_project()?;
        let root = project.root.clone();
        let mut compiler = project.compiler().map_err(plain)?;
        for namespace in project.namespaces().map_err(plain)? {
            let unit = compiler.require(&namespace).map_err(|errors| render(&compiler, errors))?;
            warn(&compiler.sources, unit.warnings);
        }
        let name = root.file_name().unwrap_or("program".as_ref());
        let output = root.join("target").join(name).with_added_extension("wasm");
        Self::finish(compiler, Some(project), output)
    }
}

/// Shows what may be mistakes in code that can run.
fn warn(sources: &Sources, warnings: Vec<abel_syntax::Diagnostic>) {
    for warning in warnings {
        eprintln!("{}", warning.render(sources, use_color(std::io::stderr())));
    }
}

fn render(compiler: &Compiler, errors: Vec<abel_syntax::Diagnostic>) -> String {
    render_all(&compiler.sources, errors)
}

fn render_all(sources: &Sources, errors: Vec<abel_syntax::Diagnostic>) -> String {
    Error::Compile(errors).render(sources, use_color(std::io::stderr()))
}
