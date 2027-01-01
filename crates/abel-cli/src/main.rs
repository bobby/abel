//! The `abel` command.

mod events;
mod fmt;
mod listen;
mod repl;
mod sizes;
mod test;

use abel_compiler::{Compiler, Loader};
use abel_session::{Error, Host, MacroHost, Program, Project, Source, prelude, wasi};
use abel_syntax::{Kind, Sources, read_one};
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
        #[command(flatten)]
        access: Access,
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
    /// Report errors without writing anything
    Check {
        /// An `.abel` file
        file: Option<PathBuf>,
    },
}

/// What programs can use besides the standard streams, clocks and random values.
#[derive(clap::Args)]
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
        Command::Repl { listen, access } => return repl::run(&access, listen.as_deref()),
        Command::Test { file, filter, access } => {
            return test::run(file.as_deref(), &filter, &access);
        }
        Command::Run { file: Some(file), invoke, access, args } if !is_source(&file) => {
            let bytes = read(&file)?;
            let mut program =
                Program::new(&bytes).map_err(|e| plain(format!("{}: {e:#}", file.display())))?;
            access.grant(&mut program.host)?;
            program.host.grants.args = arguments(Some(&file), args);
            return start(&program, invoke.as_deref(), None, &Sources::default());
        }
        Command::Run { file, invoke, access, args } => {
            let built = Built::new(file.as_deref())?;
            let mut program =
                Program::new(&built.component.bytes).map_err(|e| plain(format!("{e:#}")))?;
            if let Some(project) = &built.project {
                project.provide(&mut program.host).map_err(|e| plain(format!("{e:#}")))?;
            }
            let source =
                Some((built.compiler.state(), &built.compiler.sources, &built.component.sites[..]));
            access.grant(&mut program.host)?;
            program.host.grants.args = arguments(file.as_deref(), args);
            return start(&program, invoke.as_deref(), source, &built.compiler.sources);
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
fn hints(grants: &wasi::Grants) -> Vec<String> {
    let hint = |access| match access {
        wasi::Access::Http => "note: an HTTP request was denied; `--http` allows them",
        wasi::Access::Net => "note: the use of the network was denied; `--net` allows it",
    };
    grants.denied.take().into_iter().map(|access| hint(access).to_owned()).collect()
}

/// Runs a program and prints what a function returns.
fn start(
    program: &Program,
    invoke: Option<&str>,
    source: Option<Source>,
    sources: &Sources,
) -> Result<ExitCode> {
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

/// Finds namespaces next to a source file that isn't in a project.
struct Directory(PathBuf);

impl Loader for Directory {
    fn load(&self, namespace: &str) -> std::result::Result<Option<(String, String)>, String> {
        let path = self.0.join(namespace.replace('.', "/")).with_extension("abel");
        match std::fs::read_to_string(&path) {
            Ok(text) => Ok(Some((path.display().to_string(), text))),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(format!("{}: {e}", path.display())),
        }
    }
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
        let directory = source_root(file, &text);
        let mut compiler =
            Compiler::new(Box::new(Directory(directory)), Box::new(Packages::wasi()));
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
    Error::Compile(errors).render(&compiler.sources, use_color(std::io::stderr()))
}

/// The directory that a file's namespace is relative to: `src` for `src/a/b.abel` if it
/// defines `a.b`.
fn source_root(file: &Path, text: &str) -> PathBuf {
    let id = Sources::default().add("", text);
    let first = read_one(id, text, 0).ok().flatten().map(|(form, _)| form);
    let namespace = first.and_then(|form| match &form.kind {
        Kind::List(items) if items.first()?.name() == Some("ns") => {
            Some(items.get(1)?.name()?.to_owned())
        }
        _ => None,
    });
    let depth = namespace.map_or(1, |ns| ns.split('.').count());
    file.ancestors().nth(depth).unwrap_or(Path::new("")).to_owned()
}
