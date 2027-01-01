//! Formats files.

use crate::{Result, plain, project_root, read_source, use_color};
use abel_session::Project;
use abel_syntax::{Sources, format};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

pub fn run(files: &[PathBuf], check: bool) -> Result<ExitCode> {
    if files == [Path::new("-")] {
        let mut text = String::new();
        std::io::stdin().read_to_string(&mut text).map_err(plain)?;
        let formatted = formatted("standard input", &text)?;
        if !check {
            std::io::stdout().write_all(formatted.as_bytes()).map_err(plain)?;
        }
        return Ok(ExitCode::from((check && formatted != text) as u8));
    }
    let all = match files {
        [] => Project::files(&project_root()?, use_color(std::io::stderr()))?,
        files => sources(files)?,
    };
    let (mut changed, mut errors) = (0, Vec::new());
    for path in &all {
        let text = read_source(path)?;
        match formatted(&path.display().to_string(), &text) {
            Ok(new) if new == text => {}
            Ok(new) => {
                changed += 1;
                if check {
                    println!("{} isn't formatted", path.display());
                } else {
                    std::fs::write(path, new)
                        .map_err(|e| plain(format!("{}: {e}", path.display())))?;
                    println!("formatted {}", path.display());
                }
            }
            // The other files are formatted all the same.
            Err(error) => errors.push(error),
        }
    }
    match errors.is_empty() {
        true => Ok(ExitCode::from((check && changed > 0) as u8)),
        false => Err(errors.join("\n")),
    }
}

fn formatted(name: &str, text: &str) -> Result<String> {
    format(text).map_err(|error| {
        let mut sources = Sources::default();
        sources.add(name, text);
        error.diagnostic.render(&sources, use_color(std::io::stderr()))
    })
}

/// The files that are named, and the source files in directories that are.
pub fn sources(paths: &[PathBuf]) -> Result<Vec<PathBuf>> {
    fn visit(directory: &Path, found: &mut Vec<PathBuf>) -> std::io::Result<()> {
        let mut all = directory.read_dir()?.collect::<std::io::Result<Vec<_>>>()?;
        all.sort_by_key(|entry| entry.file_name());
        for entry in all {
            let (path, kind) = (entry.path(), entry.file_type()?);
            let is_hidden = entry.file_name().to_string_lossy().starts_with('.');
            if kind.is_dir() && !is_hidden {
                visit(&path, found)?;
            } else if kind.is_file() && path.extension().is_some_and(|e| e == "abel") {
                found.push(path);
            }
        }
        Ok(())
    }
    let mut found = Vec::new();
    for path in paths {
        match path.is_dir() {
            true => {
                visit(path, &mut found).map_err(|e| plain(format!("{}: {e}", path.display())))?
            }
            false => found.push(path.clone()),
        }
    }
    Ok(found)
}
