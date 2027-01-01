//! Finds likely mistakes, and changes what can be simpler.

use crate::{Result, plain, project_root, read_source, render_all, use_color};
use abel_session::Unsaved;
use abel_tools::{Analysis, lint};
use std::path::Path;
use std::process::ExitCode;

/// How often fixes can lead to others.
const MAX_ROUNDS: usize = 20;

pub fn run(file: Option<&Path>, fix: bool) -> Result<ExitCode> {
    let mut changed = std::collections::BTreeSet::new();
    for round in 0.. {
        let analysis = check(file)?;
        let findings = lint::lint(&analysis);
        let mut is_changed = false;
        if fix && round < MAX_ROUNDS {
            for path in &analysis.own {
                let Some(id) = analysis.files.get(path) else { continue };
                let own: Vec<_> = findings.iter().filter(|f| f.span.file == *id).cloned().collect();
                if let Some(text) = lint::fixed(&analysis.sources.text(*id), &own) {
                    std::fs::write(path, text)
                        .map_err(|e| plain(format!("{}: {e}", path.display())))?;
                    is_changed = true;
                    changed.insert(path.clone());
                }
            }
        }
        if is_changed {
            continue;
        }
        changed.iter().for_each(|path| println!("fixed {}", path.display()));
        for finding in &findings {
            let color = use_color(std::io::stdout());
            println!("{}", finding.diagnostic().render(&analysis.sources, color));
        }
        return Ok(ExitCode::from(!findings.is_empty() as u8));
    }
    unreachable!()
}

fn check(file: Option<&Path>) -> Result<Analysis> {
    let analysis = match file {
        Some(file) => Analysis::file(file, &read_source(file)?, &Unsaved::default()),
        None => Analysis::project(&project_root()?, &Unsaved::default()),
    };
    let analysis = analysis.map_err(plain)?;
    match analysis.has_errors() {
        true => Err(render_all(&analysis.sources, analysis.diagnostics)),
        false => Ok(analysis),
    }
}
