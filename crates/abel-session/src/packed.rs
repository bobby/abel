//! What a project has besides the text of its namespaces, so that a session can be replayed without it.

use crate::journal::Bytes;
use abel_compiler::Loader;
use abel_wit::Packages;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

/// WIT packages, components and where namespaces are. The names of files are as people see them.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Packed {
    /// The directories with namespaces, and whether each is that of another project.
    pub paths: Vec<(String, bool)>,
    pub wit: Vec<Tree>,
    /// The same of other projects.
    pub other_wit: Vec<(String, Vec<Tree>)>,
    pub components: Vec<(String, Bytes)>,
    pub world: Option<String>,
}

/// A file, or a directory with the paths and contents of the files in it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Tree {
    File(String, Bytes),
    Directory(Vec<(String, Bytes)>),
}

impl Tree {
    pub fn read(path: &Path) -> std::io::Result<Self> {
        fn visit(at: &Path, name: &str, all: &mut Vec<(String, Bytes)>) -> std::io::Result<()> {
            for entry in at.read_dir()? {
                let path = entry?.path();
                let Some(last) = path.file_name().and_then(|name| name.to_str()) else { continue };
                let name = if name.is_empty() { last.to_owned() } else { format!("{name}/{last}") };
                if path.is_dir() {
                    visit(&path, &name, all)?;
                } else if path.extension().is_some_and(|e| e == "wit" || e == "wasm" || e == "wat")
                {
                    all.push((name, Bytes(std::fs::read(&path)?)));
                }
            }
            Ok(())
        }
        if path.is_dir() {
            let mut all = Vec::new();
            visit(path, "", &mut all)?;
            all.sort_by(|a, b| a.0.cmp(&b.0));
            return Ok(Self::Directory(all));
        }
        let name = path.file_name().unwrap_or_default().to_string_lossy().into_owned();
        Ok(Self::File(name, Bytes(std::fs::read(path)?)))
    }

    /// Writes it into a directory. Returns its path.
    fn write(&self, to: &Path) -> Result<PathBuf, String> {
        let write = |name: &str, bytes: &Bytes| {
            // The log can be from somebody else.
            let is_inside = |part| matches!(part, std::path::Component::Normal(_));
            if !Path::new(name).components().all(is_inside) {
                return Err(format!("`{name}` isn't the name of a file in a directory"));
            }
            let path = to.join(name);
            let parent = path.parent().expect("it is in a directory");
            std::fs::create_dir_all(parent)
                .and_then(|()| std::fs::write(&path, &bytes.0))
                .map_err(|e| format!("{}: {e}", path.display()))?;
            Ok(path)
        };
        match self {
            Self::File(name, bytes) => write(name, bytes),
            Self::Directory(all) => {
                std::fs::create_dir_all(to).map_err(|e| format!("{}: {e}", to.display()))?;
                all.iter().try_for_each(|(name, bytes)| write(name, bytes).map(drop))?;
                Ok(to.to_owned())
            }
        }
    }
}

impl Packed {
    /// Reads the WIT packages again, from a directory that is there only for that.
    pub fn packages(&self) -> Result<Packages, String> {
        if self.wit.is_empty() && self.other_wit.is_empty() && self.components.is_empty() {
            return Ok(Packages::wasi());
        }
        let directory = tempfile::tempdir().map_err(|e| e.to_string())?;
        let mut count = 0;
        let mut write = |all: &[Tree]| -> Result<Vec<PathBuf>, String> {
            let write = |tree: &Tree| {
                count += 1;
                tree.write(&directory.path().join(count.to_string()))
            };
            all.iter().map(write).collect()
        };
        let own = write(&self.wit)?;
        let others = self.other_wit.iter().map(|(name, all)| Ok((name.clone(), write(all)?)));
        let others = others.collect::<Result<Vec<_>, String>>()?;
        let components = self.components.iter();
        let components: Vec<_> =
            components.map(|(name, bytes)| (name.clone(), bytes.0.clone())).collect();
        Packages::load(&own, &others, &components, self.world.as_deref())
    }
}

/// The files that a recorded session read, by name.
pub type Texts = Arc<Mutex<HashMap<String, String>>>;

/// Finds namespaces in these files instead of on disk.
pub struct Recorded {
    pub paths: Vec<(String, bool)>,
    pub texts: Texts,
}

impl Recorded {
    fn locate(&self, namespace: &str) -> Option<(String, String, bool)> {
        let relative = format!("{}.abel", namespace.replace('.', "/"));
        let texts = self.texts.lock().unwrap();
        self.paths.iter().find_map(|(path, is_other)| {
            let name = match path.is_empty() {
                true => relative.clone(),
                false => Path::new(path).join(&relative).display().to_string(),
            };
            let text = texts.get(&name)?.clone();
            Some((name, text, *is_other))
        })
    }
}

impl Loader for Recorded {
    fn load(&self, namespace: &str) -> Result<Option<(String, String)>, String> {
        Ok(self.locate(namespace).map(|(name, text, _)| (name, text)))
    }

    fn is_dependency(&self, namespace: &str) -> bool {
        self.locate(namespace).is_some_and(|(_, _, is_other)| is_other)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn files_stay_in_their_directory() {
        let to = tempfile::tempdir().unwrap();
        for name in ["../a.wit", "/tmp/a.wit", "a/../../b.wit"] {
            let tree = Tree::Directory(vec![(name.into(), Bytes(b"x".to_vec()))]);
            assert!(tree.write(&to.path().join("in")).unwrap_err().contains("isn't the name"));
        }
    }
}
