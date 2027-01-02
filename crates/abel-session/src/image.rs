//! What a session's code has at some time, so that another runtime can go on from there.

use crate::host::Kind;
use crate::runtime::Root;
use abel_compiler::emit::Details;
use abel_compiler::patch::{Revision, TypeInfo};
use abel_compiler::wit::Import;
use abel_compiler::{Checkpoint, TypeId};
use std::collections::{BTreeMap, HashMap};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Weak};
use wasmtime::{Module, Val};

/// How much of memory images share if it is the same.
const PAGE: usize = 4096;

/// What a runtime did to have its code. Doing it again makes the same functions and globals, in the
/// same order.
pub(crate) enum Step {
    /// Loaded one of the library's modules.
    Library(u32),
    Patch {
        revision: Revision,
        module: Module,
        details: Arc<Details>,
        types: Vec<(TypeId, TypeInfo)>,
        /// The slots of the table that got back what they had, because the patch failed.
        reverted: Vec<u32>,
    },
}

/// A part of memory that several images can have.
pub(crate) struct Page {
    bytes: Box<[u8]>,
    total: Arc<AtomicUsize>,
}

impl Drop for Page {
    fn drop(&mut self) {
        self.total.fetch_sub(self.bytes.len(), Ordering::Relaxed);
    }
}

/// The pages of the last image of a runtime, and how many bytes those of all images have.
#[derive(Default)]
pub(crate) struct Pages {
    last: Vec<Weak<Page>>,
    total: Arc<AtomicUsize>,
}

impl Pages {
    /// Copies what differs from the last image.
    pub fn copy(&mut self, memory: &[u8]) -> Vec<Arc<Page>> {
        let mut last = self.last.iter().map(Weak::upgrade);
        let pages = memory.chunks(PAGE).map(|bytes| match last.next().flatten() {
            Some(page) if *page.bytes == *bytes => page,
            _ => {
                self.total.fetch_add(bytes.len(), Ordering::Relaxed);
                Arc::new(Page { bytes: bytes.into(), total: self.total.clone() })
            }
        });
        let pages: Vec<_> = pages.collect();
        self.last = pages.iter().map(Arc::downgrade).collect();
        pages
    }

    /// For a runtime that goes on from an image.
    pub fn of(&self, pages: &[Arc<Page>]) -> Self {
        Self { last: pages.iter().map(Arc::downgrade).collect(), total: self.total.clone() }
    }

    /// How many bytes all images have together.
    pub fn total(&self) -> usize {
        self.total.load(Ordering::Relaxed)
    }
}

/// What was open when an image was made, which it can't have.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Open {
    pub tasks: usize,
    /// The ends of streams and futures, and resources.
    pub handles: usize,
}

/// What the code of a session has.
pub(crate) struct Runtime {
    pub revision: Revision,
    pub steps: Vec<Arc<Step>>,
    pub pages: Vec<Arc<Page>>,
    /// The values of all globals, in the order in which they were made.
    pub cells: Vec<Val>,
    /// The size of the table.
    pub table: u64,
    pub values: BTreeMap<u32, Root>,
    pub channels: HashMap<String, (Import, u32)>,
    pub context: i32,
    pub last_set: i32,
    /// The streams, futures and resources that there were, with serial numbers.
    pub handles: HashMap<u32, (u64, Kind)>,
}

impl Runtime {
    /// The bytes of memory, in order.
    pub fn memory(&self) -> impl Iterator<Item = &[u8]> {
        self.pages.iter().map(|page| &*page.bytes)
    }
}

/// A session at some time, without what it had open outside of its memory. Many can be kept: they
/// share what is the same.
pub struct Image {
    pub(crate) runtime: Runtime,
    pub(crate) compiler: Checkpoint,
    open: Open,
}

impl Image {
    pub(crate) fn new(runtime: Runtime, compiler: Checkpoint, open: Open) -> Self {
        Self { runtime, compiler, open }
    }

    pub fn open(&self) -> Open {
        self.open
    }

    pub fn revision(&self) -> Revision {
        self.runtime.revision
    }

    /// About how many bytes this has for itself, besides memory. It grows with the session.
    pub fn size(&self) -> usize {
        let Runtime { steps, pages, cells, .. } = &self.runtime;
        let lists = size_of_val(&**steps) + size_of_val(&**pages) + size_of_val(&**cells);
        lists + self.compiler.size()
    }
}
