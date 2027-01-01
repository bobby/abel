//! Keeps items in memory, for as long as its instance lives.

use exports::demo::store::items::{Guest, Item};
use std::collections::BTreeMap;
use std::sync::Mutex;

wit_bindgen::generate!({ path: "../wit", world: "store" });

struct Store;

export!(Store);

struct Items {
    /// The value and the version of each key.
    all: BTreeMap<String, (String, u64)>,
    last: u64,
}

static ITEMS: Mutex<Items> = Mutex::new(Items { all: BTreeMap::new(), last: 0 });

impl Items {
    /// Fails if this isn't the version that is there, where 0 means that there is none.
    fn check(&self, key: &str, version: u64) -> Result<(), u64> {
        let current = self.all.get(key).map_or(0, |(_, version)| *version);
        if current == version { Ok(()) } else { Err(current) }
    }
}

fn item((key, (value, version)): (&String, &(String, u64))) -> Item {
    Item { key: key.clone(), value: value.clone(), version: *version }
}

impl Guest for Store {
    async fn get(key: String) -> Option<Item> {
        ITEMS.lock().unwrap().all.get_key_value(&key).map(item)
    }

    async fn list_all() -> Vec<Item> {
        ITEMS.lock().unwrap().all.iter().map(item).collect()
    }

    async fn put(key: String, value: String, replaces: u64) -> Result<u64, u64> {
        let mut items = ITEMS.lock().unwrap();
        items.check(&key, replaces)?;
        items.last += 1;
        let version = items.last;
        items.all.insert(key, (value, version));
        Ok(version)
    }

    async fn delete(key: String, version: u64) -> Result<(), u64> {
        let mut items = ITEMS.lock().unwrap();
        items.check(&key, version)?;
        items.all.remove(&key);
        Ok(())
    }
}
