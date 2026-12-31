//! Writes what the compiler knows as bytes, so that it can be read instead of being worked out
//! again.
//!
//! Much of it is shared: types consist of types, and functions that were inferred together have
//! the same source. [`shared`] writes such a part once and refers to it from then on, so what
//! is read shares as much as what was written, or more.

use crate::infer::Input;
use crate::ir::Code;
use crate::types::{Named, Type};
use abel_syntax::Form;
use std::cell::RefCell;
use std::collections::HashMap;
use std::hash::Hash;
use std::sync::Arc;

/// The shared parts of one kind that were written or read so far, in the order in which they
/// were completed.
pub(crate) struct Pool<K, T: ?Sized> {
    known: HashMap<K, u32>,
    all: Vec<Arc<T>>,
}

impl<K, T: ?Sized> Default for Pool<K, T> {
    fn default() -> Self {
        Self { known: HashMap::new(), all: Vec::new() }
    }
}

/// Something that several others can refer to.
pub(crate) trait Shared: 'static {
    /// What parts have in common that are written as one.
    type Key: Hash + Eq + 'static;

    fn key(this: &Arc<Self>) -> Self::Key;
    fn pool<R>(action: impl FnOnce(&mut Pool<Self::Key, Self>) -> R) -> R;
}

/// Declares a pool for each kind. Parts are the same if they are at the same address, or if
/// what a function takes from them is.
macro_rules! pools {
    ($($ty:ty: $key:ty = $of:expr;)*) => {
        $(
            impl Shared for $ty {
                type Key = $key;

                fn key(this: &Arc<Self>) -> $key {
                    let of: fn(&Arc<Self>) -> $key = $of;
                    of(this)
                }

                fn pool<R>(action: impl FnOnce(&mut Pool<$key, Self>) -> R) -> R {
                    thread_local! {
                        static POOL: RefCell<Pool<$key, $ty>> = RefCell::default();
                    }
                    POOL.with_borrow_mut(action)
                }
            }
        )*

        /// Forgets all parts. What is written or read next must not refer to earlier ones.
        fn clear() {
            $(<$ty>::pool(|pool| *pool = Pool::default());)*
        }
    };
}

fn address<T: ?Sized>(this: &Arc<T>) -> usize {
    Arc::as_ptr(this).cast::<()>() as usize
}

pools! {
    str: Arc<str> = Arc::clone;
    [Type]: Arc<[Type]> = Arc::clone;
    Named: (u32, String) = |named| (named.id.0, named.name.clone());
    Form: usize = address;
    Vec<Input>: usize = address;
    Code: usize = address;
}

/// Serializes an `Arc` whose content may have been written before.
pub(crate) mod shared {
    use super::*;
    use serde::de::{DeserializeOwned, Error};
    use serde::ser::SerializeTuple;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    pub fn serialize<T, S>(this: &Arc<T>, serializer: S) -> Result<S::Ok, S::Error>
    where
        T: Shared + Serialize + ?Sized,
        S: Serializer,
    {
        let key = T::key(this);
        let mut parts = serializer.serialize_tuple(2)?;
        match T::pool(|pool| pool.known.get(&key).copied()) {
            Some(number) => {
                parts.serialize_element(&(number + 1))?;
                parts.serialize_element(&())?;
            }
            None => {
                parts.serialize_element(&0_u32)?;
                parts.serialize_element(&**this)?;
                T::pool(|pool| {
                    pool.all.push(this.clone());
                    pool.known.insert(key, pool.all.len() as u32 - 1);
                });
            }
        }
        parts.end()
    }

    /// The content of a part that is read, before it is shared.
    struct Part<T: ?Sized>(Arc<T>);

    impl<'de, T: Shared + ?Sized> Deserialize<'de> for Part<T>
    where
        T: Content,
    {
        fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
            struct Visitor<T: ?Sized>(std::marker::PhantomData<T>);

            impl<'de, T: Shared + Content + ?Sized> serde::de::Visitor<'de> for Visitor<T> {
                type Value = Arc<T>;

                fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                    f.write_str("a shared part")
                }

                fn visit_seq<A: serde::de::SeqAccess<'de>>(
                    self,
                    mut parts: A,
                ) -> Result<Arc<T>, A::Error> {
                    let missing = || A::Error::custom("a part is missing");
                    let number: u32 = parts.next_element()?.ok_or_else(missing)?;
                    if let Some(index) = number.checked_sub(1) {
                        parts.next_element::<()>()?;
                        let known = T::pool(|pool| pool.all.get(index as usize).cloned());
                        return known.ok_or_else(missing);
                    }
                    let content: T::Owned = parts.next_element()?.ok_or_else(missing)?;
                    let part = T::share(content);
                    T::pool(|pool| pool.all.push(part.clone()));
                    Ok(part)
                }
            }

            deserializer.deserialize_tuple(2, Visitor(std::marker::PhantomData)).map(Self)
        }
    }

    /// How the content of a part is read.
    pub trait Content {
        type Owned: DeserializeOwned;

        fn share(content: Self::Owned) -> Arc<Self>;
    }

    impl Content for str {
        type Owned = String;

        fn share(content: String) -> Arc<str> {
            content.into()
        }
    }

    impl<T: DeserializeOwned> Content for [T] {
        type Owned = Vec<T>;

        fn share(content: Vec<T>) -> Arc<[T]> {
            content.into()
        }
    }

    impl<T: DeserializeOwned> Content for T {
        type Owned = T;

        fn share(content: T) -> Arc<T> {
            content.into()
        }
    }

    pub fn deserialize<'de, T, D>(deserializer: D) -> Result<Arc<T>, D::Error>
    where
        T: Shared + Content + ?Sized,
        D: Deserializer<'de>,
    {
        Part::deserialize(deserializer).map(|part| part.0)
    }
}

/// Writes a value.
pub fn write(value: &impl serde::Serialize) -> Vec<u8> {
    clear();
    let bytes = postcard::to_allocvec(value).expect("it can be written");
    clear();
    bytes
}

/// Reads a value that `write` wrote, or returns nothing if it wasn't.
pub fn read<T: serde::de::DeserializeOwned>(bytes: &[u8]) -> Option<T> {
    clear();
    let value = postcard::from_bytes(bytes).ok();
    clear();
    value
}
