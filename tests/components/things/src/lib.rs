//! Items that are counted, so that tests can see which are left.

use exports::demo::things::things::{
    Guest, GuestItem, Item, ItemBorrow, Labelled, Maybe,
};
use std::cell::RefCell;
use std::sync::atomic::{AtomicU32, Ordering};
use wit_bindgen::{FutureReader, StreamReader, spawn_local, yield_async};

wit_bindgen::generate!({ path: "wit", world: "rust" });

struct Component;

export!(Component);

static COUNT: AtomicU32 = AtomicU32::new(0);

struct Named(RefCell<String>);

impl Named {
    fn text(&self) -> String {
        self.0.borrow().clone()
    }
}

impl Drop for Named {
    fn drop(&mut self) {
        COUNT.fetch_sub(1, Ordering::SeqCst);
    }
}

fn item(name: String) -> Item {
    Item::new(Named::new(name))
}

fn text(item: &Item) -> String {
    item.get::<Named>().text()
}

fn text_of(item: &ItemBorrow) -> String {
    item.get::<Named>().text()
}

impl GuestItem for Named {
    fn new(name: String) -> Self {
        COUNT.fetch_add(1, Ordering::SeqCst);
        Self(RefCell::new(name))
    }
    fn name(&self) -> String {
        self.text()
    }
    fn rename(&self, name: String) {
        self.0.replace(name);
    }
    fn join(a: ItemBorrow<'_>, b: Item) -> Item {
        item(text_of(&a) + &text(&b))
    }
    fn split(&self) -> Result<(Item, Item), String> {
        let name = self.text();
        if name.is_empty() {
            return Err("nothing to split".into());
        }
        let (a, b) = name.split_at(name.len() / 2);
        Ok((item(a.into()), item(b.into())))
    }
    async fn wait(&self, other: ItemBorrow<'_>) -> String {
        yield_async().await;
        self.text() + &text_of(&other)
    }
    async fn make_later(name: String) -> Item {
        yield_async().await;
        item(name)
    }
}

impl Guest for Component {
    type Item = Named;

    fn count() -> u32 {
        COUNT.load(Ordering::SeqCst)
    }
    fn label(label: String, item: Option<Item>) -> Maybe {
        match item {
            Some(item) if label.is_empty() => Maybe::One(item),
            Some(item) => Maybe::Text(label + &text(&item)),
            None => Maybe::Nothing,
        }
    }
    fn add_label(item: Item) -> Labelled {
        Labelled { label: format!("the {}", text(&item)), item }
    }
    fn many(
        a: String,
        b: ItemBorrow<'_>,
        c: String,
        d: Labelled,
        e: String,
        f: String,
        g: String,
        h: ItemBorrow<'_>,
    ) -> String {
        [a, text_of(&b), c, d.label, text(&d.item), e, f, g, text_of(&h)].join(" ")
    }
    async fn many_later(a: String, b: ItemBorrow<'_>, c: Labelled, d: u64) -> String {
        yield_async().await;
        format!("{a} {} {} {} {d}", text_of(&b), c.label, text(&c.item))
    }
    async fn consume(item: Item) -> String {
        yield_async().await;
        text(&item)
    }
    async fn promise(name: String) -> FutureReader<Result<Option<Item>, String>> {
        let (writer, reader) = wit_future::new(|| Ok(None));
        spawn_local(async move {
            yield_async().await;
            let value = match name.is_empty() {
                true => Err("no name".into()),
                false => Ok(Some(item(name))),
            };
            let _ = writer.write(value).await;
        });
        reader
    }
    async fn receive(reader: FutureReader<Result<Option<Item>, String>>) -> String {
        match reader.await {
            Ok(Some(item)) => text(&item),
            Ok(None) => "nothing".into(),
            Err(error) => error,
        }
    }
    fn ignore(_: FutureReader<Result<Option<Item>, String>>) {}
    async fn sent(item: Item) -> (Item, FutureReader<Result<(), String>>) {
        let (writer, reader) = wit_future::new(|| Ok(()));
        let name = text(&item);
        spawn_local(async move {
            let _ = writer.write(if name.is_empty() { Err("empty".into()) } else { Ok(()) }).await;
        });
        (item, reader)
    }
    fn hold(on: bool) {
        if on { wit_bindgen::backpressure_inc() } else { wit_bindgen::backpressure_dec() }
    }
    fn fail(_: ItemBorrow<'_>) {
        panic!("as asked");
    }
}

impl exports::demo::things::many::Guest for Component {
    fn make(names: Vec<String>) -> Vec<Item> {
        names.into_iter().map(item).collect()
    }
    fn names(items: Vec<Item>) -> Vec<String> {
        items.iter().map(text).collect()
    }
    fn noted(names: Vec<String>) -> Vec<(Item, Option<String>)> {
        let note = |(i, name)| (item(name), (i % 2 == 0).then(|| format!("note {i}")));
        names.into_iter().enumerate().map(note).collect()
    }
    async fn notes(items: Vec<(Item, Option<String>)>) -> Vec<Result<Item, String>> {
        yield_async().await;
        let result = |(item, note): (Item, Option<_>)| note.is_some().then_some(item).ok_or("none".into());
        items.into_iter().map(result).collect()
    }
    async fn each(names: Vec<String>) -> StreamReader<Item> {
        let (mut writer, reader) = wit_stream::new();
        spawn_local(async move {
            yield_async().await;
            writer.write_all(names.into_iter().map(item).collect()).await;
        });
        reader
    }
    async fn take(mut items: StreamReader<Item>, max: u32) -> Vec<String> {
        let mut names = Vec::new();
        while names.len() < max as usize
            && let Some(item) = items.next().await
        {
            names.push(text(&item));
        }
        names
    }
}
