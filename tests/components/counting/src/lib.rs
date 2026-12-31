//! Uses counters that another component has.

use demo::counting::counters::{self, Counter};
use wit_bindgen::spawn_local;

wit_bindgen::generate!({ path: "wit", world: "user" });

struct Component;

export!(Component);

/// A number that comes after others had to wait for it.
fn soon(number: i64) -> wit_bindgen::FutureReader<i64> {
    let (writer, reader) = wit_future::new(|| 0);
    spawn_local(async move {
        wit_bindgen::yield_async().await;
        let _ = writer.write(number).await;
    });
    reader
}

impl Guest for Component {
    async fn run(number: u32) -> String {
        match number {
            0 => {
                let counter = Counter::new(1);
                counter.add(2);
                counter.add(3);
                counter.get().to_string()
            }
            1 => {
                let first = Counter::new(1);
                let second = first.copy();
                first.add(1);
                format!("{} {}", first.get(), second.get())
            }
            2 => {
                let counter = Counter::new(1);
                let sum = counter.wait(soon(5)).await;
                format!("{sum} {}", counter.get())
            }
            3 => match (Counter::parse("12"), Counter::parse("x")) {
                (Ok(counter), Err(error)) => format!("{} {error}", counter.get()),
                _ => "wrong".into(),
            },
            4 => {
                let second = Counter::new(2);
                let merged = Counter::merge(Counter::new(1), &second);
                format!("{} {}", merged.get(), second.get())
            }
            5 => match (Counter::later(soon(7)).await, Counter::later(soon(-1)).await) {
                (Some(counter), None) => counter.get().to_string(),
                _ => "wrong".into(),
            },
            6 => {
                let all: Vec<_> = (1..=4).map(Counter::new).collect();
                let sum = counters::sum(&all[1], &all[1]) + counters::sum(&all[0], &all[2]);
                let all: Vec<_> = counters::reverse(all).iter().map(Counter::get).collect();
                format!("{sum} {all:?} {}", counters::reverse(Vec::new()).len())
            }
            7 => {
                let (a, b) = counters::swap((Counter::new(1), Counter::new(2))).await;
                format!("{} {}", a.get(), b.get())
            }
            8 => format!("{} {}", counters::total(Some(Counter::new(8))), counters::total(None)),
            9 => {
                // The program has it after its handle is gone.
                counters::keep(Counter::new(9));
                let kept = counters::kept().map(|counter| counter.get());
                format!("{kept:?} {}", counters::kept().is_none())
            }
            10 => {
                let counter = Counter::new(1);
                let (a, b) = futures_join(counter.wait(soon(1)), counter.wait(soon(1))).await;
                format!("{} {}", a + b, counter.get())
            }
            _ => "no such case".into(),
        }
    }
}

/// Waits for both.
async fn futures_join<T>(a: impl Future<Output = T>, b: impl Future<Output = T>) -> (T, T) {
    let (mut a, mut b) = (std::pin::pin!(a), std::pin::pin!(b));
    let (mut first, mut second) = (None, None);
    std::future::poll_fn(|context| {
        for (future, result) in
            [(a.as_mut() as std::pin::Pin<&mut dyn Future<Output = T>>, &mut first), (b.as_mut(), &mut second)]
        {
            if result.is_none()
                && let std::task::Poll::Ready(value) = future.poll(context)
            {
                *result = Some(value);
            }
        }
        match first.is_some() && second.is_some() {
            true => std::task::Poll::Ready(()),
            false => std::task::Poll::Pending,
        }
    })
    .await;
    (first.unwrap(), second.unwrap())
}
