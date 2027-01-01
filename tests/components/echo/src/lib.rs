//! Returns what it is given, by way of ordinary Rust values.

use exports::demo::echo::echo::{Color, Guest, Index, Mixed, Point, Shape};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU32, Ordering};

wit_bindgen::generate!({ path: "../wit", world: "rust" });

struct Component;

export!(Component);

impl Guest for Component {
    fn nothing() {}
    fn same_text(value: String) -> String {
        value
    }
    fn same_small(value: i8) -> i8 {
        value
    }
    fn same_letter(value: char) -> char {
        value
    }
    fn same_single(value: f32) -> f32 {
        value
    }
    fn same_color(value: Color) -> Color {
        value
    }
    fn same_numbers(value: Vec<i64>) -> Vec<i64> {
        value
    }
    fn same_bytes(value: Vec<u8>) -> Vec<u8> {
        value
    }
    fn same_lists(value: Vec<Vec<String>>) -> Vec<Vec<String>> {
        value
    }
    fn same_point(value: Point) -> Point {
        value
    }
    fn same_mixed(value: Mixed) -> Mixed {
        value
    }
    fn same_points(value: Vec<Point>) -> Vec<Point> {
        value
    }
    fn same_shape(value: Shape) -> Shape {
        value
    }
    fn same_shapes(value: Vec<Shape>) -> Vec<Shape> {
        value
    }
    fn same_maybe(value: Option<Option<String>>) -> Option<Option<String>> {
        value
    }
    fn same_outcome(value: Result<Point, Color>) -> Result<Point, Color> {
        value
    }
    fn same_success(value: Result<String, ()>) -> Result<String, ()> {
        value
    }
    fn same_failure(value: Result<(), f64>) -> Result<(), f64> {
        value
    }
    fn same_plain(value: Result<(), ()>) -> Result<(), ()> {
        value
    }
    fn same_counts(value: BTreeMap<String, i64>) -> BTreeMap<String, i64> {
        value
    }
    fn same_flags(
        value: BTreeMap<bool, Option<BTreeMap<u64, Point>>>,
    ) -> BTreeMap<bool, Option<BTreeMap<u64, Point>>> {
        value
    }
    fn same_index(value: Index) -> Index {
        value
    }
    fn same_indexes(value: BTreeMap<i8, Index>) -> BTreeMap<i8, Index> {
        value
    }
    fn same_pair(value: (u8, Shape, bool)) -> (u8, Shape, bool) {
        value
    }
    fn same_all(a: Point, b: Mixed, c: Shape, d: Vec<Point>, e: u64) -> (Point, Mixed, Shape, Vec<Point>, u64) {
        (a, b, c, d, e)
    }
}

static CALLS: AtomicU32 = AtomicU32::new(0);

impl exports::demo::echo::trouble::Guest for Component {
    fn next() -> u32 {
        CALLS.fetch_add(1, Ordering::Relaxed) + 1
    }
    fn crash(message: String) -> String {
        panic!("{message}")
    }
    fn spin() {
        while CALLS.load(Ordering::Relaxed) != u32::MAX {
            std::hint::spin_loop();
        }
    }
}
