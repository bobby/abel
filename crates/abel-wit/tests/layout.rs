//! Compares how Abel lays out values with the canonical ABI, as `wit-parser` has it.

use abel_compiler::layout::Layouts;
use abel_compiler::{Compiler, NoLoader, NoWit};
use std::fmt::Write;
use wit_parser::abi::{FlatTypes, WasmType};
use wit_parser::{Resolve, SizeAlign, Type, TypeDefKind};

/// A small generator (xorshift), so that failures can be repeated.
struct Random(u64);

impl Random {
    fn below(&mut self, limit: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 32) % limit as u64) as usize
    }

    /// A type as Abel and as WIT write it. `known` is how many types are defined.
    fn ty(&mut self, known: usize, depth: usize) -> (String, String) {
        const PRIMS: [&str; 13] = [
            "s8", "s16", "s32", "s64", "u8", "u16", "u32", "u64", "f32", "f64", "char", "bool",
            "string",
        ];
        match self.below(if depth == 0 { 14 } else { 20 }) {
            n @ 0..13 => (PRIMS[n].into(), PRIMS[n].into()),
            13 | 14 if known > 0 => {
                let index = self.below(known);
                (format!("T{index}"), format!("t{index}"))
            }
            13 | 14 => ("u16".into(), "u16".into()),
            15 => {
                let (abel, wit) = self.ty(known, depth - 1);
                (format!("(Array {abel})"), format!("list<{wit}>"))
            }
            16 | 17 => {
                let (abel, wit) = self.ty(known, depth - 1);
                (format!("(Option {abel})"), format!("option<{wit}>"))
            }
            18 => {
                let [(a, b), (c, d)] = [0; 2].map(|_| self.ty(known, depth - 1));
                (format!("(Result {a} {c})"), format!("result<{b}, {d}>"))
            }
            _ => {
                let count = self.below(3) + 1;
                let (a, b): (Vec<_>, Vec<_>) =
                    (0..count).map(|_| self.ty(known, depth - 1)).unzip();
                (format!("(Tuple {})", a.join(" ")), format!("tuple<{}>", b.join(", ")))
            }
        }
    }
}

#[test]
fn layouts_match_the_canonical_abi() {
    let mut random = Random(0x9e37_79b9_7f4a_7c15);
    let mut checked = 0;
    for _ in 0..40 {
        let (mut abel, mut wit) = (String::new(), "package a:b;\ninterface i {\n".to_owned());
        for index in 0..12 {
            let count = random.below(6) + 1;
            let is_record = random.below(2) == 0;
            write!(abel, "({} T{index} ", if is_record { "defrecord" } else { "defvariant" })
                .unwrap();
            write!(wit, "{} t{index} {{ ", if is_record { "record" } else { "variant" }).unwrap();
            abel.push_str(if is_record { "[" } else { "" });
            for i in 0..count {
                let (a, b) = random.ty(index, 2);
                if is_record {
                    write!(abel, "^{a} f{i} ").unwrap();
                    write!(wit, "f{i}: {b}, ").unwrap();
                } else {
                    match random.below(4) {
                        0 => {
                            write!(abel, "(c{index}-{i}) ").unwrap();
                            write!(wit, "c{i}, ").unwrap();
                        }
                        // Several fields are laid out as a tuple.
                        1 => {
                            let (c, d) = random.ty(index, 1);
                            write!(abel, "(c{index}-{i} [^{a} x ^{c} y]) ").unwrap();
                            write!(wit, "c{i}(tuple<{b}, {d}>), ").unwrap();
                        }
                        _ => {
                            write!(abel, "(c{index}-{i} [^{a} x]) ").unwrap();
                            write!(wit, "c{i}({b}), ").unwrap();
                        }
                    }
                }
            }
            abel.push_str(if is_record { "])\n" } else { ")\n" });
            wit.push_str("}\n");
        }
        wit.push_str("}\nworld w { import i; }\n");

        let mut resolve = Resolve::default();
        resolve.push_source("a.wit", &wit).unwrap_or_else(|e| panic!("{e:?}\n{wit}"));
        let mut sizes = SizeAlign::default();
        sizes.fill(&resolve);
        let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(NoWit));
        if let Err(errors) = compiler.load_file("types", &abel) {
            // Some are larger than Abel allows.
            assert!(errors.iter().all(|e| e.message.contains("too many values")), "{errors:?}");
            continue;
        }
        let state = compiler.state();
        let layouts = Layouts::new(state);
        for (id, def) in state.defs().filter(|(id, _)| !state.is_library(*id)) {
            let ty = state.type_of_def(id);
            let (wit_id, wit_def) = (resolve.types.iter())
                .find(|(_, t)| t.name.as_deref() == Some(&def.name.to_lowercase()))
                .unwrap();
            let wit_type = Type::Id(wit_id);
            let size = sizes.size(&wit_type).size_wasm32() as u32;
            let align = sizes.align(&wit_type).align_wasm32() as u32;
            assert_eq!(layouts.size_align(&ty), (size, align), "{}\n{abel}", def.name);
            if let TypeDefKind::Record(record) = &wit_def.kind {
                let offsets = sizes.field_offsets(record.fields.iter().map(|f| &f.ty));
                let offsets: Vec<_> =
                    offsets.iter().map(|(offset, _)| offset.size_wasm32() as u32).collect();
                let cases = layouts.cases(&ty).unwrap();
                assert_eq!(layouts.offsets(&cases, 0), offsets, "{}\n{abel}", def.name);
            }
            let mut flat = vec![WasmType::I32; 1000];
            let mut flat = FlatTypes::new(&mut flat);
            assert!(resolve.push_flat(&wit_type, &mut flat));
            let expected: Vec<_> = (flat.to_vec().iter())
                .map(|ty| match ty {
                    WasmType::I64 | WasmType::PointerOrI64 => "I64",
                    WasmType::F32 => "F32",
                    WasmType::F64 => "F64",
                    _ => "I32",
                })
                .collect();
            let found: Vec<_> =
                layouts.flat(&ty).iter().map(|ty| format!("{ty:?}").to_uppercase()).collect();
            assert_eq!(found, expected, "{}\n{abel}", def.name);
            checked += 1;
        }
    }
    assert!(checked > 200, "only {checked} types were small enough");
}
