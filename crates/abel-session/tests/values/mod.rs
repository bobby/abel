//! Random values of any type that components can pass to each other.

use wasmtime::component::Val;
use wasmtime::component::types::Type;

/// Random numbers (xorshift), so that failures can be repeated.
pub struct Generator(pub u64);

impl Generator {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn text(&mut self) -> String {
        let length = [0, 1, 3, 20, 300][self.below(5)];
        let mut character = || ['a', '"', '\\', '\n', 'é', '→', '😀', '\0'][self.below(8)];
        (0..length).map(|_| character()).collect()
    }

    pub fn value(&mut self, ty: &Type) -> Val {
        // Often the limits of a type.
        let bits = match self.below(4) {
            0 => 0,
            1 => u64::MAX,
            2 => 1 << 63 | 1 << 31 | 1 << 15 | 1 << 7,
            _ => self.next(),
        };
        match ty {
            Type::Bool => Val::Bool(bits & 1 == 1),
            Type::S8 => Val::S8(bits as i8),
            Type::U8 => Val::U8(bits as u8),
            Type::S16 => Val::S16(bits as i16),
            Type::U16 => Val::U16(bits as u16),
            Type::S32 => Val::S32(bits as i32),
            Type::U32 => Val::U32(bits as u32),
            Type::S64 => Val::S64(bits as i64),
            Type::U64 => Val::U64(bits),
            Type::Float32 => Val::Float32(bits as i32 as f32 / 8.0),
            Type::Float64 => Val::Float64(bits as i64 as f64 / 8.0),
            Type::Char => Val::Char(self.text().chars().next().unwrap_or(char::MAX)),
            Type::String => Val::String(self.text()),
            Type::List(list) => {
                let length = [0, 1, 2, 9][self.below(4)];
                Val::List((0..length).map(|_| self.value(&list.ty())).collect())
            }
            Type::Map(map) => {
                // Enough for a tree with some levels, if that isn't too much data.
                let is_small = !matches!(
                    map.value(),
                    Type::List(_) | Type::Map(_) | Type::Record(_) | Type::Tuple(_)
                );
                let length = [0, 1, 2, 9, if is_small { 70 } else { 3 }][self.below(5)];
                let mut entries: Vec<(Val, Val)> = Vec::new();
                for _ in 0..length {
                    let key = self.value(&map.key());
                    if entries.iter().all(|(known, _)| *known != key) {
                        entries.push((key, self.value(&map.value())));
                    }
                }
                Val::Map(entries)
            }
            Type::Record(record) => {
                let field = record.fields().map(|f| (f.name.to_owned(), self.value(&f.ty)));
                Val::Record(field.collect())
            }
            Type::Tuple(tuple) => Val::Tuple(tuple.types().map(|ty| self.value(&ty)).collect()),
            Type::Variant(variant) => {
                let case = variant.cases().nth(self.below(variant.cases().len())).unwrap();
                Val::Variant(case.name.to_owned(), self.payload(case.ty))
            }
            Type::Enum(all) => {
                Val::Enum(all.names().nth(self.below(all.names().len())).unwrap().to_owned())
            }
            Type::Flags(all) => {
                let set = all.names().filter(|_| self.below(2) == 0);
                Val::Flags(set.map(str::to_owned).collect::<Vec<_>>())
            }
            Type::Option(option) => {
                let some = self.below(3) > 0;
                Val::Option(some.then(|| Box::new(self.value(&option.ty()))))
            }
            Type::Result(result) => Val::Result(match self.below(2) {
                0 => Ok(self.payload(result.ok())),
                _ => Err(self.payload(result.err())),
            }),
            _ => panic!("unexpected type {ty:?}"),
        }
    }

    fn payload(&mut self, ty: Option<Type>) -> Option<Box<Val>> {
        ty.map(|ty| Box::new(self.value(&ty)))
    }
}

/// The same value with the entries of each map in one order, since Abel's maps have none.
pub fn sorted(value: &Val) -> Val {
    let all = |values: &[Val]| values.iter().map(sorted).collect();
    let payload = |value: &Option<Box<Val>>| value.as_ref().map(|value| Box::new(sorted(value)));
    match value {
        Val::Map(entries) => {
            let mut entries: Vec<_> =
                entries.iter().map(|(key, value)| (key.clone(), sorted(value))).collect();
            entries.sort_by_cached_key(|(key, _)| format!("{key:?}"));
            Val::Map(entries)
        }
        Val::List(items) => Val::List(all(items)),
        Val::Tuple(parts) => Val::Tuple(all(parts)),
        Val::Record(fields) => {
            Val::Record(fields.iter().map(|(name, value)| (name.clone(), sorted(value))).collect())
        }
        Val::Variant(name, value) => Val::Variant(name.clone(), payload(value)),
        Val::Option(value) => Val::Option(payload(value)),
        Val::Result(Ok(value)) => Val::Result(Ok(payload(value))),
        Val::Result(Err(value)) => Val::Result(Err(payload(value))),
        _ => value.clone(),
    }
}
