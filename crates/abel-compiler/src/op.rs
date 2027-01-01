use crate::DefId;
use crate::types::{Collections, Mask, Prim};
use serde::{Deserialize, Serialize};

/// Operations that compile to WebAssembly instructions. Operands are evaluated in
/// order, and all of them have one type unless noted.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Op {
    Add,
    Sub,
    Mul,
    /// Division of decimal numbers.
    Div,
    /// Integer division, rounding toward zero.
    Quot,
    /// Remainder with the sign of the dividend.
    Rem,
    /// Remainder with the sign of the divisor.
    Mod,
    Neg,
    Abs,
    Min,
    Max,
    WrappingAdd,
    WrappingSub,
    WrappingMul,
    AddOverflows,
    SubOverflows,
    MulOverflows,
    Eq,
    /// Equality of numbers by value, which lowering replaces by `Eq`.
    SameNumber,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    BitAnd,
    BitOr,
    BitXor,
    BitNot,
    /// Shifts take an amount of any integer type.
    Shl,
    Shr,
    Sqrt,
    Floor,
    Ceil,
    Trunc,
    /// Conversion that traps if the value doesn't fit.
    Convert(Prim),
    /// Integer conversion that keeps the low bits.
    Wrap(Prim),
    /// These return an `Option`, which is `none` on overflow.
    CheckedAdd,
    CheckedSub,
    CheckedMul,
    /// Joins the texts of any number of values. Lowering leaves only strings.
    Str,
    ByteCount,
    /// The same memory seen as an array of bytes.
    StringBytes,
    StringChars,
    /// `none` if the bytes aren't UTF-8.
    BytesString,
    CharsString,
    Substring,
    /// These work on every type of collection that has them. Lowering replaces them by
    /// operations on arrays and calls of the library.
    Count,
    /// Traps if the index is out of range.
    Nth,
    /// `none` if there is nothing at the key.
    Get,
    Contains,
    Conj,
    Assoc,
    Concat,
    Slice,
    /// Removes the last item. Traps if there is none.
    Pop,
    /// The same collection without its items.
    Empty,
    /// The items as arrays, one after another.
    Chunks,
    /// Returns the first operand, or traps unless it is an index below the second.
    CheckIndex,
    /// Returns the first operand, or traps unless it is at most the second, and that is at
    /// most the third.
    CheckRange,
    /// Traps if the operand, which it returns, is zero.
    CheckItems,
    /// The same for an argument that can't be zero.
    CheckArgument,
    /// A number that is the same for equal values.
    Hash,
    /// Equality of keys. Unlike `=`, it holds for a value and itself if that has a NaN.
    SameKey,
    /// The requirement that values can be made from text. No code uses it.
    Readable,
    /// How many bits are set.
    BitCount,
    /// The bits of a floating-point number as an integer of its size, and back.
    FloatBits(Prim),
    BitsFloat(Prim),
    /// The nodes of a set as those of its items, which are laid out the same.
    SetNodes,
    ArrayCount,
    /// Traps if the index is out of range.
    ArrayNth,
    /// `none` if the index is out of range.
    ArrayGet,
    ArrayConj,
    ArrayAssoc,
    ArrayConcat,
    ArraySlice,
    ArrayPop,
    /// Moves the items from an index on to make room for another.
    ArrayInsert,
    ArrayRemove,
    /// Moves an item out, leaving another in its place.
    ArrayTake,
    /// Makes an atom. Lowering replaces it by constructors.
    Atom,
    /// The value of an atom. This and the others trap while the value is taken out.
    AtomGet,
    /// Moves the value out of an atom.
    AtomTake,
    /// Puts a value back in an atom that it was taken out of, and returns it.
    AtomPut,
    /// Replaces the value even if it was taken out, and returns the new one.
    AtomReset,
    /// Replaces the value if it is identical to the second operand.
    AtomCompare,
    /// A weak reference to an atom.
    Weak,
    /// The atom of such a reference, unless it is gone.
    WeakTarget,
    /// Traps if the operand is false.
    Assert,
    /// Traps for a reason that the library finds.
    Fail(Unable),
    /// Starts a task that calls a function. Like the next ones, it needs a task that runs.
    /// They name tasks by number, which `runtime.wat` calls fibers.
    TaskStart,
    TaskCurrent,
    /// Continues a task that waits in `TaskWait`.
    TaskWake,
    TaskStop,
    /// Starts one that belongs to the call of the export, whatever scope is open.
    TaskStartRoot,
    /// Whether the current task was started, maybe through others, by one.
    TaskWithin,
    ScopeOpen,
    ScopeClose,
    /// Waits until another task wakes this one.
    TaskWait,
    /// The same if the function that it is given, and doesn't call, may suspend. Otherwise
    /// this traps, since no other task can run.
    TaskWaitFor,
    /// What standard input and output need.
    Standard(Standard),
    /// Whether a function that it is given, and doesn't call, may suspend.
    MayWait,
    /// A number that is another one after a session has recovered from a trap.
    Recoveries,
    /// Calls a function, and then another one, even if the first is cancelled.
    Finally,
    /// Makes a function value that nothing calls. When its last reference is dropped, that
    /// calls the function that this is given.
    OnDrop,
    /// How many items like those of an array fit in some bytes, if there is no limit to those
    /// that take none.
    ArrayFits,
    /// An array without items, like those of another one, that has room for some.
    ArrayRoom,
    /// Such an array once something has put items there.
    ArrayFilled,
    /// Operations of the canonical ABI on the streams of a component, or on its futures if
    /// the second operand is true. The first operand, an array, tells the type of the items.
    /// Reads fill it and writes read it.
    ChannelNew,
    ChannelRead,
    ChannelWrite,
    ChannelCancelRead,
    ChannelCancelWrite,
    ChannelDropReader,
    ChannelDropWriter,
    /// The array to write from: the same, or for items with resources or maps, one with what
    /// these are for other components.
    ChannelLend,
    /// Forgets the resources in the first items of an array, which others have now.
    ChannelGiven,
    /// Drops what `ChannelLend` made for other components to read: lists in place of maps.
    ChannelReturned,
    /// Like `ArrayFilled`, and takes over the resources whose numbers were put there.
    ChannelTaken,
    /// Asks for the result of such an operation, which is then put into an array after the
    /// task that waits for it.
    WaitableWatch,
    WaitableForget,
    /// Changes what is called instead of an import, given the value that holds it, and
    /// returns what was before.
    Replace(DefId),
    /// Where the current task keeps what `binding` has bound. This and the next ones are for
    /// `library/task.abel`.
    BoundPlace,
    /// What is there, if anything is bound.
    Bound,
    /// Puts something else there, and returns what was before.
    BoundSwap,
    /// The function with another result, which is only called once it has the right one again.
    BoundHide,
    BoundShow,
    /// The number of a definition that `binding` binds. It depends on the definition's type.
    BoundKey(DefId),
    /// Whether the program can bind a definition, or any if there is none. `lower` decides it.
    Binds(Option<DefId>),
}

/// Why the library can't go on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Unable {
    /// `join` of a task that was cancelled.
    Cancelled,
    /// A task that waits for itself.
    JoinsItself,
    /// The initializer of a lazy value needs that value.
    NeedsItself,
    /// Two tasks that use the same end of a stream.
    Busy,
    /// A promise that is gone without its value.
    Undelivered,
    /// A limit of `pmap` that allows no call.
    Limit,
    /// A resource that others use as well was given to another component.
    Given,
    /// Something that needs a task to go on after the function is done.
    NoTask,
}

/// Operations on the standard streams of WASI. Streams are given by their numbers, and what
/// happened to them as in the canonical ABI.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Standard {
    /// Opens standard error if its operand is true, and otherwise standard output.
    OpenOutput,
    Write,
    CloseOutput,
    OpenInput,
    /// Reads into an array that has room for a number of bytes.
    Read,
    CancelRead,
    /// Waits for a write or read, while no other task goes on.
    Wait,
    /// What has happened to a write, or all bits if nothing has yet.
    Poll,
    /// Whether the current export can wait.
    CanWait,
    /// Ends what the prompt evaluates, which then shows some text.
    Stop,
}

impl Standard {
    /// The function of the runtime that does it. A session has its own.
    pub fn name(self) -> &'static str {
        match self {
            Standard::OpenOutput => "output_open",
            Standard::Write => "output_write",
            Standard::CloseOutput => "output_close",
            Standard::OpenInput => "input_open",
            Standard::Read => "input_read",
            Standard::CancelRead => "input_cancel",
            Standard::Wait => "wait_here",
            Standard::Poll => "poll_here",
            Standard::CanWait => "can_wait_here",
            Standard::Stop => "stop_here",
        }
    }
}

/// The type of an operand or result, for operations on values with parts.
#[derive(Clone, Copy, Debug)]
pub enum Scheme {
    /// Whatever type the others have.
    Any,
    /// Any integer type, the same everywhere.
    Integer,
    Prim(Prim),
    String,
    Array(&'static Scheme),
    Option(&'static Scheme),
    Atom(&'static Scheme),
    Weak(&'static Scheme),
    Pair(&'static Scheme, &'static Scheme),
    /// A function without parameters that may suspend, that can't, or either.
    Thunk(&'static Scheme, Option<bool>),
    /// A type of the library that is applied to one type.
    Library(&'static str, &'static Scheme),
    /// One of these collections, the same everywhere, and its parts.
    Collection(Collections),
    Key,
    Value,
    Item,
}

/// What a constructor makes.
#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub enum Maker {
    /// A record, or a case of a variant.
    Case(DefId, usize),
    None,
    Some,
    Ok,
    Err,
    Tuple,
}

/// How a built-in name applies its operation.
#[derive(Clone, Copy, Debug)]
pub enum Builtin {
    /// Exactly the operation's own arity.
    Exact(Op, usize),
    /// Two or more operands, combined from the left.
    Fold(Op),
    /// Two or more operands, comparing each with the next.
    Chain(Op),
    /// `-`: negation or subtraction.
    Minus,
    /// The operation with a constant second operand.
    With(Op, i128),
    /// Comparison with zero.
    Zero(Op),
    Not,
    /// Any number of values.
    Str,
    /// Prints any number of values: the function of the library that takes their text, and how
    /// that is made.
    Print(&'static str, Printed),
    Array,
    /// Replaces fields of a record or an item of a collection.
    Assoc,
    /// Finds a part of a collection, possibly with a value for when there is none.
    Get,
    Swap,
    /// Traps if a condition is false. A message can follow it.
    Assert,
    /// Makes a value whose implementation of a protocol is found at run time.
    Dyn,
    /// Replaces imports while its body is evaluated.
    WithRedefs,
    /// Gives dynamic definitions other values while its body is evaluated.
    Binding,
    /// Checks that its body can't suspend.
    Atomic,
    /// Starts a task.
    Spawn,
    /// Cancels the tasks that its body leaves.
    WithScope,
    /// Evaluates several expressions at the same time.
    Par,
    Select,
    Make(Maker),
}

/// How printed values become text.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Printed {
    Text,
    /// As text that ends a line.
    Line,
    /// As source, which ends a line too.
    Source,
}

pub const BUILTINS: &[(&str, Builtin)] = {
    use Builtin::*;
    &[
        ("+", Fold(Op::Add)),
        ("-", Minus),
        ("*", Fold(Op::Mul)),
        ("/", Fold(Op::Div)),
        ("quot", Exact(Op::Quot, 2)),
        ("rem", Exact(Op::Rem, 2)),
        ("mod", Exact(Op::Mod, 2)),
        ("abs", Exact(Op::Abs, 1)),
        ("min", Fold(Op::Min)),
        ("max", Fold(Op::Max)),
        ("inc", With(Op::Add, 1)),
        ("dec", With(Op::Sub, 1)),
        ("wrapping-add", Exact(Op::WrappingAdd, 2)),
        ("wrapping-sub", Exact(Op::WrappingSub, 2)),
        ("wrapping-mul", Exact(Op::WrappingMul, 2)),
        ("add-overflows?", Exact(Op::AddOverflows, 2)),
        ("sub-overflows?", Exact(Op::SubOverflows, 2)),
        ("mul-overflows?", Exact(Op::MulOverflows, 2)),
        ("=", Chain(Op::Eq)),
        ("==", Chain(Op::SameNumber)),
        ("not=", Exact(Op::Ne, 2)),
        ("<", Chain(Op::Lt)),
        ("<=", Chain(Op::Le)),
        (">", Chain(Op::Gt)),
        (">=", Chain(Op::Ge)),
        ("zero?", Zero(Op::Eq)),
        ("pos?", Zero(Op::Gt)),
        ("neg?", Zero(Op::Lt)),
        ("not", Not),
        ("bit-and", Fold(Op::BitAnd)),
        ("bit-or", Fold(Op::BitOr)),
        ("bit-xor", Fold(Op::BitXor)),
        ("bit-not", Exact(Op::BitNot, 1)),
        ("bit-shift-left", Exact(Op::Shl, 2)),
        ("bit-shift-right", Exact(Op::Shr, 2)),
        ("sqrt", Exact(Op::Sqrt, 1)),
        ("floor", Exact(Op::Floor, 1)),
        ("ceil", Exact(Op::Ceil, 1)),
        ("trunc", Exact(Op::Trunc, 1)),
        ("s8", Exact(Op::Convert(Prim::S8), 1)),
        ("s16", Exact(Op::Convert(Prim::S16), 1)),
        ("s32", Exact(Op::Convert(Prim::S32), 1)),
        ("s64", Exact(Op::Convert(Prim::S64), 1)),
        ("u8", Exact(Op::Convert(Prim::U8), 1)),
        ("u16", Exact(Op::Convert(Prim::U16), 1)),
        ("u32", Exact(Op::Convert(Prim::U32), 1)),
        ("u64", Exact(Op::Convert(Prim::U64), 1)),
        ("f32", Exact(Op::Convert(Prim::F32), 1)),
        ("f64", Exact(Op::Convert(Prim::F64), 1)),
        ("char", Exact(Op::Convert(Prim::Char), 1)),
        ("wrapping-s8", Exact(Op::Wrap(Prim::S8), 1)),
        ("wrapping-s16", Exact(Op::Wrap(Prim::S16), 1)),
        ("wrapping-s32", Exact(Op::Wrap(Prim::S32), 1)),
        ("wrapping-s64", Exact(Op::Wrap(Prim::S64), 1)),
        ("wrapping-u8", Exact(Op::Wrap(Prim::U8), 1)),
        ("wrapping-u16", Exact(Op::Wrap(Prim::U16), 1)),
        ("wrapping-u32", Exact(Op::Wrap(Prim::U32), 1)),
        ("wrapping-u64", Exact(Op::Wrap(Prim::U64), 1)),
        ("checked-add", Exact(Op::CheckedAdd, 2)),
        ("checked-sub", Exact(Op::CheckedSub, 2)),
        ("checked-mul", Exact(Op::CheckedMul, 2)),
        ("some", Make(Maker::Some)),
        ("none", Make(Maker::None)),
        ("ok", Make(Maker::Ok)),
        ("err", Make(Maker::Err)),
        ("tuple", Make(Maker::Tuple)),
        ("str", Str),
        ("print", Print("write-out", Printed::Text)),
        ("println", Print("write-out", Printed::Line)),
        ("prn", Print("write-out", Printed::Source)),
        ("eprintln", Print("write-err", Printed::Line)),
        ("byte-count", Exact(Op::ByteCount, 1)),
        ("bytes", Exact(Op::StringBytes, 1)),
        ("chars", Exact(Op::StringChars, 1)),
        ("bytes->string", Exact(Op::BytesString, 1)),
        ("chars->string", Exact(Op::CharsString, 1)),
        ("subs", Exact(Op::Substring, 3)),
        ("array", Array),
        ("count", Exact(Op::Count, 1)),
        ("nth", Exact(Op::Nth, 2)),
        ("get", Get),
        ("contains?", Exact(Op::Contains, 2)),
        ("conj", Fold(Op::Conj)),
        ("assoc", Assoc),
        ("concat", Fold(Op::Concat)),
        ("slice", Exact(Op::Slice, 3)),
        ("pop", Exact(Op::Pop, 1)),
        ("empty", Exact(Op::Empty, 1)),
        ("hash", Exact(Op::Hash, 1)),
        ("atom", Exact(Op::Atom, 1)),
        ("deref", Exact(Op::AtomGet, 1)),
        ("reset!", Exact(Op::AtomReset, 2)),
        ("swap!", Swap),
        ("compare-and-set!", Exact(Op::AtomCompare, 3)),
        ("assert", Assert),
        ("dyn", Dyn),
        ("with-redefs", WithRedefs),
        ("binding", Binding),
        ("atomic", Atomic),
        ("spawn", Spawn),
        ("with-scope", WithScope),
        ("par", Par),
        ("select", Select),
    ]
};

/// Operations that only the library can name.
const INTERNAL: &[(&str, Builtin)] = &[
    ("chunks", Builtin::Exact(Op::Chunks, 1)),
    ("weak-reference", Builtin::Exact(Op::Weak, 1)),
    ("weak-target", Builtin::Exact(Op::WeakTarget, 1)),
    ("array-get", Builtin::Exact(Op::ArrayGet, 2)),
    ("array-count", Builtin::Exact(Op::ArrayCount, 1)),
    ("array-nth", Builtin::Exact(Op::ArrayNth, 2)),
    ("array-conj", Builtin::Exact(Op::ArrayConj, 2)),
    ("array-assoc", Builtin::Exact(Op::ArrayAssoc, 3)),
    ("array-concat", Builtin::Exact(Op::ArrayConcat, 2)),
    ("array-slice", Builtin::Exact(Op::ArraySlice, 3)),
    ("array-pop", Builtin::Exact(Op::ArrayPop, 1)),
    ("array-take", Builtin::Exact(Op::ArrayTake, 3)),
    ("array-insert", Builtin::Exact(Op::ArrayInsert, 3)),
    ("array-remove", Builtin::Exact(Op::ArrayRemove, 2)),
    ("check-items", Builtin::Exact(Op::CheckItems, 1)),
    ("check-index", Builtin::Exact(Op::CheckIndex, 2)),
    ("check-argument", Builtin::Exact(Op::CheckArgument, 1)),
    ("same-key?", Builtin::Exact(Op::SameKey, 2)),
    ("bit-count", Builtin::Exact(Op::BitCount, 1)),
    ("f32-bits", Builtin::Exact(Op::FloatBits(Prim::F32), 1)),
    ("f64-bits", Builtin::Exact(Op::FloatBits(Prim::F64), 1)),
    ("bits-f32", Builtin::Exact(Op::BitsFloat(Prim::F32), 1)),
    ("bits-f64", Builtin::Exact(Op::BitsFloat(Prim::F64), 1)),
    ("set-nodes", Builtin::Exact(Op::SetNodes, 1)),
    ("fail-cancelled", Builtin::Exact(Op::Fail(Unable::Cancelled), 0)),
    ("fail-joins-itself", Builtin::Exact(Op::Fail(Unable::JoinsItself), 0)),
    ("fail-needs-itself", Builtin::Exact(Op::Fail(Unable::NeedsItself), 0)),
    ("fail-busy", Builtin::Exact(Op::Fail(Unable::Busy), 0)),
    ("fail-undelivered", Builtin::Exact(Op::Fail(Unable::Undelivered), 0)),
    ("fail-limit", Builtin::Exact(Op::Fail(Unable::Limit), 0)),
    ("fail-no-task", Builtin::Exact(Op::Fail(Unable::NoTask), 0)),
    ("on-drop", Builtin::Exact(Op::OnDrop, 1)),
    ("array-fits", Builtin::Exact(Op::ArrayFits, 2)),
    ("array-room", Builtin::Exact(Op::ArrayRoom, 2)),
    ("array-filled", Builtin::Exact(Op::ArrayFilled, 2)),
    ("channel-lend", Builtin::Exact(Op::ChannelLend, 1)),
    ("channel-given", Builtin::Exact(Op::ChannelGiven, 2)),
    ("channel-returned", Builtin::Exact(Op::ChannelReturned, 2)),
    ("channel-taken", Builtin::Exact(Op::ChannelTaken, 2)),
    ("channel-new", Builtin::Exact(Op::ChannelNew, 2)),
    ("channel-read", Builtin::Exact(Op::ChannelRead, 4)),
    ("channel-write", Builtin::Exact(Op::ChannelWrite, 4)),
    ("channel-cancel-read", Builtin::Exact(Op::ChannelCancelRead, 3)),
    ("channel-cancel-write", Builtin::Exact(Op::ChannelCancelWrite, 3)),
    ("channel-drop-reader", Builtin::Exact(Op::ChannelDropReader, 3)),
    ("channel-drop-writer", Builtin::Exact(Op::ChannelDropWriter, 3)),
    ("waitable-watch", Builtin::Exact(Op::WaitableWatch, 2)),
    ("waitable-forget", Builtin::Exact(Op::WaitableForget, 1)),
    ("task-start-root", Builtin::Exact(Op::TaskStartRoot, 1)),
    ("task-start", Builtin::Exact(Op::TaskStart, 1)),
    ("task-current", Builtin::Exact(Op::TaskCurrent, 0)),
    ("task-wake", Builtin::Exact(Op::TaskWake, 1)),
    ("task-stop", Builtin::Exact(Op::TaskStop, 1)),
    ("task-within?", Builtin::Exact(Op::TaskWithin, 1)),
    ("task-wait", Builtin::Exact(Op::TaskWait, 0)),
    ("task-wait-for", Builtin::Exact(Op::TaskWaitFor, 1)),
    ("output-open", Builtin::Exact(Op::Standard(Standard::OpenOutput), 1)),
    ("output-write", Builtin::Exact(Op::Standard(Standard::Write), 2)),
    ("output-close", Builtin::Exact(Op::Standard(Standard::CloseOutput), 1)),
    ("input-open", Builtin::Exact(Op::Standard(Standard::OpenInput), 0)),
    ("input-read", Builtin::Exact(Op::Standard(Standard::Read), 3)),
    ("input-cancel", Builtin::Exact(Op::Standard(Standard::CancelRead), 1)),
    ("wait-here", Builtin::Exact(Op::Standard(Standard::Wait), 1)),
    ("poll-here", Builtin::Exact(Op::Standard(Standard::Poll), 1)),
    ("stop-with", Builtin::Exact(Op::Standard(Standard::Stop), 1)),
    ("can-wait-here?", Builtin::Exact(Op::Standard(Standard::CanWait), 0)),
    ("may-wait?", Builtin::Exact(Op::MayWait, 1)),
    ("recoveries", Builtin::Exact(Op::Recoveries, 0)),
    ("scope-open", Builtin::Exact(Op::ScopeOpen, 0)),
    ("scope-close", Builtin::Exact(Op::ScopeClose, 1)),
    ("finally", Builtin::Exact(Op::Finally, 2)),
    ("bound-place", Builtin::Exact(Op::BoundPlace, 0)),
    ("bound", Builtin::Exact(Op::Bound, 1)),
    ("bound-swap", Builtin::Exact(Op::BoundSwap, 2)),
    ("bound-hide", Builtin::Exact(Op::BoundHide, 1)),
    ("bound-show", Builtin::Exact(Op::BoundShow, 1)),
    ("binds?", Builtin::Exact(Op::Binds(None), 0)),
];

pub(crate) fn internal(name: &str) -> Option<Builtin> {
    INTERNAL.iter().find(|(n, _)| *n == name).map(|(_, b)| *b)
}

pub fn builtin(name: &str) -> Option<Builtin> {
    BUILTINS.iter().find(|(n, _)| *n == name).map(|(_, b)| *b)
}

impl Builtin {
    /// How many arguments it takes when used as a value.
    pub fn arity(self) -> Option<usize> {
        match self {
            Builtin::Exact(_, arity) => Some(arity),
            Builtin::Fold(_) | Builtin::Chain(_) | Builtin::Minus | Builtin::Str => Some(2),
            Builtin::With(..) | Builtin::Zero(_) | Builtin::Not | Builtin::Print(..) => Some(1),
            Builtin::Get => Some(2),
            Builtin::Array
            | Builtin::Assoc
            | Builtin::Swap
            | Builtin::Assert
            | Builtin::Dyn
            | Builtin::WithRedefs
            | Builtin::Binding
            | Builtin::Atomic
            | Builtin::Spawn
            | Builtin::WithScope
            | Builtin::Par
            | Builtin::Select
            | Builtin::Make(_) => None,
        }
    }
}

impl Op {
    /// Whether it compares any two values of one type.
    pub fn is_equality(self) -> bool {
        matches!(self, Op::Eq | Op::Ne | Op::SameNumber)
    }

    pub fn is_comparison(self) -> bool {
        self.is_equality() || matches!(self, Op::Lt | Op::Le | Op::Gt | Op::Ge)
    }

    /// Whether it waits, if what it is given may suspend.
    pub fn waits(self) -> bool {
        matches!(self, Op::TaskWait | Op::TaskWaitFor | Op::MayWait | Op::Finally)
    }

    /// The function of the runtime that does it, for operations on tasks.
    pub fn of_tasks(self) -> Option<&'static str> {
        Some(match self {
            Op::TaskStart => "fiber_spawn",
            Op::TaskStartRoot => "fiber_spawn_root",
            Op::WaitableForget => "fiber_unwatch",
            Op::TaskCurrent => "fiber_current",
            Op::TaskWake => "fiber_wake",
            Op::TaskStop => "fiber_stop",
            Op::TaskWithin => "fiber_within",
            Op::TaskWait | Op::TaskWaitFor => "fiber_park",
            Op::ScopeOpen => "fiber_open_scope",
            Op::ScopeClose => "fiber_close_scope",
            Op::Finally => "fiber_guard",
            _ => return None,
        })
    }

    /// Whether it only looks at an operand, so that whoever owns that keeps it.
    pub fn borrows(self, operand: usize) -> bool {
        if let Op::AtomGet | Op::AtomTake | Op::AtomPut | Op::AtomReset | Op::AtomCompare = self {
            return operand == 0 || (self == Op::AtomCompare && operand == 1);
        }
        if let Op::Weak | Op::WeakTarget = self {
            return true;
        }
        if self == Op::ArrayConcat {
            // The first grows in place if nothing else refers to it.
            return operand == 1;
        }
        self.is_comparison()
            || matches!(
                self,
                Op::Str
                    | Op::ByteCount
                    | Op::StringChars
                    | Op::CharsString
                    | Op::Substring
                    | Op::ArrayCount
                    | Op::ArrayNth
                    | Op::ArrayGet
                    | Op::ArraySlice
                    | Op::Hash
                    | Op::SameKey
                    | Op::ArrayFits
                    | Op::ArrayRoom
                    | Op::WaitableWatch
                    | Op::Standard(_)
                    | Op::ChannelGiven
                    | Op::ChannelReturned
            )
            || self.is_channel()
    }

    /// Whether it isn't an operation on scalars although its first operand can be one.
    pub fn takes_any_type(self) -> bool {
        matches!(self, Op::Hash | Op::SameKey | Op::Standard(_) | Op::Bound | Op::BoundSwap)
    }

    /// Whether it is an operation on a component's streams or futures.
    pub fn is_channel(self) -> bool {
        matches!(
            self,
            Op::ChannelNew
                | Op::ChannelRead
                | Op::ChannelWrite
                | Op::ChannelCancelRead
                | Op::ChannelCancelWrite
                | Op::ChannelDropReader
                | Op::ChannelDropWriter
        )
    }

    /// For an operation on any collection, the end of the names of the functions that
    /// implement it in the library, and the operation that does it for arrays.
    pub fn collection(self) -> Option<(&'static str, Option<Op>)> {
        Some(match self {
            Op::Count => ("count", Some(Op::ArrayCount)),
            Op::Nth => ("nth", Some(Op::ArrayNth)),
            Op::Get => ("get", Some(Op::ArrayGet)),
            Op::Contains => ("contains", None),
            Op::Conj => ("conj", Some(Op::ArrayConj)),
            Op::Assoc => ("assoc", Some(Op::ArrayAssoc)),
            Op::Concat => ("concat", Some(Op::ArrayConcat)),
            Op::Slice => ("slice", Some(Op::ArraySlice)),
            Op::Pop => ("pop", Some(Op::ArrayPop)),
            Op::Empty => ("empty", None),
            Op::Chunks => ("chunks", None),
            _ => return None,
        })
    }

    /// Whether an operation on any collection looks for a key.
    pub fn finds(self) -> bool {
        matches!(self, Op::Get | Op::Contains | Op::Conj | Op::Assoc)
    }

    /// The types of operands and result, for operations that involve values with parts.
    /// `Str` repeats its one operand.
    pub fn scheme(self) -> Option<(&'static [Scheme], Scheme)> {
        use Scheme::*;
        const INDEX: Scheme = Prim(crate::types::Prim::S64);
        const CHARS: Scheme = Array(&Prim(crate::types::Prim::Char));
        const BYTES: Scheme = Array(&Prim(crate::types::Prim::U8));
        const ARRAY: Scheme = Array(&Any);
        const ATOM: Scheme = Atom(&Any);
        const WEAK: Scheme = Weak(&Any);
        const UNIT: Scheme = Prim(crate::types::Prim::Unit);
        const BOOL: Scheme = Prim(crate::types::Prim::Bool);
        const TASK: Scheme = Prim(crate::types::Prim::U32);
        const ORDERED: Scheme = Collection(Collections::ORDERED);
        const KEYED: Scheme = Collection(Collections::KEYED);
        Some(match self {
            Op::CheckedAdd | Op::CheckedSub | Op::CheckedMul => {
                (&[Integer, Integer], Option(&Integer))
            }
            Op::Str => (&[String], String),
            Op::ByteCount => (&[String], INDEX),
            Op::StringBytes => (&[String], BYTES),
            Op::StringChars => (&[String], CHARS),
            Op::BytesString => (&[BYTES], Option(&String)),
            Op::CharsString => (&[CHARS], String),
            Op::Substring => (&[String, INDEX, INDEX], String),
            Op::ArrayCount => (&[ARRAY], INDEX),
            Op::ArrayNth => (&[ARRAY, INDEX], Any),
            Op::ArrayGet => (&[ARRAY, INDEX], Option(&Any)),
            Op::ArrayConj => (&[ARRAY, Any], ARRAY),
            Op::ArrayAssoc => (&[ARRAY, INDEX, Any], ARRAY),
            Op::ArrayConcat => (&[ARRAY, ARRAY], ARRAY),
            Op::ArraySlice => (&[ARRAY, INDEX, INDEX], ARRAY),
            Op::ArrayPop => (&[ARRAY], ARRAY),
            Op::ArrayInsert => (&[ARRAY, INDEX, Any], ARRAY),
            Op::ArrayRemove => (&[ARRAY, INDEX], ARRAY),
            Op::Hash => (&[Any], Prim(crate::types::Prim::U32)),
            Op::SameKey => (&[Any, Any], Prim(crate::types::Prim::Bool)),
            Op::BitCount => (&[Prim(crate::types::Prim::U32)], INDEX),
            Op::FloatBits(crate::types::Prim::F32) => {
                (&[Prim(crate::types::Prim::F32)], Prim(crate::types::Prim::U32))
            }
            Op::FloatBits(_) => (&[Prim(crate::types::Prim::F64)], Prim(crate::types::Prim::U64)),
            Op::BitsFloat(crate::types::Prim::F32) => {
                (&[Prim(crate::types::Prim::U32)], Prim(crate::types::Prim::F32))
            }
            Op::BitsFloat(_) => (&[Prim(crate::types::Prim::U64)], Prim(crate::types::Prim::F64)),
            Op::CheckItems | Op::CheckArgument => (&[INDEX], INDEX),
            Op::CheckIndex => (&[INDEX, INDEX], INDEX),
            Op::SetNodes => (
                &[Library("MapNode", &Pair(&Any, &Prim(crate::types::Prim::Unit)))],
                Library("MapNode", &Any),
            ),
            Op::ArrayTake => (&[ARRAY, INDEX, Any], Pair(&ARRAY, &Any)),
            Op::Count => (&[Collection(Collections::ANY)], INDEX),
            Op::Nth => (&[ORDERED, INDEX], Item),
            Op::Get => (&[Collection(Collections::ANY), Key], Option(&Value)),
            Op::Contains => (&[Collection(Collections::ANY), Key], Prim(crate::types::Prim::Bool)),
            Op::Conj => (&[Collection(Collections::ANY), Item], Collection(Collections::ANY)),
            Op::Assoc => (&[KEYED, Key, Value], KEYED),
            Op::Concat => (&[ORDERED, ORDERED], ORDERED),
            Op::Slice => (&[ORDERED, INDEX, INDEX], ORDERED),
            Op::Pop => (&[ORDERED], ORDERED),
            Op::Empty => (&[Collection(Collections::ANY)], Collection(Collections::ANY)),
            Op::Chunks => (&[Collection(Collections::ANY)], Library("Chunks", &Item)),
            Op::Atom => (&[Any], ATOM),
            Op::Weak => (&[ATOM], WEAK),
            Op::WeakTarget => (&[WEAK], Option(&ATOM)),
            Op::AtomGet | Op::AtomTake => (&[ATOM], Any),
            Op::AtomPut | Op::AtomReset => (&[ATOM, Any], Any),
            Op::AtomCompare => (&[ATOM, Any, Any], Prim(crate::types::Prim::Bool)),
            Op::Assert => (&[Prim(crate::types::Prim::Bool)], UNIT),
            Op::Fail(_) => (&[], Any),
            Op::BoundPlace => (&[], TASK),
            Op::Bound => (&[TASK], Option(&ATOM)),
            Op::BoundSwap => (&[TASK, Option(&ATOM)], Option(&ATOM)),
            Op::BoundHide => (&[Thunk(&Any, Some(false))], Thunk(&UNIT, Some(false))),
            Op::BoundShow => (&[Thunk(&UNIT, Some(false))], Thunk(&Any, Some(false))),
            Op::BoundKey(_) => (&[], Prim(crate::types::Prim::U64)),
            Op::Binds(_) => (&[], BOOL),
            Op::OnDrop => (&[Thunk(&UNIT, Some(false))], Thunk(&UNIT, Some(false))),
            Op::ArrayFits => (&[ARRAY, INDEX], INDEX),
            Op::ArrayRoom | Op::ArrayFilled | Op::ChannelTaken => (&[ARRAY, INDEX], ARRAY),
            Op::ChannelLend => (&[ARRAY], ARRAY),
            Op::ChannelGiven | Op::ChannelReturned => (&[ARRAY, INDEX], UNIT),
            Op::ChannelNew => (&[ARRAY, BOOL], Prim(crate::types::Prim::U64)),
            Op::ChannelRead | Op::ChannelWrite => (&[ARRAY, BOOL, TASK, INDEX], TASK),
            Op::ChannelCancelRead | Op::ChannelCancelWrite => (&[ARRAY, BOOL, TASK], TASK),
            Op::ChannelDropReader | Op::ChannelDropWriter => (&[ARRAY, BOOL, TASK], UNIT),
            Op::WaitableWatch => (&[Array(&TASK), TASK], UNIT),
            Op::WaitableForget => (&[TASK], UNIT),
            Op::TaskStart | Op::TaskStartRoot => (&[Thunk(&UNIT, Some(true))], UNIT),
            Op::TaskCurrent | Op::ScopeOpen | Op::Recoveries => (&[], TASK),
            Op::TaskWake | Op::TaskStop | Op::ScopeClose => (&[TASK], UNIT),
            Op::TaskWithin => (&[TASK], Prim(crate::types::Prim::Bool)),
            Op::TaskWait => (&[], UNIT),
            Op::TaskWaitFor => (&[Thunk(&Any, None)], UNIT),
            Op::Standard(which) => match which {
                Standard::OpenOutput => (&[BOOL], TASK),
                Standard::Write => (&[BYTES, TASK], TASK),
                Standard::OpenInput => (&[], TASK),
                Standard::Read => (&[BYTES, INDEX, TASK], TASK),
                Standard::CancelRead | Standard::Wait | Standard::Poll => (&[TASK], TASK),
                Standard::CloseOutput => (&[TASK], UNIT),
                Standard::CanWait => (&[], BOOL),
                Standard::Stop => (&[BYTES], UNIT),
            },
            Op::MayWait => (&[Thunk(&Any, None)], Prim(crate::types::Prim::Bool)),
            Op::Finally => (&[Thunk(&Any, None), Thunk(&UNIT, Some(false))], Any),
            _ => return None,
        })
    }

    /// The scalar operand types the operation accepts.
    pub fn accepts(self) -> Mask {
        match self {
            Op::Add | Op::Sub | Op::Mul | Op::Min | Op::Max => Mask::NUMBER,
            Op::Div | Op::Sqrt | Op::Floor | Op::Ceil | Op::Trunc => Mask::FLOAT,
            Op::Neg | Op::Abs => Mask::SIGNED,
            Op::Quot
            | Op::Rem
            | Op::Mod
            | Op::WrappingAdd
            | Op::WrappingSub
            | Op::WrappingMul
            | Op::AddOverflows
            | Op::SubOverflows
            | Op::MulOverflows
            | Op::BitAnd
            | Op::BitOr
            | Op::BitXor
            | Op::BitNot
            | Op::Shl
            | Op::Shr
            | Op::Wrap(_) => Mask::INT,
            Op::Convert(Prim::Char) => Mask::INT,
            Op::Convert(to) if to.is_float() => Mask::NUMBER,
            Op::Convert(_) => Mask::ORDERED,
            _ => unreachable!("{self:?} has a scheme or is a comparison"),
        }
    }

    /// The result type, if it isn't the operands' type.
    pub fn result(self) -> Option<Prim> {
        match self {
            Op::AddOverflows
            | Op::SubOverflows
            | Op::MulOverflows
            | Op::Eq
            | Op::SameNumber
            | Op::Ne
            | Op::Lt
            | Op::Le
            | Op::Gt
            | Op::Ge => Some(Prim::Bool),
            Op::Convert(to) | Op::Wrap(to) => Some(to),
            _ => None,
        }
    }
}
