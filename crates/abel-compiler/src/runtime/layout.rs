//! Where the runtime keeps what in memory. All who read or write its blocks use these names.
//!
//! In `runtime.wat`, `%fiber.leaf` is `fiber::LEAF`. `build.rs` includes this file to replace
//! such names before it assembles the runtime, and fails if there is no such constant.

/// Defines constants, and a list of them for `build.rs`.
macro_rules! layout {
    ($(
        $(#[$about:meta])*
        $module:ident {
            $($(#[$docs:meta])* $name:ident = $value:expr;)*
        }
    )*) => {
        $(
            $(#[$about])*
            pub mod $module {
                #[allow(unused_imports)]
                use super::*;
                $($(#[$docs])* pub const $name: u32 = $value;)*
            }
        )*

        /// The module, name and value of each constant.
        pub const ALL: &[(&str, &str, u32)] =
            &[$($((stringify!($module), stringify!($name), $module::$name),)*)*];
    };
}

layout! {
    /// Addresses at the start of memory, which every module of a session shares.
    state {
        /// The fiber that is running, or 0.
        FIBER = 0;
        /// The root whose fibers are running, or 0.
        ROOT = 4;
        /// The end of the memory handed out so far.
        END = 8;
        /// In a session, the fiber of a form that is done, with its result.
        FINISHED = 12;
        /// The first free block of a small size is at this address plus half of the size.
        SMALL = 20;
        /// The payload of the block that stands for every empty string, array and environment
        /// that isn't allocated. Its header is before the lists of small blocks.
        EMPTY = 24;
        /// Where the lists of small blocks start and end.
        FIRST_SMALL = SMALL + block::SMALLEST / 2;
        END_SMALL = SMALL + block::LARGEST_SMALL / 2 + 4;
        /// The block with the fibers that wait for calls, or 0.
        WAITS = 248;
        /// How often a session has recovered from a trap.
        RECOVERIES = 252;
        /// The key for hashes: two words of 8 bytes. It is zero unless the host gives one.
        HASH_KEY = 256;
        HASH_KEY_END = HASH_KEY + 8;
        /// A bit for each bin, which is 1 if it isn't empty. There are more bits than bins.
        BITS = 272;
        BIT_COUNT = 256;
        /// The first block of each bin, or 0.
        BINS = BITS + BIT_COUNT / 8;
        BIN_COUNT = 216;
        /// What `binding` has bound where no fiber runs: an atom with that, or 0.
        BOUND = BINS + 4 * BIN_COUNT;
        /// The fiber that is being stopped, or 0. What it does then sees what it has bound.
        STOPPED = BOUND + 4;
        /// The first address after all of these, where blocks begin.
        START = STOPPED + 4;
    }

    /// A block: a header, and a payload to which pointers refer.
    block {
        /// The size of the header. Before it is the size of the block with flags.
        HEADER = 8;
        /// The count of references.
        COUNT = 4;
        /// The distance from the count to the payload.
        TO_COUNT = HEADER - COUNT;
        /// In a free block of a bin, the previous one divided by 8, with `FREED`.
        PREVIOUS = 4;
        /// In a free block, the next one of the bin or list.
        NEXT = 8;
        /// What the word with the size has besides the flags.
        SIZE = !7;
        /// Flags: it is free and in a bin, the block before it is, and its last word is a tag.
        IN_BIN = 1;
        AFTER_FREE = 2;
        NOT_AFTER_FREE = !AFTER_FREE;
        HAS_TAG = 4;
        /// Counts from this one on mean that a block is free.
        FREED = 1 << 31;
        SMALLEST = 16;
        /// The largest size that has a list of its own.
        LARGEST_SMALL = 448;
        /// The most bytes that a payload can have.
        LARGEST = 0x7fff_fff8;
    }

    /// The tags of blocks that the runtime makes.
    tag {
        BYTES = 1;
        FIBER = 2;
        SCOPE = 3;
        ROOT = 4;
        WAITS = 5;
        PARKED = 6;
        GUARD = 7;
    }

    /// What a function that waits has saved.
    frame {
        /// The function in the table that continues it. It returns 0 once it is done, or the
        /// new leaf.
        RESUME = 0;
        /// The function that drops what it holds, and the frame.
        CANCEL = 4;
        /// The caller's frame.
        PARENT = 8;
        /// Where to continue.
        POINT = 12;
        /// The result of the function that it calls. What it saves follows.
        RESULT = 16;
    }

    /// What a fiber waits for: the call of an import, or another fiber that wakes it.
    leaf {
        /// The function that drops the arguments of the call, or 0 once that is done. For a
        /// call that borrows some, it leaves the one that drops those at the end.
        DROP_ARGS = 0;
        /// The function that drops its result, or 0.
        DROP_RESULT = 4;
        /// The caller's frame, as in a frame.
        PARENT = frame::PARENT;
        /// The subtask, or 0 if another fiber wakes this one, which ends the leaf.
        SUBTASK = 12;
        /// The size of a leaf without a subtask.
        PARKED = 16;
        /// The function that takes over the streams and futures in the result, or 0.
        TAKE_RESULT = 16;
        /// 1 if the call was cancelled before it took over those in the arguments.
        NOT_STARTED = 20;
        ARGS = 24;
    }

    /// A task. Its block ends with the result of its code, which takes the place that this has
    /// in a frame.
    fiber {
        /// The leaf, or 0 while the fiber runs.
        LEAF = 0;
        ROOT = 4;
        /// The innermost scope that it has opened, or the one that it belongs to.
        OPENED = 8;
        /// The scope that it belongs to.
        SCOPE = 12;
        /// The next fiber of that scope, and the one before.
        NEXT = 16;
        BEFORE = 20;
        /// The next fiber that is ready.
        NEXT_READY = 24;
        /// The sum of the following.
        STATE = 28;
        READY = 1;
        NOT_READY = !READY;
        /// It must stop when it waits.
        STOPPING = 2;
        /// It goes on when the call is cancelled, because others still need it.
        GOES_ON = 4;
        /// The frame that its code returns to. The words of it that aren't a frame's are never
        /// used as such, so the next four are there.
        FRAME = 32;
        /// The function that hands over its result, or 0.
        DONE = 32;
        /// The innermost guard.
        GUARD = 36;
        /// The frame that is running, to find out where a trap was.
        RUNNING = 40;
        /// What `binding` has bound in its code: an atom with that, or 0.
        BOUND = 44;
        RESULT = FRAME + frame::RESULT;
    }

    /// What owns fibers, and stops those that are left when it is closed.
    scope {
        /// Its first fiber.
        FIRST = 0;
        /// The scope around it, or 0.
        OUTER = 4;
        /// The fiber that opened it, or 0.
        OPENER = 8;
        LENGTH = 12;
    }

    /// The outermost scope of all fibers that a call of an async export started. A session has
    /// one. It begins with a scope.
    root {
        /// The set of what its fibers wait for, or 0.
        SET = scope::LENGTH;
        /// The first and the last fiber that are ready.
        FIRST_READY = 16;
        LAST_READY = 20;
        /// The fiber whose result is the call's, until that is done.
        MAIN = 24;
        /// 1 for a session.
        IS_SESSION = 28;
        /// Both ends of a future that wakes it, or 0.
        READER = 32;
        WRITER = 36;
        LENGTH = 40;
    }

    /// What calls a function and then another one, even if the first is cancelled or, in a
    /// session, traps. It begins with a frame.
    guard {
        /// The size of the result, which is where a frame has it.
        SIZE = 12;
        /// What follows the result, as offsets to which its size is added: the second function
        /// with its environment, the guard around this one, and the fiber.
        AFTER = frame::RESULT;
        AFTER_ENVIRONMENT = AFTER + 4;
        OUTER = AFTER + 8;
        FIBER = AFTER + 12;
        LENGTH = AFTER + 16;
    }

    /// The block that says which fiber waits for the call with each handle.
    waits {
        /// How many there are.
        COUNT = 0;
        /// The fiber for the handle 0. Instead, it can be a block that begins with the fiber
        /// and gets the result of an operation on a stream or future. Then `IS_EVENT` is added.
        FIRST = 4;
        IS_EVENT = 1;
        /// Where such a block has the fiber and the result.
        EVENT_FIBER = 0;
        EVENT_RESULT = 4;
    }
}
