;; The memory runtime. The compiler copies the functions a module needs into it.
;;
;; A block is an 8-byte header and a payload, both aligned to 8 bytes. Pointers refer
;; to the payload. The header has the size of the block, with flags, and a reference count,
;; which is 0 if the block is never freed and negative if it is free.
;;
;; Blocks follow each other without gaps. When a small one is freed, it goes on a list of
;; blocks with exactly its size, and is what the next allocation of this size gets. Large
;; ones are joined with free neighbors and go in a bin. Before memory grows, all blocks on
;; those lists are joined too, so what was freed is never lost to other sizes.
;;
;; There are eight bins for each power of two (and one for each size below 128), and sizes
;; are rounded up to the smallest of a bin. Every block in the bin of a size, or a later one,
;; therefore has enough room, and what isn't needed of it is split off. A free block in a bin
;; also refers to the next one and the one before, and has its own address as its last word, for
;; the block after it.
;;
;; No two blocks in bins are neighbors, and none is the last one: memory that is free at the
;; end is given back to what hasn't been handed out.
;;
;; A session can be interrupted at every call and loop, and then finds all blocks by their
;; sizes. These must be right at those points, but not the bins and lists.
;;
;; All state is at the start of memory, so that every module of a session can share it.
;;
;; `runtime/layout.rs` defines and explains where everything is. A name such as `%block.next` is
;; one of its constants, here `block::NEXT`, and `build.rs` puts its value there.
(module
  ;; Functions of the canonical ABI. The compiler imports those that are used.
  (import "$root" "[context-get-0]" (func $context_get (result i32)))
  (import "$root" "[context-set-0]" (func $context_set (param i32)))
  (import "$root" "[waitable-set-new]" (func $set_new (result i32)))
  (import "$root" "[waitable-set-drop]" (func $set_drop (param i32)))
  (import "$root" "[waitable-join]" (func $set_join (param i32 i32)))
  (import "$root" "[subtask-cancel]" (func $subtask_cancel (param i32) (result i32)))
  (import "$root" "[subtask-drop]" (func $subtask_drop (param i32)))
  (import "$root" "[future-new-unit]" (func $future_new (result i64)))
  (import "$root" "[async-lower][future-read-unit]"
    (func $future_read (param i32 i32) (result i32)))
  (import "$root" "[async-lower][future-write-unit]"
    (func $future_write (param i32 i32) (result i32)))
  (import "$root" "[future-drop-readable-unit]" (func $future_drop_reader (param i32)))
  (import "$root" "[future-drop-writable-unit]" (func $future_drop_writer (param i32)))
  (import "[export]$root" "[task-cancel]" (func $task_cancel))
  (import "$root" "[waitable-set-wait]" (func $set_wait (param i32 i32) (result i32)))
  (import "$root" "[waitable-set-poll]" (func $set_poll (param i32 i32) (result i32)))
  ;; WASI's standard streams. Both outputs have streams of bytes, so what works on those of
  ;; one also works on those of the other.
  (import "wasi:cli/stdout@0.3.0" "write-via-stream" (func $stdout (param i32) (result i32)))
  (import "wasi:cli/stderr@0.3.0" "write-via-stream" (func $stderr (param i32) (result i32)))
  (import "wasi:cli/stdin@0.3.0" "read-via-stream" (func $stdin (param i32)))
  (import "wasi:cli/stdout@0.3.0" "[stream-new-0]write-via-stream"
    (func $bytes_new (result i64)))
  (import "wasi:cli/stdout@0.3.0" "[async-lower][stream-write-0]write-via-stream"
    (func $bytes_write (param i32 i32 i32) (result i32)))
  (import "wasi:cli/stdout@0.3.0" "[stream-drop-writable-0]write-via-stream"
    (func $bytes_drop_writer (param i32)))
  (import "wasi:cli/stdout@0.3.0" "[future-drop-readable-1]write-via-stream"
    (func $stdout_forget (param i32)))
  (import "wasi:cli/stderr@0.3.0" "[future-drop-readable-1]write-via-stream"
    (func $stderr_forget (param i32)))
  (import "wasi:cli/stdin@0.3.0" "[async-lower][stream-read-0]read-via-stream"
    (func $bytes_read (param i32 i32 i32) (result i32)))
  (import "wasi:cli/stdin@0.3.0" "[stream-cancel-read-0]read-via-stream"
    (func $bytes_cancel_read (param i32) (result i32)))
  (import "wasi:cli/stdin@0.3.0" "[stream-drop-readable-0]read-via-stream"
    (func $bytes_drop_reader (param i32)))
  (import "wasi:cli/stdin@0.3.0" "[future-drop-readable-1]read-via-stream"
    (func $stdin_forget (param i32)))
  (table 0 funcref)

  (memory (export "memory") 1)
  (data (i32.const %state.end) (i32 %state.start))

  ;; The bin of a block.
  (func $bin (param $size i32) (result i32)
    (local $k i32)
    (local.set $k
      (i32.sub (i32.const 25) (i32.clz (i32.or (local.get $size) (i32.const 64)))))
    (i32.add
      (i32.shl (local.get $k) (i32.const 3))
      (i32.shr_u (local.get $size) (i32.add (local.get $k) (i32.const 3)))))

  ;; Changes whether a bin counts as empty.
  (func $flip (param $bin i32)
    (local $word i32)
    (local.set $word (i32.shl (i32.shr_u (local.get $bin) (i32.const 6)) (i32.const 3)))
    (i64.store offset=%state.bits
      (local.get $word)
      (i64.xor
        (i64.load offset=%state.bits (local.get $word))
        (i64.shl (i64.const 1) (i64.extend_i32_u (local.get $bin))))))

  ;; Takes a block out of its bin.
  (func $unlink (param $block i32)
    (local $next i32) (local $before i32) (local $bin i32)
    (local.set $next (i32.load offset=%block.next (local.get $block)))
    (local.set $before (i32.load offset=%block.previous (local.get $block)))
    (if (local.get $next)
      (then (i32.store offset=%block.previous (local.get $next) (local.get $before))))
    (local.set $before (i32.shl (local.get $before) (i32.const 3)))
    (if (local.get $before)
      (then (i32.store offset=%block.next (local.get $before) (local.get $next)))
      (else
        (local.set $bin (call $bin (i32.and (i32.load (local.get $block)) (i32.const %block.size))))
        (i32.store offset=%state.bins
          (i32.shl (local.get $bin) (i32.const 2))
          (local.get $next))
        (if (i32.eqz (local.get $next)) (then (call $flip (local.get $bin)))))))

  ;; Makes a free block of the memory at an address, and puts it in its bin.
  (func $insert (param $block i32) (param $size i32)
    (local $bin i32) (local $next i32) (local $end i32)
    (i32.store (local.get $block) (i32.or (local.get $size) (i32.const %block.in_bin)))
    (i32.store offset=%block.count (local.get $block) (i32.const %block.freed))
    (local.set $end (i32.add (local.get $block) (local.get $size)))
    (i32.store (i32.sub (local.get $end) (i32.const 4)) (local.get $block))
    (i32.store (local.get $end) (i32.or (i32.load (local.get $end)) (i32.const %block.after_free)))
    (local.set $bin (call $bin (local.get $size)))
    (local.set $next (i32.load offset=%state.bins (i32.shl (local.get $bin) (i32.const 2))))
    (i32.store offset=%block.next (local.get $block) (local.get $next))
    (i32.store offset=%state.bins (i32.shl (local.get $bin) (i32.const 2)) (local.get $block))
    (if (local.get $next)
      (then
        (i32.store offset=%block.previous
          (local.get $next)
          (i32.or
            (i32.shr_u (local.get $block) (i32.const 3))
            (i32.const %block.freed))))
      (else (call $flip (local.get $bin)))))

  ;; Joins a block that isn't needed any more with its free neighbors.
  (func $join (param $block i32)
    (local $size i32) (local $other i32)
    (local.set $size (i32.load (local.get $block)))
    (if (i32.and (local.get $size) (i32.const %block.after_free))
      (then
        (local.set $other (i32.load (i32.sub (local.get $block) (i32.const 4))))
        (call $unlink (local.get $other))
        (local.set $block (local.get $other))
        (local.set $size (i32.add (local.get $size) (i32.load (local.get $block))))))
    (local.set $size (i32.and (local.get $size) (i32.const %block.size)))
    (local.set $other (i32.add (local.get $block) (local.get $size)))
    (if (i32.lt_u (local.get $other) (i32.load (i32.const %state.end)))
      (then
        (if (i32.and (i32.load (local.get $other)) (i32.const %block.in_bin))
          (then
            (call $unlink (local.get $other))
            (local.set $size
              (i32.add
                (local.get $size)
                (i32.and (i32.load (local.get $other)) (i32.const %block.size)))))))
      (else (i32.store (i32.const %state.end) (local.get $block)) (return)))
    (call $insert (local.get $block) (local.get $size)))

  ;; Joins all small blocks that are free. Returns whether there were any.
  (func $join_small (result i32)
    (local $list i32) (local $block i32) (local $any i32)
    (local.set $list (i32.const %state.first_small))
    (loop $lists
      (local.set $block (i32.load (local.get $list)))
      (if (local.get $block)
        (then
          (i32.store (local.get $list) (i32.load offset=%block.next (local.get $block)))
          (call $join (local.get $block))
          (local.set $any (i32.const 1))
          (br $lists)))
      (local.set $list (i32.add (local.get $list) (i32.const 4)))
      (br_if $lists (i32.lt_u (local.get $list) (i32.const %state.end_small))))
    (local.get $any))

  ;; Finds a block in the bins or at the end of memory.
  (func $find (param $size i32) (result i32)
    (local $bin i32) (local $bits i64) (local $block i32) (local $rest i32) (local $end i64)
    (loop $again
      (local.set $bin (call $bin (local.get $size)))
      (loop $words
        (local.set $bits
          (i64.shr_u
            (i64.load offset=%state.bits
              (i32.shl (i32.shr_u (local.get $bin) (i32.const 6)) (i32.const 3)))
            (i64.extend_i32_u (local.get $bin))))
        (if (i64.eqz (local.get $bits))
          (then
            (local.set $bin
              (i32.add (i32.or (local.get $bin) (i32.const 63)) (i32.const 1)))
            (br_if $words (i32.lt_u (local.get $bin) (i32.const %state.bit_count))))
          (else
            (local.set $block
              (i32.load offset=%state.bins
                (i32.shl
                  (i32.add (local.get $bin) (i32.wrap_i64 (i64.ctz (local.get $bits))))
                  (i32.const 2))))
            (call $unlink (local.get $block))
            (local.set $rest
              (i32.sub
                (i32.and (i32.load (local.get $block)) (i32.const %block.size))
                (local.get $size)))
            (if (i32.ge_u (local.get $rest) (i32.const %block.smallest))
              (then
                (call $insert
                  (i32.add (local.get $block) (local.get $size))
                  (local.get $rest)))
              (else
                (local.set $size (i32.add (local.get $size) (local.get $rest)))
                (local.set $rest (i32.add (local.get $block) (local.get $size)))
                (i32.store
                  (local.get $rest)
                  (i32.and (i32.load (local.get $rest)) (i32.const %block.not_after_free)))))
            (i32.store (local.get $block) (local.get $size))
            (return (local.get $block)))))
      (local.set $block (i32.load (i32.const %state.end)))
      (local.set $end
        (i64.add (i64.extend_i32_u (local.get $block)) (i64.extend_i32_u (local.get $size))))
      (if (i64.gt_u
            (local.get $end)
            (i64.shl (i64.extend_i32_u (memory.size)) (i64.const 16)))
        (then
          (br_if $again (call $join_small))
          ;; The end itself must be a valid address.
          (if (i64.gt_u (local.get $end) (i64.const 0xffffffff)) (then (unreachable)))
          (if (i32.eq
                (memory.grow
                  (i32.sub
                    (i32.wrap_i64
                      (i64.shr_u
                        (i64.add (local.get $end) (i64.const 0xffff))
                        (i64.const 16)))
                    (memory.size)))
                (i32.const -1))
            (then (unreachable))))))
    (i32.store (i32.const %state.end) (i32.wrap_i64 (local.get $end)))
    (i32.store (local.get $block) (local.get $size))
    (local.get $block))

  ;; Returns a payload of at least `size` bytes with a count of one. The contents are
  ;; whatever was there before.
  (func $alloc (export "alloc") (param $size i32) (param $tag i32) (result i32)
    (local $rest i32) (local $list i32) (local $block i32)
    (if (i32.gt_u (local.get $size) (i32.const %block.largest)) (then (unreachable)))
    (local.set $size
      (i32.add
        (select (local.get $size) (i32.const 8)
          (i32.gt_u (local.get $size) (i32.const 8)))
        (i32.const %block.header)))
    ;; Round up to the smallest size of a bin.
    (local.set $rest
      (i32.sub
        (i32.shl
          (i32.const 1)
          (i32.sub (i32.const 28) (i32.clz (i32.or (local.get $size) (i32.const 64)))))
        (i32.const 1)))
    (local.set $size
      (i32.and
        (i32.add (local.get $size) (local.get $rest))
        (i32.xor (local.get $rest) (i32.const -1))))
    (block $done
      (if (i32.le_u (local.get $size) (i32.const %block.largest_small))
        (then
          (local.set $list (i32.shr_u (local.get $size) (i32.const 1)))
          (local.set $block (i32.load offset=%state.small (local.get $list)))
          (if (local.get $block)
            (then
              (i32.store offset=%state.small
                (local.get $list)
                (i32.load offset=%block.next (local.get $block)))
              (br $done)))))
      (local.set $block (call $find (local.get $size))))
    (i32.store offset=%block.count (local.get $block) (i32.const 1))
    (i32.add (local.get $block) (i32.const %block.header)))

  ;; Where memory is examined, this is used instead, and keeps the tag.
  (func (export "tagged_alloc") (param $size i32) (param $tag i32) (result i32)
    (local $pointer i32) (local $header i32)
    (local.set $pointer
      (call $alloc (i32.add (local.get $size) (i32.const 4)) (i32.const 0)))
    (local.set $header (i32.sub (local.get $pointer) (i32.const %block.header)))
    (i32.store
      (local.get $header)
      (i32.or (i32.load (local.get $header)) (i32.const %block.has_tag)))
    (i32.store
      (i32.add (local.get $pointer) (call $capacity (local.get $pointer)))
      (local.get $tag))
    (local.get $pointer))

  ;; Makes a payload's block available again, whatever its count is.
  (func $free (export "free") (param $pointer i32)
    (local $block i32) (local $list i32)
    (local.set $block (i32.sub (local.get $pointer) (i32.const %block.header)))
    (i32.store offset=%block.count (local.get $block) (i32.const -1))
    (local.set $list (i32.and (i32.load (local.get $block)) (i32.const %block.size)))
    (if (i32.gt_u (local.get $list) (i32.const %block.largest_small))
      (then (call $join (local.get $block)) (return)))
    (local.set $list (i32.shr_u (local.get $list) (i32.const 1)))
    (i32.store (local.get $pointer) (i32.load offset=%state.small (local.get $list)))
    (i32.store offset=%state.small (local.get $list) (local.get $block)))

  ;; Allocates `count` items of `size` bytes. No bytes need no block.
  (func (export "alloc_items") (param $count i32) (param $size i32) (param $tag i32)
    (result i32)
    (local $total i64)
    (local.set $total
      (i64.mul (i64.extend_i32_u (local.get $count)) (i64.extend_i32_u (local.get $size))))
    (if (i64.eqz (local.get $total)) (then (return (i32.const %state.empty))))
    (if (i64.gt_u (local.get $total) (i64.const %block.largest)) (then (unreachable)))
    (call $alloc (i32.wrap_i64 (local.get $total)) (local.get $tag)))

  ;; Allocates `count` items in place of those at `old`. If nothing else uses these, then there
  ;; will probably be more, so this leaves room for half as many again.
  (func (export "grow_items")
    (param $old i32) (param $count i32) (param $size i32) (param $tag i32) (result i32)
    (local $total i64) (local $more i64)
    (local.set $total
      (i64.mul (i64.extend_i32_u (local.get $count)) (i64.extend_i32_u (local.get $size))))
    (if (i64.eqz (local.get $total)) (then (return (i32.const %state.empty))))
    (if (i64.gt_u (local.get $total) (i64.const %block.largest)) (then (unreachable)))
    (if (i32.eq
          (i32.load (i32.sub (local.get $old) (i32.const %block.to_count)))
          (i32.const 1))
      (then
        (local.set $more
          (i64.add (local.get $total) (i64.shr_u (local.get $total) (i64.const 1))))
        (if (i64.lt_u (local.get $more) (i64.const 0x7ffffff0))
          (then (local.set $total (local.get $more))))))
    (call $alloc (i32.wrap_i64 (local.get $total)) (local.get $tag)))

  ;; How many bytes a payload has room for.
  (func $capacity (export "capacity") (param $pointer i32) (result i32)
    (local $header i32)
    (local.set $header (i32.load (i32.sub (local.get $pointer) (i32.const %block.header))))
    (i32.sub
      (i32.and (local.get $header) (i32.const %block.size))
      (i32.add
        (i32.and (local.get $header) (i32.const %block.has_tag))
        (i32.const %block.header))))

  (func $retain (export "retain") (param $pointer i32)
    (local $count i32)
    (local.set $count (i32.load (i32.sub (local.get $pointer) (i32.const %block.to_count))))
    (if (local.get $count)
      (then
        (i32.store
          (i32.sub (local.get $pointer) (i32.const %block.to_count))
          (i32.add (local.get $count) (i32.const 1))))))

  ;; Gives up a reference. Returns 1 if it was the last one: the caller must then
  ;; release what the payload refers to and free it.
  (func $release (export "release") (param $pointer i32) (result i32)
    (local $count i32)
    (local.set $count (i32.load (i32.sub (local.get $pointer) (i32.const %block.to_count))))
    (if (i32.eq (local.get $count) (i32.const 1)) (then (return (i32.const 1))))
    (if (local.get $count)
      (then
        (i32.store
          (i32.sub (local.get $pointer) (i32.const %block.to_count))
          (i32.sub (local.get $count) (i32.const 1)))))
    (i32.const 0))

  ;; Gives up a reference to a payload that refers to nothing itself.
  (func (export "drop") (param $pointer i32)
    (if (call $release (local.get $pointer)) (then (call $free (local.get $pointer)))))

  ;; Checked builds use these instead. They overwrite freed memory, and trap when a
  ;; freed block is used.
  (func $check (export "check") (param $pointer i32)
    (if (i32.lt_s
          (i32.load (i32.sub (local.get $pointer) (i32.const %block.to_count)))
          (i32.const 0))
      (then (unreachable))))

  (func $checked_free (export "checked_free") (param $pointer i32)
    (call $check (local.get $pointer))
    (memory.fill
      (local.get $pointer)
      (i32.const 0xdd)
      (call $capacity (local.get $pointer)))
    (call $free (local.get $pointer)))

  (func (export "checked_retain") (param $pointer i32)
    (call $check (local.get $pointer))
    (call $retain (local.get $pointer)))

  (func $checked_release (export "checked_release") (param $pointer i32) (result i32)
    (call $check (local.get $pointer))
    (call $release (local.get $pointer)))

  (func (export "checked_drop") (param $pointer i32)
    (if (call $checked_release (local.get $pointer))
      (then (call $checked_free (local.get $pointer)))))

  ;; Hashes are those of SipHash-1-3, whose key is in memory. Without knowing it, nobody
  ;; can choose values with the same hash.
  ;;
  ;; Adds a value to a hash: the hash of the two words.
  (func $mix (export "mix") (param $hash i64) (param $value i64) (result i64)
    (call $sip (local.get $hash) (local.get $value) (i32.const 0) (i32.const 0)))

  ;; Adds bytes, after the number of them.
  (func (export "mix_bytes")
    (param $hash i64) (param $a i32) (param $size i32) (result i64)
    (call $sip
      (local.get $hash)
      (i64.extend_i32_u (local.get $size))
      (local.get $a)
      (local.get $size)))

  (func $sip (export "sip")
    (param $word i64) (param $second i64) (param $a i32) (param $size i32) (result i64)
    (local $v0 i64) (local $v1 i64) (local $v2 i64) (local $v3 i64) (local $step i32)
    (local.set $v0 (i64.xor (i64.load (i32.const %state.hash_key)) (i64.const 0x736f6d6570736575)))
    (local.set $v1
      (i64.xor
        (i64.load (i32.const %state.hash_key_end))
        (i64.const 0x646f72616e646f6d)))
    (local.set $v2 (i64.xor (i64.load (i32.const %state.hash_key)) (i64.const 0x6c7967656e657261)))
    (local.set $v3
      (i64.xor
        (i64.load (i32.const %state.hash_key_end))
        (i64.const 0x7465646279746573)))
    (loop $rounds
      (local.set $v3 (i64.xor (local.get $v3) (local.get $word)))
      (local.set $v0 (i64.add (local.get $v0) (local.get $v1)))
      (local.set $v1 (i64.xor (i64.rotl (local.get $v1) (i64.const 13)) (local.get $v0)))
      (local.set $v0 (i64.rotl (local.get $v0) (i64.const 32)))
      (local.set $v2 (i64.add (local.get $v2) (local.get $v3)))
      (local.set $v3 (i64.xor (i64.rotl (local.get $v3) (i64.const 16)) (local.get $v2)))
      (local.set $v0 (i64.add (local.get $v0) (local.get $v3)))
      (local.set $v3 (i64.xor (i64.rotl (local.get $v3) (i64.const 21)) (local.get $v0)))
      (local.set $v2 (i64.add (local.get $v2) (local.get $v1)))
      (local.set $v1 (i64.xor (i64.rotl (local.get $v1) (i64.const 17)) (local.get $v2)))
      (local.set $v2 (i64.rotl (local.get $v2) (i64.const 32)))
      (local.set $v0 (i64.xor (local.get $v0) (local.get $word)))
      (local.set $step (i32.add (local.get $step) (i32.const 1)))
      (local.set $word (i64.const 0))
      (if (i32.eq (local.get $step) (i32.const 1))
        (then (local.set $word (local.get $second)) (br $rounds)))
      (if (local.get $size)
        (then
          (local.set $step (i32.const 1))
          (if (i32.ge_u (local.get $size) (i32.const 8))
            (then
              (local.set $word (i64.load align=1 (local.get $a)))
              (local.set $a (i32.add (local.get $a) (i32.const 8)))
              (local.set $size (i32.sub (local.get $size) (i32.const 8))))
            (else
              (loop $bytes
                (local.set $size (i32.sub (local.get $size) (i32.const 1)))
                (local.set $word
                  (i64.or
                    (i64.shl (local.get $word) (i64.const 8))
                    (i64.load8_u (i32.add (local.get $a) (local.get $size)))))
                (br_if $bytes (local.get $size)))))
          (br $rounds)))
      (if (i32.eq (local.get $step) (i32.const 2))
        (then (local.set $v2 (i64.xor (local.get $v2) (i64.const 0xff)))))
      (br_if $rounds (i32.lt_u (local.get $step) (i32.const 5))))
    (i64.xor
      (i64.xor (local.get $v0) (local.get $v1))
      (i64.xor (local.get $v2) (local.get $v3))))

  ;; Strings are UTF-8, so comparing bytes also orders characters.
  (func (export "bytes_equal")
    (param $a i32) (param $a_size i32) (param $b i32) (param $b_size i32) (result i32)
    (if (i32.ne (local.get $a_size) (local.get $b_size)) (then (return (i32.const 0))))
    (if (i32.eq (local.get $a) (local.get $b)) (then (return (i32.const 1))))
    (block $rest
      (loop $words
        (br_if $rest (i32.lt_u (local.get $a_size) (i32.const 8)))
        (if (i64.ne (i64.load align=1 (local.get $a)) (i64.load align=1 (local.get $b)))
          (then (return (i32.const 0))))
        (local.set $a (i32.add (local.get $a) (i32.const 8)))
        (local.set $b (i32.add (local.get $b) (i32.const 8)))
        (local.set $a_size (i32.sub (local.get $a_size) (i32.const 8)))
        (br $words)))
    (loop $bytes
      (if (i32.eqz (local.get $a_size)) (then (return (i32.const 1))))
      (if (i32.ne (i32.load8_u (local.get $a)) (i32.load8_u (local.get $b)))
        (then (return (i32.const 0))))
      (local.set $a (i32.add (local.get $a) (i32.const 1)))
      (local.set $b (i32.add (local.get $b) (i32.const 1)))
      (local.set $a_size (i32.sub (local.get $a_size) (i32.const 1)))
      (br $bytes))
    (unreachable))

  ;; Returns a number that compares with zero as the strings do with each other.
  (func (export "bytes_compare")
    (param $a i32) (param $a_size i32) (param $b i32) (param $b_size i32) (result i32)
    (local $i i32) (local $x i32) (local $y i32)
    (block $end
      (loop $bytes
        (br_if $end
          (i32.or
            (i32.ge_u (local.get $i) (local.get $a_size))
            (i32.ge_u (local.get $i) (local.get $b_size))))
        (local.set $x (i32.load8_u (i32.add (local.get $a) (local.get $i))))
        (local.set $y (i32.load8_u (i32.add (local.get $b) (local.get $i))))
        (if (i32.ne (local.get $x) (local.get $y))
          (then (return (i32.sub (local.get $x) (local.get $y)))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $bytes)))
    (i32.sub
      (i32.gt_u (local.get $a_size) (local.get $b_size))
      (i32.lt_u (local.get $a_size) (local.get $b_size))))

  ;; Adds sizes in bytes.
  (func (export "add_sizes") (param $a i32) (param $b i32) (result i32)
    (local.set $a (i32.add (local.get $a) (local.get $b)))
    (if (i32.gt_u (local.get $a) (i32.const %block.largest)) (then (unreachable)))
    (local.get $a))

  ;; Whether a position in a string isn't inside a character.
  (func (export "is_boundary") (param $pointer i32) (param $size i32) (param $at i32)
    (result i32)
    (if (i32.ge_u (local.get $at) (local.get $size))
      (then (return (i32.eq (local.get $at) (local.get $size)))))
    (i32.ne
      (i32.and
        (i32.load8_u (i32.add (local.get $pointer) (local.get $at)))
        (i32.const 0xc0))
      (i32.const 0x80)))

  (func (export "is_utf8") (param $pointer i32) (param $size i32) (result i32)
    (local $end i32) (local $byte i32) (local $more i32) (local $low i32) (local $high i32)
    (local.set $end (i32.add (local.get $pointer) (local.get $size)))
    (loop $characters
      (if (i32.ge_u (local.get $pointer) (local.get $end)) (then (return (i32.const 1))))
      (local.set $byte (i32.load8_u (local.get $pointer)))
      (local.set $pointer (i32.add (local.get $pointer) (i32.const 1)))
      (br_if $characters (i32.lt_u (local.get $byte) (i32.const 0x80)))
      ;; 0x80 to 0xc1 continue a character or encode one that needs fewer bytes.
      (if (i32.or
            (i32.lt_u (local.get $byte) (i32.const 0xc2))
            (i32.gt_u (local.get $byte) (i32.const 0xf4)))
        (then (return (i32.const 0))))
      (local.set $more
        (i32.add
          (i32.const 1)
          (i32.add
            (i32.ge_u (local.get $byte) (i32.const 0xe0))
            (i32.ge_u (local.get $byte) (i32.const 0xf0)))))
      (if (i32.gt_u
            (local.get $more)
            (i32.sub (local.get $end) (local.get $pointer)))
        (then (return (i32.const 0))))
      ;; Some first bytes limit the second one: no long forms, surrogates, or
      ;; characters after 0x10ffff.
      (local.set $low (i32.const 0x80))
      (local.set $high (i32.const 0xbf))
      (if (i32.eq (local.get $byte) (i32.const 0xe0))
        (then (local.set $low (i32.const 0xa0))))
      (if (i32.eq (local.get $byte) (i32.const 0xed))
        (then (local.set $high (i32.const 0x9f))))
      (if (i32.eq (local.get $byte) (i32.const 0xf0))
        (then (local.set $low (i32.const 0x90))))
      (if (i32.eq (local.get $byte) (i32.const 0xf4))
        (then (local.set $high (i32.const 0x8f))))
      (loop $rest
        (local.set $byte (i32.load8_u (local.get $pointer)))
        (if (i32.or
              (i32.lt_u (local.get $byte) (local.get $low))
              (i32.gt_u (local.get $byte) (local.get $high)))
          (then (return (i32.const 0))))
        (local.set $low (i32.const 0x80))
        (local.set $high (i32.const 0xbf))
        (local.set $pointer (i32.add (local.get $pointer) (i32.const 1)))
        (local.set $more (i32.sub (local.get $more) (i32.const 1)))
        (br_if $rest (local.get $more)))
      (br $characters))
    (unreachable))

  (func $count_characters (export "count_characters")
    (param $pointer i32) (param $size i32) (result i32)
    (local $count i32)
    (loop $bytes
      (if (i32.eqz (local.get $size)) (then (return (local.get $count))))
      (local.set $count
        (i32.add
          (local.get $count)
          (i32.ne
            (i32.and (i32.load8_u (local.get $pointer)) (i32.const 0xc0))
            (i32.const 0x80))))
      (local.set $pointer (i32.add (local.get $pointer) (i32.const 1)))
      (local.set $size (i32.sub (local.get $size) (i32.const 1)))
      (br $bytes))
    (unreachable))

  ;; Writes each character of a string as four bytes.
  (func (export "decode") (param $from i32) (param $size i32) (param $to i32)
    (local $end i32) (local $c i32) (local $more i32)
    (local.set $end (i32.add (local.get $from) (local.get $size)))
    (loop $characters
      (if (i32.ge_u (local.get $from) (local.get $end)) (then (return)))
      (local.set $c (i32.load8_u (local.get $from)))
      (local.set $from (i32.add (local.get $from) (i32.const 1)))
      (if (i32.ge_u (local.get $c) (i32.const 0x80))
        (then
          (local.set $more
            (i32.add
              (i32.const 1)
              (i32.add
                (i32.ge_u (local.get $c) (i32.const 0xe0))
                (i32.ge_u (local.get $c) (i32.const 0xf0)))))
          (local.set $c
            (i32.and
              (local.get $c)
              (i32.shr_u (i32.const 0x3f) (local.get $more))))
          (loop $rest
            (local.set $c
              (i32.or
                (i32.shl (local.get $c) (i32.const 6))
                (i32.and (i32.load8_u (local.get $from)) (i32.const 0x3f))))
            (local.set $from (i32.add (local.get $from) (i32.const 1)))
            (local.set $more (i32.sub (local.get $more) (i32.const 1)))
            (br_if $rest (local.get $more)))))
      (i32.store (local.get $to) (local.get $c))
      (local.set $to (i32.add (local.get $to) (i32.const 4)))
      (br $characters)))

  ;; The bytes that `count` characters take in UTF-8.
  (func (export "encoded_size") (param $from i32) (param $count i32) (result i32)
    (local $size i64) (local $c i32)
    (block $end
      (loop $characters
        (br_if $end (i32.eqz (local.get $count)))
        (local.set $c (i32.load (local.get $from)))
        (local.set $size
          (i64.add
            (local.get $size)
            (i64.extend_i32_u
              (i32.add
                (i32.add
                  (i32.const 1)
                  (i32.ge_u (local.get $c) (i32.const 0x80)))
                (i32.add
                  (i32.ge_u (local.get $c) (i32.const 0x800))
                  (i32.ge_u (local.get $c) (i32.const 0x10000)))))))
        (local.set $from (i32.add (local.get $from) (i32.const 4)))
        (local.set $count (i32.sub (local.get $count) (i32.const 1)))
        (br $characters)))
    (if (i64.gt_u (local.get $size) (i64.const %block.largest)) (then (unreachable)))
    (i32.wrap_i64 (local.get $size)))

  (func (export "encode") (param $from i32) (param $count i32) (param $to i32)
    (local $c i32) (local $shift i32)
    (loop $characters
      (if (i32.eqz (local.get $count)) (then (return)))
      (local.set $c (i32.load (local.get $from)))
      (local.set $from (i32.add (local.get $from) (i32.const 4)))
      (local.set $count (i32.sub (local.get $count) (i32.const 1)))
      (if (i32.lt_u (local.get $c) (i32.const 0x80))
        (then
          (i32.store8 (local.get $to) (local.get $c))
          (local.set $to (i32.add (local.get $to) (i32.const 1)))
          (br $characters)))
      (local.set $shift
        (i32.mul
          (i32.const 6)
          (i32.add
            (i32.const 1)
            (i32.add
              (i32.ge_u (local.get $c) (i32.const 0x800))
              (i32.ge_u (local.get $c) (i32.const 0x10000))))))
      ;; The first byte starts with as many ones as there are bytes: 0xc0, 0xe0, 0xf0.
      (i32.store8
        (local.get $to)
        (i32.or
          (i32.shr_u (local.get $c) (local.get $shift))
          (i32.shr_s
            (i32.const 0xffffff80)
            (i32.div_u (local.get $shift) (i32.const 6)))))
      (loop $rest
        (local.set $to (i32.add (local.get $to) (i32.const 1)))
        (local.set $shift (i32.sub (local.get $shift) (i32.const 6)))
        (i32.store8
          (local.get $to)
          (i32.or
            (i32.const 0x80)
            (i32.and
              (i32.shr_u (local.get $c) (local.get $shift))
              (i32.const 0x3f))))
        (br_if $rest (local.get $shift)))
      (local.set $to (i32.add (local.get $to) (i32.const 1)))
      (br $characters)))

  ;; The canonical ABI's allocation function. A null `$old` allocates. Alignment is
  ;; never more than 8, which every payload has.
  (func (export "cabi_realloc")
    (param $old i32) (param $old_size i32) (param $align i32) (param $size i32)
    (result i32)
    (local $new i32) (local $room i32)
    (if (i32.eqz (local.get $old))
      (then (return (call $alloc (local.get $size) (i32.const %tag.bytes)))))
    ;; Keep the block unless it is too small, or much too large.
    (local.set $room (call $capacity (local.get $old)))
    (if (i32.and
          (i32.le_u (local.get $size) (local.get $room))
          (i32.ge_u (local.get $size) (i32.shr_u (local.get $room) (i32.const 1))))
      (then (return (local.get $old))))
    (local.set $new (call $alloc (local.get $size) (i32.const %tag.bytes)))
    (memory.copy
      (local.get $new)
      (local.get $old)
      (select (local.get $old_size) (local.get $size)
        (i32.lt_u (local.get $old_size) (local.get $size))))
    (call $free (local.get $old))
    (local.get $new))

  ;;; Tasks
  ;;
  ;; A fiber runs code that can wait. While it waits, its frames are on the heap: each
  ;; refers to its caller's, and the last one, the leaf, to what the fiber waits for.
  ;; `emit/suspend.rs` describes frames and makes the code that uses them.
  ;;
  ;; A fiber's block ends with the result of its code, which takes the place that this has in
  ;; a frame. So the address of a frame in the block is given as the one of the code's caller.
  ;;
  ;; A scope owns fibers, and stops those that are left when it is closed. A root has all fibers
  ;; that a call of an async export started, and begins with their scope. A session has one root.

  (func $fiber_block (export "fiber_block") (param $size i32) (param $tag i32) (result i32)
    (local $block i32)
    (local.set $block (call $alloc (local.get $size) (local.get $tag)))
    (memory.fill (local.get $block) (i32.const 0) (local.get $size))
    (local.get $block))

  ;; Remembers which fiber waits for a call. The handles of calls are small numbers.
  (func $fiber_await (export "fiber_await") (param $handle i32) (param $fiber i32)
    (local $table i32) (local $new i32) (local $size i32) (local $at i32)
    (local.set $table (i32.load (i32.const %state.waits)))
    (local.set $at (i32.add (i32.const %waits.first) (i32.shl (local.get $handle) (i32.const 2))))
    (local.set $size
      (if (result i32) (local.get $table)
        (then (call $capacity (local.get $table))) (else (i32.const 0))))
    (if (i32.ge_u (local.get $at) (local.get $size))
      (then
        (local.set $new
          (call $fiber_block
            (i32.shl (i32.add (local.get $at) (i32.const 4)) (i32.const 1)) (i32.const %tag.waits)))
        (if (local.get $table)
          (then
            (memory.copy (local.get $new) (local.get $table) (local.get $size))
            (call $free (local.get $table))))
        ;; Clear what the block has more than was asked for.
        (local.set $size (i32.shl (i32.add (local.get $at) (i32.const 4)) (i32.const 1)))
        (memory.fill
          (i32.add (local.get $new) (local.get $size))
          (i32.const 0)
          (i32.sub (call $capacity (local.get $new)) (local.get $size)))
        (local.set $table (local.get $new))
        (i32.store (i32.const %state.waits) (local.get $table))))
    (i32.store offset=%waits.count
      (local.get $table)
      (i32.add (i32.load offset=%waits.count (local.get $table)) (i32.const 1)))
    (i32.store (i32.add (local.get $table) (local.get $at)) (local.get $fiber)))

  (func $fiber_awaited (export "fiber_awaited") (param $handle i32)
    (local $table i32)
    (local.set $table (i32.load (i32.const %state.waits)))
    (i32.store
      (i32.add
        (local.get $table)
        (i32.add (i32.const %waits.first) (i32.shl (local.get $handle) (i32.const 2))))
      (i32.const 0))
    (i32.store offset=%waits.count
      (local.get $table)
      (i32.sub (i32.load offset=%waits.count (local.get $table)) (i32.const 1)))
    (if (i32.eqz (i32.load offset=%waits.count (local.get $table)))
      (then
        (i32.store (i32.const %state.waits) (i32.const 0))
        (call $free (local.get $table)))))

  (func $fiber_set (export "fiber_set") (param $root i32) (result i32)
    (if (i32.eqz (i32.load offset=%root.set (local.get $root)))
      (then (i32.store offset=%root.set (local.get $root) (call $set_new))))
    (i32.load offset=%root.set (local.get $root)))

  ;; Makes a fiber that belongs to a scope.
  (func $fiber_new (export "fiber_new")
    (param $size i32) (param $root i32) (param $scope i32) (result i32)
    (local $fiber i32)
    (local.set $fiber
      (call $fiber_block
        (i32.add (i32.const %fiber.result) (local.get $size))
        (i32.const %tag.fiber)))
    (i32.store offset=%fiber.root (local.get $fiber) (local.get $root))
    (i32.store offset=%fiber.opened (local.get $fiber) (local.get $scope))
    (call $fiber_link (local.get $fiber) (local.get $scope))
    (local.get $fiber))

  (func $fiber_link (export "fiber_link") (param $fiber i32) (param $scope i32)
    (local $next i32)
    (local.set $next (i32.load offset=%scope.first (local.get $scope)))
    (i32.store offset=%fiber.scope (local.get $fiber) (local.get $scope))
    (i32.store offset=%fiber.next (local.get $fiber) (local.get $next))
    (i32.store offset=%fiber.before (local.get $fiber) (i32.const 0))
    (if (local.get $next)
      (then (i32.store offset=%fiber.before (local.get $next) (local.get $fiber))))
    (i32.store offset=%scope.first (local.get $scope) (local.get $fiber)))

  (func $fiber_unlink (export "fiber_unlink") (param $fiber i32)
    (local $next i32) (local $before i32)
    (local.set $next (i32.load offset=%fiber.next (local.get $fiber)))
    (local.set $before (i32.load offset=%fiber.before (local.get $fiber)))
    (if (local.get $next)
      (then (i32.store offset=%fiber.before (local.get $next) (local.get $before))))
    (if (local.get $before)
      (then (i32.store offset=%fiber.next (local.get $before) (local.get $next)))
      (else
        (i32.store offset=%scope.first
          (i32.load offset=%fiber.scope (local.get $fiber))
          (local.get $next)))))

  ;; Starts a call of an async export, or a form of a session. Returns the fiber for it.
  (func (export "fiber_start") (param $size i32) (param $done i32) (param $session i32)
    (result i32)
    (local $root i32) (local $fiber i32)
    (if (local.get $session) (then (local.set $root (call $context_get))))
    (if (i32.eqz (local.get $root))
      (then
        (local.set $root (call $fiber_block (i32.const %root.length) (i32.const %tag.root)))
        (i32.store offset=%root.is_session (local.get $root) (local.get $session))
        (call $context_set (local.get $root))))
    (local.set $fiber (call $fiber_new (local.get $size) (local.get $root) (local.get $root)))
    (i32.store offset=%fiber.done (local.get $fiber) (local.get $done))
    (i32.store offset=%root.main (local.get $root) (local.get $fiber))
    (i32.store (i32.const %state.fiber) (local.get $fiber))
    (i32.store (i32.const %state.root) (local.get $root))
    (local.get $fiber))

  ;; What follows the first run of that fiber. Returns what the export does.
  (func (export "fiber_started") (param $fiber i32) (param $leaf i32) (result i32)
    (local $root i32)
    (local.set $root (i32.load offset=%fiber.root (local.get $fiber)))
    (i32.store (i32.const %state.fiber) (i32.const 0))
    (call $fiber_settle (local.get $fiber) (local.get $leaf))
    (call $fiber_proceed (local.get $root)))

  ;; Ends a fiber's run: it is done, or it waits.
  (func $fiber_settle (export "fiber_settle") (param $fiber i32) (param $leaf i32)
    (local $root i32) (local $subtask i32)
    (local.set $root (i32.load offset=%fiber.root (local.get $fiber)))
    (if (i32.eqz (local.get $leaf))
      (then
        (if (i32.eq (local.get $fiber) (i32.load offset=%root.main (local.get $root)))
          (then
            (i32.store offset=%root.main (local.get $root) (i32.const 0))
            (if (i32.load offset=%fiber.done (local.get $fiber))
              (then
                ;; A stream in the result can need a task that goes on.
                (i32.store (i32.const %state.fiber) (local.get $fiber))
                (call_indirect (param i32)
                  (local.get $fiber)
                  (i32.load offset=%fiber.done (local.get $fiber)))
                (i32.store (i32.const %state.fiber) (i32.const 0)))
              (else
                (call $fiber_unlink (local.get $fiber))
                (i32.store (i32.const %state.finished) (local.get $fiber))
                (return)))))
        (call $fiber_unlink (local.get $fiber))
        (call $free (local.get $fiber))
        (return)))
    (i32.store offset=%fiber.leaf (local.get $fiber) (local.get $leaf))
    (local.set $subtask (i32.load offset=%leaf.subtask (local.get $leaf)))
    (if (local.get $subtask)
      (then
        (call $fiber_await (local.get $subtask) (local.get $fiber))
        (call $set_join (local.get $subtask) (call $fiber_set (local.get $root)))))
    (if (i32.and (i32.load offset=%fiber.state (local.get $fiber)) (i32.const %fiber.stopping))
      (then (call $fiber_stop (local.get $fiber)))))

  ;; Takes over the streams and futures in the result of a call.
  (func $fiber_take (export "fiber_take") (param $leaf i32)
    (if (i32.load offset=%leaf.subtask (local.get $leaf))
      (then
        (if (i32.load offset=%leaf.take_result (local.get $leaf))
          (then
            (call_indirect (param i32)
              (local.get $leaf)
              (i32.load offset=%leaf.take_result (local.get $leaf))))))))

  ;; Drops the arguments of a call. The function for that can leave another one.
  (func $fiber_drop_args (export "fiber_drop_args") (param $leaf i32)
    (local $drop i32)
    (local.set $drop (i32.load offset=%leaf.drop_args (local.get $leaf)))
    (if (local.get $drop)
      (then
        (i32.store offset=%leaf.drop_args (local.get $leaf) (i32.const 0))
        (call_indirect (param i32) (local.get $leaf) (local.get $drop)))))

  ;; Frees all that belongs to a call that is over, returning the caller's frame.
  (func $fiber_end_leaf (export "fiber_end_leaf") (param $leaf i32) (result i32)
    (local $parent i32)
    (if (i32.load offset=%leaf.subtask (local.get $leaf))
      (then (call $subtask_drop (i32.load offset=%leaf.subtask (local.get $leaf)))))
    (call $fiber_drop_args (local.get $leaf))
    ;; What the call borrowed.
    (call $fiber_drop_args (local.get $leaf))
    (local.set $parent (i32.load offset=%leaf.parent (local.get $leaf)))
    (call $free (local.get $leaf))
    (local.get $parent))

  ;; Takes a call out of its set, without which it can't be cancelled or dropped.
  (func $fiber_leave_set (export "fiber_leave_set") (param $leaf i32)
    (if (i32.load offset=%leaf.subtask (local.get $leaf))
      (then
        (call $fiber_awaited (i32.load offset=%leaf.subtask (local.get $leaf)))
        (call $set_join (i32.load offset=%leaf.subtask (local.get $leaf)) (i32.const 0)))))

  ;; Continues a fiber whose leaf is done, function by function.
  (func $fiber_resume (export "fiber_resume") (param $fiber i32)
    (local $frame i32) (local $parent i32) (local $leaf i32)
    (local.set $leaf (i32.load offset=%fiber.leaf (local.get $fiber)))
    (i32.store offset=%fiber.leaf (local.get $fiber) (i32.const 0))
    (call $fiber_leave_set (local.get $leaf))
    (call $fiber_take (local.get $leaf))
    (local.set $frame (call $fiber_end_leaf (local.get $leaf)))
    (i32.store (i32.const %state.fiber) (local.get $fiber))
    (local.set $leaf (i32.const 0))
    (block $end
      (loop $frames
        (i32.store offset=%fiber.running (local.get $fiber) (local.get $frame))
        (br_if $end
          (i32.eq (local.get $frame) (i32.add (local.get $fiber) (i32.const %fiber.frame))))
        ;; It is freed when it is done.
        (local.set $parent (i32.load offset=%frame.parent (local.get $frame)))
        (local.set $leaf
          (call_indirect (param i32) (result i32)
            (local.get $frame)
            (i32.load offset=%frame.resume (local.get $frame))))
        (br_if $end (local.get $leaf))
        (local.set $frame (local.get $parent))
        (br $frames)))
    (i32.store (i32.const %state.fiber) (i32.const 0))
    (call $fiber_settle (local.get $fiber) (local.get $leaf)))

  ;; Cancels a fiber, which must wait. No fiber is the current one meanwhile. One that runs is
  ;; stopped when it waits next.
  (func $fiber_stop (export "fiber_stop") (param $fiber i32)
    (local $leaf i32) (local $frame i32) (local $parent i32) (local $root i32)
    (local $before i32) (local $state i32) (local $current i32)
    (local.set $leaf (i32.load offset=%fiber.leaf (local.get $fiber)))
    (if (i32.eqz (local.get $leaf))
      (then
        (i32.store offset=%fiber.state
          (local.get $fiber)
          (i32.or (i32.load offset=%fiber.state (local.get $fiber)) (i32.const %fiber.stopping)))
        (return)))
    (i32.store offset=%fiber.leaf (local.get $fiber) (i32.const 0))
    ;; What its values do when they are dropped can depend on this.
    (local.set $current (i32.load (i32.const %state.fiber)))
    (i32.store (i32.const %state.fiber) (i32.const 0))
    (local.set $root (i32.load offset=%fiber.root (local.get $fiber)))
    (if (i32.and (i32.load offset=%fiber.state (local.get $fiber)) (i32.const %fiber.ready))
      (then
        ;; It isn't ready any more.
        (if (i32.eq (i32.load offset=%root.first_ready (local.get $root)) (local.get $fiber))
          (then
            (i32.store offset=%root.first_ready
              (local.get $root)
              (i32.load offset=%fiber.next_ready (local.get $fiber))))
          (else
            (local.set $before (i32.load offset=%root.first_ready (local.get $root)))
            (loop $find
              (if (i32.ne
                    (i32.load offset=%fiber.next_ready (local.get $before))
                    (local.get $fiber))
                (then
                  (local.set $before (i32.load offset=%fiber.next_ready (local.get $before)))
                  (br $find))))
            (i32.store offset=%fiber.next_ready
              (local.get $before)
              (i32.load offset=%fiber.next_ready (local.get $fiber)))))
        (if (i32.eq (i32.load offset=%root.last_ready (local.get $root)) (local.get $fiber))
          (then (i32.store offset=%root.last_ready (local.get $root) (local.get $before))))))
    (if (i32.load offset=%leaf.subtask (local.get $leaf))
      (then
        (call $fiber_leave_set (local.get $leaf))
        (local.set $state (call $subtask_cancel (i32.load offset=%leaf.subtask (local.get $leaf))))
        (if (i32.eq (local.get $state) (i32.const 3))
          (then (i32.store offset=%leaf.not_started (local.get $leaf) (i32.const 1))))
        ;; It may have been done before it could be cancelled.
        (if (i32.eq (local.get $state) (i32.const 2))
          (then
            (call $fiber_take (local.get $leaf))
            (if (i32.load offset=%leaf.drop_result (local.get $leaf))
              (then
                (call_indirect (param i32)
                  (local.get $leaf)
                  (i32.load offset=%leaf.drop_result (local.get $leaf)))))))))
    (local.set $frame (call $fiber_end_leaf (local.get $leaf)))
    (block $end
      (loop $frames
        (br_if $end
          (i32.eq (local.get $frame) (i32.add (local.get $fiber) (i32.const %fiber.frame))))
        (local.set $parent (i32.load offset=%frame.parent (local.get $frame)))
        (call_indirect
          (param i32)
          (local.get $frame)
          (i32.load offset=%frame.cancel (local.get $frame)))
        (local.set $frame (local.get $parent))
        (br $frames)))
    (if (i32.eq (local.get $fiber) (i32.load offset=%root.main (local.get $root)))
      (then (i32.store offset=%root.main (local.get $root) (i32.const 0))))
    (call $fiber_unlink (local.get $fiber))
    (call $free (local.get $fiber))
    (i32.store (i32.const %state.fiber) (local.get $current)))

  ;; The same where `binding` can be used: what the fiber still does sees what it has bound.
  (func (export "fiber_stop_bound") (param $fiber i32)
    (local $outer i32)
    (local.set $outer (i32.load (i32.const %state.stopped)))
    (i32.store (i32.const %state.stopped) (local.get $fiber))
    (call $fiber_stop (local.get $fiber))
    (i32.store (i32.const %state.stopped) (local.get $outer)))

  ;; The address of the word that refers to what `binding` has bound here.
  (func (export "bound_place") (result i32)
    (local $fiber i32)
    (local.set $fiber (i32.load (i32.const %state.fiber)))
    (if (i32.eqz (local.get $fiber))
      (then
        (local.set $fiber (i32.load (i32.const %state.stopped)))
        (if (i32.eqz (local.get $fiber)) (then (return (i32.const %state.bound))))))
    (i32.add (local.get $fiber) (i32.const %fiber.bound)))

  ;; Runs the fibers that are ready until all wait. Returns what the root's export and its
  ;; callback do. For a session, that is 1 once the form is done.
  (func $fiber_proceed (export "fiber_proceed") (param $root i32) (result i32)
    (local $fiber i32) (local $session i32)
    (i32.store (i32.const %state.root) (local.get $root))
    (loop $ready
      (local.set $fiber (i32.load offset=%root.first_ready (local.get $root)))
      (if (local.get $fiber)
        (then
          (i32.store offset=%root.first_ready
            (local.get $root)
            (i32.load offset=%fiber.next_ready (local.get $fiber)))
          (i32.store offset=%fiber.state
            (local.get $fiber)
            (i32.and
              (i32.load offset=%fiber.state (local.get $fiber))
              (i32.const %fiber.not_ready)))
          (call $fiber_resume (local.get $fiber))
          (br $ready))))
    (i32.store (i32.const %state.root) (i32.const 0))
    (local.set $session (i32.load offset=%root.is_session (local.get $root)))
    (if (i32.eqz (i32.load offset=%scope.first (local.get $root)))
      (then
        (call $fiber_signalled (local.get $root))
        (if (i32.load offset=%root.set (local.get $root))
          (then (call $set_drop (i32.load offset=%root.set (local.get $root)))))
        (if (local.get $session) (then (call $context_set (i32.const 0))))
        (call $free (local.get $root))
        (return (local.get $session))))
    (if (i32.and (local.get $session) (i32.eqz (i32.load offset=%root.main (local.get $root))))
      (then (return (i32.const 1))))
    (i32.or
      (i32.shl (call $fiber_set (local.get $root)) (i32.const 4))
      (i32.const 2)))

  ;; Drops the future that woke a root.
  (func $fiber_signalled (export "fiber_signalled") (param $root i32)
    (if (i32.load offset=%root.reader (local.get $root))
      (then
        (call $set_join (i32.load offset=%root.reader (local.get $root)) (i32.const 0))
        (call $future_drop_reader (i32.load offset=%root.reader (local.get $root)))
        (call $future_drop_writer (i32.load offset=%root.writer (local.get $root)))
        (i32.store offset=%root.reader (local.get $root) (i32.const 0)))))

  ;; Tells the root of the current call about an event.
  (func (export "fiber_deliver") (param $event i32) (param $handle i32) (param $state i32)
    (result i32)
    (local $root i32) (local $fiber i32) (local $unfinished i32)
    (local.set $root (call $context_get))
    (i32.store (i32.const %state.root) (local.get $root))
    ;; The caller cancelled the call.
    (if (i32.eq (local.get $event) (i32.const 6))
      (then
        (local.set $unfinished (i32.load offset=%root.main (local.get $root)))
        (loop $fibers
          (local.set $fiber (i32.load offset=%scope.first (local.get $root)))
          (loop $skip
            (if (local.get $fiber)
              (then
                (if (i32.and
                      (i32.load offset=%fiber.state (local.get $fiber))
                      (i32.const %fiber.goes_on))
                  (then
                    (local.set $fiber (i32.load offset=%fiber.next (local.get $fiber)))
                    (br $skip)))
                (call $fiber_stop (local.get $fiber))
                (br $fibers)))))
        (if (local.get $unfinished) (then (call $task_cancel)))
        (return (call $fiber_proceed (local.get $root)))))
    (if (i32.and
          (i32.ge_u (local.get $event) (i32.const 2))
          (i32.le_u (local.get $event) (i32.const 5)))
      (then
        (if (i32.eq (local.get $handle) (i32.load offset=%root.reader (local.get $root)))
          ;; Another root woke a fiber of this one.
          (then (call $fiber_signalled (local.get $root)))
          (else (call $fiber_happened (local.get $handle) (local.get $state))))))
    (if (i32.eq (local.get $event) (i32.const 1))
      (then
        (local.set $fiber
          (i32.load
            (i32.add
              (i32.load (i32.const %state.waits))
              (i32.add (i32.const %waits.first) (i32.shl (local.get $handle) (i32.const 2))))))
        (if (i32.eq (local.get $state) (i32.const 2))
          (then (call $fiber_resume (local.get $fiber)))
          (else
            ;; A call that has only started no longer needs its arguments.
            (call $fiber_drop_args (i32.load offset=%fiber.leaf (local.get $fiber)))))))
    (call $fiber_proceed (local.get $root)))

  ;; Asks for the result of an operation on a stream or future, given its handle and a block
  ;; that begins with the fiber that waits for it. The result is put after that. In the
  ;; table, the lowest bit tells such a block from a fiber.
  (func (export "fiber_watch") (param $event i32) (param $handle i32)
    (call $fiber_await
      (local.get $handle)
      (i32.or (local.get $event) (i32.const %waits.is_event)))
    (call $set_join
      (local.get $handle)
      (call $fiber_set
        (i32.load offset=%fiber.root (i32.load offset=%waits.event_fiber (local.get $event))))))

  (func $fiber_unwatch (export "fiber_unwatch") (param $handle i32)
    (call $fiber_awaited (local.get $handle))
    (call $set_join (local.get $handle) (i32.const 0)))

  ;; Hands over such a result.
  (func $fiber_happened (export "fiber_happened") (param $handle i32) (param $result i32)
    (local $event i32)
    (local.set $event
      (i32.sub
        (i32.load
          (i32.add
            (i32.load (i32.const %state.waits))
            (i32.add (i32.const %waits.first) (i32.shl (local.get $handle) (i32.const 2)))))
        (i32.const %waits.is_event)))
    (call $fiber_unwatch (local.get $handle))
    (i32.store offset=%waits.event_result (local.get $event) (local.get $result))
    (call $fiber_ready (i32.load offset=%waits.event_fiber (local.get $event))))

  ;; Stops the form that a session runs.
  (func (export "fiber_interrupt") (result i32)
    (local $root i32)
    (local.set $root (call $context_get))
    (i32.store (i32.const %state.root) (local.get $root))
    (if (i32.load offset=%root.main (local.get $root))
      (then (call $fiber_stop (i32.load offset=%root.main (local.get $root)))))
    (call $fiber_proceed (local.get $root)))

  ;; Runs a function, given as its index in the table and its environment, in a fiber of
  ;; the current scope until it waits.
  (func (export "fiber_spawn") (param $function i32) (param $environment i32)
    (call $fiber_launch
      (local.get $function)
      (local.get $environment)
      (i32.load offset=%fiber.opened (i32.load (i32.const %state.fiber)))
      (i32.const 0)))

  ;; The same in the scope of the root, for what goes on when the call is cancelled.
  (func (export "fiber_spawn_root") (param $function i32) (param $environment i32)
    (call $fiber_launch
      (local.get $function)
      (local.get $environment)
      (i32.load offset=%fiber.root (i32.load (i32.const %state.fiber)))
      (i32.const %fiber.goes_on)))

  (func $fiber_launch (export "fiber_launch")
    (param $function i32) (param $environment i32) (param $scope i32) (param $flags i32)
    (local $before i32) (local $fiber i32) (local $leaf i32)
    (local.set $before (i32.load (i32.const %state.fiber)))
    (local.set $fiber
      (call $fiber_new
        (i32.const 0)
        (i32.load offset=%fiber.root (local.get $before))
        (local.get $scope)))
    (i32.store offset=%fiber.state (local.get $fiber) (local.get $flags))
    (i32.store (i32.const %state.fiber) (local.get $fiber))
    (local.set $leaf
      (call_indirect (param i32 i32) (result i32)
        (local.get $environment)
        (i32.add (local.get $fiber) (i32.const %fiber.frame))
        (local.get $function)))
    (i32.store (i32.const %state.fiber) (local.get $before))
    (call $fiber_settle (local.get $fiber) (local.get $leaf)))

  (func (export "fiber_current") (result i32) (i32.load (i32.const %state.fiber)))

  ;; Whether the current fiber is one, or belongs to a scope that it opened, or that a
  ;; fiber in such a scope did.
  (func (export "fiber_within") (param $of i32) (result i32)
    (local $fiber i32)
    (local.set $fiber (i32.load (i32.const %state.fiber)))
    (block $end
      (loop $fibers
        (br_if $end (i32.eqz (local.get $fiber)))
        (if (i32.eq (local.get $fiber) (local.get $of)) (then (return (i32.const 1))))
        (local.set $fiber
          (i32.load offset=%scope.opener
            (i32.load offset=%fiber.scope (local.get $fiber))))
        (br $fibers)))
    (i32.const 0))

  ;; Makes a function's fiber wait until `fiber_wake`.
  (func (export "fiber_park") (param $parent i32) (result i32)
    (local $leaf i32)
    (local.set $leaf (call $fiber_block (i32.const %leaf.parked) (i32.const %tag.parked)))
    (i32.store offset=%leaf.parent (local.get $leaf) (local.get $parent))
    (local.get $leaf))

  (func (export "fiber_wake") (param $fiber i32)
    (local $root i32)
    (local.set $root (i32.load offset=%fiber.root (local.get $fiber)))
    (call $fiber_ready (local.get $fiber))
    (if (i32.and
          (i32.ne (local.get $root) (i32.load (i32.const %state.root)))
          (i32.eqz (i32.load offset=%root.is_session (local.get $root))))
      (then
        (if (i32.and (i32.load offset=%fiber.state (local.get $fiber)) (i32.const %fiber.ready))
          (then (call $fiber_signal (local.get $root)))))))

  ;; Lets a fiber that waits go on when its root runs next.
  (func $fiber_ready (export "fiber_ready") (param $fiber i32)
    (local $leaf i32) (local $root i32)
    (local.set $leaf (i32.load offset=%fiber.leaf (local.get $fiber)))
    (if (i32.or
          (i32.eqz (local.get $leaf))
          (i32.and (i32.load offset=%fiber.state (local.get $fiber)) (i32.const %fiber.ready)))
      (then (return)))
    (local.set $root (i32.load offset=%fiber.root (local.get $fiber)))
    (i32.store offset=%fiber.state
      (local.get $fiber)
      (i32.or (i32.load offset=%fiber.state (local.get $fiber)) (i32.const %fiber.ready)))
    (i32.store offset=%fiber.next_ready (local.get $fiber) (i32.const 0))
    (if (i32.load offset=%root.first_ready (local.get $root))
      (then
        (i32.store offset=%fiber.next_ready
          (i32.load offset=%root.last_ready (local.get $root))
          (local.get $fiber)))
      (else (i32.store offset=%root.first_ready (local.get $root) (local.get $fiber))))
    (i32.store offset=%root.last_ready (local.get $root) (local.get $fiber)))

  ;; Makes the host call a root's callback, although none of its calls is done.
  (func $fiber_signal (export "fiber_signal") (param $root i32)
    (local $ends i64) (local $reader i32) (local $writer i32)
    (if (i32.load offset=%root.reader (local.get $root)) (then (return)))
    (local.set $ends (call $future_new))
    (local.set $reader (i32.wrap_i64 (local.get $ends)))
    (local.set $writer (i32.wrap_i64 (i64.shr_u (local.get $ends) (i64.const 32))))
    (i32.store offset=%root.reader (local.get $root) (local.get $reader))
    (i32.store offset=%root.writer (local.get $root) (local.get $writer))
    (drop (call $future_read (local.get $reader) (i32.const 0)))
    (call $set_join (local.get $reader) (call $fiber_set (local.get $root)))
    (drop (call $future_write (local.get $writer) (i32.const 0))))

  (func (export "fiber_open_scope") (result i32)
    (local $fiber i32) (local $scope i32)
    (local.set $fiber (i32.load (i32.const %state.fiber)))
    (local.set $scope (call $fiber_block (i32.const %scope.length) (i32.const %tag.scope)))
    (i32.store offset=%scope.outer
      (local.get $scope)
      (i32.load offset=%fiber.opened (local.get $fiber)))
    (i32.store offset=%scope.opener (local.get $scope) (local.get $fiber))
    (i32.store offset=%fiber.opened (local.get $fiber) (local.get $scope))
    (local.get $scope))

  ;; Makes the scope around one that is closed the one around what a fiber has opened.
  (func $fiber_forget_scope (export "fiber_forget_scope") (param $fiber i32) (param $scope i32)
    (local $at i32)
    ;; Where a scope or the fiber refers to the closed one.
    (local.set $at (i32.add (local.get $fiber) (i32.const %fiber.opened)))
    (loop $scopes
      (if (i32.ne (i32.load (local.get $at)) (local.get $scope))
        (then
          (local.set $at (i32.add (i32.load (local.get $at)) (i32.const %scope.outer)))
          (br $scopes))))
    (i32.store (local.get $at) (i32.load offset=%scope.outer (local.get $scope))))

  ;; Stops the fibers of a scope. Those that run belong to the one around it until they
  ;; can be stopped.
  (func (export "fiber_close_scope") (param $scope i32)
    (local $fiber i32)
    (loop $fibers
      (local.set $fiber (i32.load offset=%scope.first (local.get $scope)))
      (if (local.get $fiber)
        (then
          (if (i32.eqz (i32.load offset=%fiber.leaf (local.get $fiber)))
            (then
              (call $fiber_unlink (local.get $fiber))
              (call $fiber_link
                (local.get $fiber)
                (i32.load offset=%scope.outer (local.get $scope)))
              (call $fiber_forget_scope (local.get $fiber) (local.get $scope))))
          (call $fiber_stop (local.get $fiber))
          (br $fibers))))
    (i32.store offset=%fiber.opened
      (i32.load offset=%scope.opener (local.get $scope))
      (i32.load offset=%scope.outer (local.get $scope)))
    (call $free (local.get $scope)))

  ;; A guard calls a function and then another one, even if the first is cancelled or, in
  ;; a session, traps. It is a frame, and its result is followed by what it needs for that.
  (func (export "fiber_guard")
    (param $function i32) (param $environment i32)
    (param $after i32) (param $after_environment i32)
    (param $parent i32) (param $size i32) (param $resume i32) (param $cancel i32)
    (result i32)
    (local $guard i32) (local $end i32) (local $leaf i32) (local $fiber i32)
    (local.set $size (i32.and (i32.add (local.get $size) (i32.const 3)) (i32.const -4)))
    (local.set $guard
      (call $fiber_block
        (i32.add (local.get $size) (i32.const %guard.length))
        (i32.const %tag.guard)))
    (i32.store offset=%frame.resume (local.get $guard) (local.get $resume))
    (i32.store offset=%frame.cancel (local.get $guard) (local.get $cancel))
    (i32.store offset=%frame.parent (local.get $guard) (local.get $parent))
    (i32.store offset=%guard.size (local.get $guard) (local.get $size))
    (local.set $end (i32.add (local.get $guard) (local.get $size)))
    (i32.store offset=%guard.after (local.get $end) (local.get $after))
    (i32.store offset=%guard.after_environment (local.get $end) (local.get $after_environment))
    (local.set $fiber (i32.load (i32.const %state.fiber)))
    (i32.store offset=%guard.outer
      (local.get $end)
      (i32.load offset=%fiber.guard (local.get $fiber)))
    (i32.store offset=%guard.fiber (local.get $end) (local.get $fiber))
    (i32.store offset=%fiber.guard (local.get $fiber) (local.get $guard))
    (local.set $leaf
      (call_indirect (param i32 i32) (result i32)
        (local.get $environment)
        (local.get $guard)
        (local.get $function)))
    (if (local.get $leaf) (then (return (local.get $leaf))))
    (call $fiber_guard_resume (local.get $guard)))

  ;; Calls a guard's second function. The guard is the innermost of its fiber.
  (func $fiber_unguard (export "fiber_unguard") (param $guard i32) (param $fiber i32)
    (local $end i32)
    (local.set $end (i32.add (local.get $guard) (i32.load offset=%guard.size (local.get $guard))))
    (i32.store offset=%fiber.guard
      (local.get $fiber)
      (i32.load offset=%guard.outer (local.get $end)))
    (call_indirect (param i32)
      (i32.load offset=%guard.after_environment (local.get $end))
      (i32.load offset=%guard.after (local.get $end))))

  (func $fiber_guard_resume (export "fiber_guard_resume") (param $guard i32) (result i32)
    (call $fiber_unguard (local.get $guard) (i32.load (i32.const %state.fiber)))
    (memory.copy
      (i32.add (i32.load offset=%frame.parent (local.get $guard)) (i32.const %frame.result))
      (i32.add (local.get $guard) (i32.const %frame.result))
      (i32.load offset=%guard.size (local.get $guard)))
    (call $free (local.get $guard))
    (i32.const 0))

  (func (export "fiber_guard_cancel") (param $guard i32)
    (call $fiber_unguard
      (local.get $guard)
      (i32.load offset=%guard.fiber
        (i32.add (local.get $guard) (i32.load offset=%guard.size (local.get $guard)))))
    (call $free (local.get $guard)))

  ;; Stops a fiber whose call was lost with what ran it.
  (func (export "fiber_lost") (param $fiber i32) (param $root i32)
    (i32.store (i32.const %state.root) (local.get $root))
    (call $fiber_stop (local.get $fiber))
    (i32.store (i32.const %state.root) (i32.const 0)))

  ;; Forgets a fiber that trapped, after what its guards have to do. The session frees the
  ;; memory that this leaves.
  (func (export "fiber_bury") (param $fiber i32)
    (local $guard i32) (local $root i32)
    (local.set $root (i32.load offset=%fiber.root (local.get $fiber)))
    (i32.store (i32.const %state.fiber) (i32.const 0))
    (i32.store (i32.const %state.stopped) (local.get $fiber))
    (i32.store (i32.const %state.root) (local.get $root))
    (loop $guards
      (local.set $guard (i32.load offset=%fiber.guard (local.get $fiber)))
      (if (local.get $guard)
        (then
          (call $fiber_unguard (local.get $guard) (local.get $fiber))
          (br $guards))))
    (i32.store (i32.const %state.stopped) (i32.const 0))
    (call $fiber_unlink (local.get $fiber))
    (if (i32.eq (local.get $fiber) (i32.load offset=%root.main (local.get $root)))
      (then (i32.store offset=%root.main (local.get $root) (i32.const 0))))
    (i32.store (i32.const %state.root) (i32.const 0)))

  ;; Opens a stream to standard output, or to standard error. Returns the end that writes.
  (func (export "output_open") (param $is_error i32) (result i32)
    (local $ends i64) (local $reader i32)
    (local.set $ends (call $bytes_new))
    (local.set $reader (i32.wrap_i64 (local.get $ends)))
    ;; The future only tells why a stream ended.
    (if (local.get $is_error)
      (then (call $stderr_forget (call $stderr (local.get $reader))))
      (else (call $stdout_forget (call $stdout (local.get $reader)))))
    (i32.wrap_i64 (i64.shr_u (local.get $ends) (i64.const 32))))

  ;; These return what the canonical ABI does.
  (func (export "output_write") (param $items i32) (param $count i32) (param $writer i32)
    (result i32)
    (call $bytes_write (local.get $writer) (local.get $items) (local.get $count)))

  (func (export "output_close") (param $writer i32)
    (call $bytes_drop_writer (local.get $writer)))

  ;; Opens a stream from standard input.
  (func (export "input_open") (result i32)
    (local $ends i32) (local $reader i32)
    (local.set $ends (call $alloc (i32.const 8) (i32.const %tag.bytes)))
    (call $stdin (local.get $ends))
    (local.set $reader (i32.load (local.get $ends)))
    (call $stdin_forget (i32.load offset=4 (local.get $ends)))
    (call $free (local.get $ends))
    (local.get $reader))

  (func (export "input_read") (param $room i32) (param $none i32) (param $count i64)
    (param $reader i32) (result i32)
    (call $bytes_read
      (local.get $reader)
      (local.get $room)
      (i32.wrap_i64 (local.get $count))))

  (func (export "input_cancel") (param $reader i32) (result i32)
    (call $bytes_cancel_read (local.get $reader)))

  ;; Waits for what was started with a stream, while nothing else in the program goes on.
  (func (export "wait_here") (param $handle i32) (result i32)
    (call $fiber_ask (local.get $handle) (i32.const 1)))

  ;; The same without waiting. Returns -1 if there is no result yet.
  (func (export "poll_here") (param $handle i32) (result i32)
    (call $fiber_ask (local.get $handle) (i32.const 0)))

  (func $fiber_ask (export "fiber_ask") (param $handle i32) (param $waits i32) (result i32)
    (local $set i32) (local $event i32) (local $result i32)
    (local.set $set (call $set_new))
    (local.set $event (call $alloc (i32.const 8) (i32.const %tag.bytes)))
    (call $set_join (local.get $handle) (local.get $set))
    (local.set $result (i32.const -1))
    (if (if (result i32) (local.get $waits)
          (then (call $set_wait (local.get $set) (local.get $event)))
          (else (call $set_poll (local.get $set) (local.get $event))))
      (then (local.set $result (i32.load offset=4 (local.get $event)))))
    (call $free (local.get $event))
    (call $set_join (local.get $handle) (i32.const 0))
    (call $set_drop (local.get $set))
    (local.get $result))

  ;; Whether that is possible, which it is in async exports.
  (func (export "can_wait_here") (result i32)
    (i32.ne (i32.load (i32.const %state.root)) (i32.const 0)))

  ;; Only a session can do this.
  (func (export "stop_here") (param $text i32) (param $count i32)
    (unreachable))
)
