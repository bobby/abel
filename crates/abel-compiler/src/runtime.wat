;; The memory runtime. The compiler copies the functions a module needs into it.
;;
;; A block is an 8-byte header and a payload, both aligned to 8 bytes. Pointers refer
;; to the payload.
;;
;;   block + 0   size class (8 bits), and a tag naming the type of what is stored
;;   block + 4   reference count; 0 if the block is never freed, -1 if it is free
;;   block + 8   payload, or the next free block of the class
;;
;; Block sizes are powers of two and the sizes halfway between them: 16, 24, 32, 48,
;; 64... Class 2k holds blocks of 3 * 2^(k-1) bytes, and class 2k+1 blocks of 2^(k+1).
;; Freed blocks go on their class's list and are never split or joined.
;;
;; All state is in the first 256 bytes of memory, so that every module of a session
;; can share it:
;;
;;   8           end of the memory handed out so far
;;   16          the header of the empty block, whose address, 24, stands for every
;;               empty string, array and environment that isn't allocated
;;   4 * class   first free block of the class, or 0 (classes 7 to 61)
(module
  (memory (export "memory") 1)
  (data (i32.const 8) "\00\01\00\00")

  ;; The class of a block with room for `size` bytes.
  (func $class (param $size i32) (result i32)
    (local $k i32)
    (if (i32.gt_u (local.get $size) (i32.const 0x7ffffff8)) (then (unreachable)))
    (if (i32.lt_u (local.get $size) (i32.const 8)) (then (local.set $size (i32.const 8))))
    (local.set $size (i32.add (local.get $size) (i32.const 8)))
    (local.set $k
      (i32.sub (i32.const 31) (i32.clz (i32.sub (local.get $size) (i32.const 1)))))
    (i32.add
      (i32.shl (local.get $k) (i32.const 1))
      (i32.gt_u
        (local.get $size)
        (i32.shl (i32.const 3) (i32.sub (local.get $k) (i32.const 1))))))

  ;; Returns a payload of at least `size` bytes with a count of one. The contents are
  ;; whatever was there before.
  (func $alloc (export "alloc") (param $size i32) (param $tag i32) (result i32)
    (local $class i32) (local $list i32) (local $block i32) (local $end i64)
    (local.set $class (call $class (local.get $size)))
    (local.set $list (i32.shl (local.get $class) (i32.const 2)))
    (local.set $block (i32.load (local.get $list)))
    (if (local.get $block)
      (then (i32.store (local.get $list) (i32.load offset=8 (local.get $block))))
      (else
        (local.set $block (i32.load (i32.const 8)))
        (local.set $end
          (i64.add
            (i64.extend_i32_u (local.get $block))
            (i64.shl
              (select (i64.const 4) (i64.const 3)
                (i32.and (local.get $class) (i32.const 1)))
              (i64.extend_i32_u
                (i32.sub (i32.shr_u (local.get $class) (i32.const 1)) (i32.const 1))))))
        ;; The end itself must be a valid address.
        (if (i64.gt_u (local.get $end) (i64.const 0xffffffff)) (then (unreachable)))
        (if (i64.gt_u
              (local.get $end)
              (i64.shl (i64.extend_i32_u (memory.size)) (i64.const 16)))
          (then
            (if (i32.eq
                  (memory.grow
                    (i32.sub
                      (i32.wrap_i64
                        (i64.shr_u
                          (i64.add (local.get $end) (i64.const 0xffff))
                          (i64.const 16)))
                      (memory.size)))
                  (i32.const -1))
              (then (unreachable)))))
        (i32.store (i32.const 8) (i32.wrap_i64 (local.get $end)))))
    (i32.store
      (local.get $block)
      (i32.or (local.get $class) (i32.shl (local.get $tag) (i32.const 8))))
    (i32.store offset=4 (local.get $block) (i32.const 1))
    (i32.add (local.get $block) (i32.const 8)))

  ;; Makes a payload's block available again, whatever its count is.
  (func $free (export "free") (param $pointer i32)
    (local $block i32) (local $list i32)
    (local.set $block (i32.sub (local.get $pointer) (i32.const 8)))
    (local.set $list (i32.shl (i32.load8_u (local.get $block)) (i32.const 2)))
    (i32.store offset=4 (local.get $block) (i32.const -1))
    (i32.store (local.get $pointer) (i32.load (local.get $list)))
    (i32.store (local.get $list) (local.get $block)))

  ;; Allocates `count` items of `size` bytes. No bytes need no block.
  (func (export "alloc_items") (param $count i32) (param $size i32) (param $tag i32)
    (result i32)
    (local $total i64)
    (local.set $total
      (i64.mul (i64.extend_i32_u (local.get $count)) (i64.extend_i32_u (local.get $size))))
    (if (i64.eqz (local.get $total)) (then (return (i32.const 24))))
    (if (i64.gt_u (local.get $total) (i64.const 0x7ffffff8)) (then (unreachable)))
    (call $alloc (i32.wrap_i64 (local.get $total)) (local.get $tag)))

  ;; How many bytes a payload has room for.
  (func $capacity (export "capacity") (param $pointer i32) (result i32)
    (local $class i32)
    (local.set $class (i32.load8_u (i32.sub (local.get $pointer) (i32.const 8))))
    (i32.sub
      (i32.shl
        (select (i32.const 4) (i32.const 3) (i32.and (local.get $class) (i32.const 1)))
        (i32.sub (i32.shr_u (local.get $class) (i32.const 1)) (i32.const 1)))
      (i32.const 8)))

  (func $retain (export "retain") (param $pointer i32)
    (local $count i32)
    (local.set $count (i32.load (i32.sub (local.get $pointer) (i32.const 4))))
    (if (local.get $count)
      (then
        (i32.store
          (i32.sub (local.get $pointer) (i32.const 4))
          (i32.add (local.get $count) (i32.const 1))))))

  ;; Gives up a reference. Returns 1 if it was the last one: the caller must then
  ;; release what the payload refers to and free it.
  (func $release (export "release") (param $pointer i32) (result i32)
    (local $count i32)
    (local.set $count (i32.load (i32.sub (local.get $pointer) (i32.const 4))))
    (if (i32.eq (local.get $count) (i32.const 1)) (then (return (i32.const 1))))
    (if (local.get $count)
      (then
        (i32.store
          (i32.sub (local.get $pointer) (i32.const 4))
          (i32.sub (local.get $count) (i32.const 1)))))
    (i32.const 0))

  ;; Gives up a reference to a payload that refers to nothing itself.
  (func (export "drop") (param $pointer i32)
    (if (call $release (local.get $pointer)) (then (call $free (local.get $pointer)))))

  ;; Checked builds use these instead. They overwrite freed memory, and trap when a
  ;; freed block is used.
  (func $check (export "check") (param $pointer i32)
    (if (i32.eq
          (i32.load (i32.sub (local.get $pointer) (i32.const 4)))
          (i32.const -1))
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

  ;; Strings are UTF-8, so comparing bytes also orders characters.
  ;; Adds a value to a hash. The low half of the result depends on every bit.
  (func $mix (export "mix") (param $hash i64) (param $value i64) (result i64)
    (local.set $hash
      (i64.mul
        (i64.xor (local.get $hash) (local.get $value))
        (i64.const 0x9e3779b97f4a7c15)))
    (i64.xor (local.get $hash) (i64.shr_u (local.get $hash) (i64.const 32))))

  (func (export "mix_bytes")
    (param $hash i64) (param $a i32) (param $size i32) (result i64)
    (local.set $hash (call $mix (local.get $hash) (i64.extend_i32_u (local.get $size))))
    (block $rest
      (loop $words
        (br_if $rest (i32.lt_u (local.get $size) (i32.const 8)))
        (local.set $hash (call $mix (local.get $hash) (i64.load align=1 (local.get $a))))
        (local.set $a (i32.add (local.get $a) (i32.const 8)))
        (local.set $size (i32.sub (local.get $size) (i32.const 8)))
        (br $words)))
    (loop $bytes
      (if (i32.eqz (local.get $size)) (then (return (local.get $hash))))
      (local.set $hash (call $mix (local.get $hash) (i64.load8_u (local.get $a))))
      (local.set $a (i32.add (local.get $a) (i32.const 1)))
      (local.set $size (i32.sub (local.get $size) (i32.const 1)))
      (br $bytes))
    (unreachable))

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
    (if (i32.gt_u (local.get $a) (i32.const 0x7ffffff8)) (then (unreachable)))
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
    (if (i64.gt_u (local.get $size) (i64.const 0x7ffffff8)) (then (unreachable)))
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
    (local $new i32) (local $header i32)
    (if (i32.eqz (local.get $old))
      (then (return (call $alloc (local.get $size) (i32.const 1)))))
    (local.set $header (i32.load (i32.sub (local.get $old) (i32.const 8))))
    (if (i32.eq
          (call $class (local.get $size))
          (i32.and (local.get $header) (i32.const 0xff)))
      (then (return (local.get $old))))
    (local.set $new
      (call $alloc (local.get $size) (i32.shr_u (local.get $header) (i32.const 8))))
    (memory.copy
      (local.get $new)
      (local.get $old)
      (select (local.get $old_size) (local.get $size)
        (i32.lt_u (local.get $old_size) (local.get $size))))
    (call $free (local.get $old))
    (local.get $new)))
