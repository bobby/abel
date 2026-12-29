;; The memory runtime. The compiler copies the functions a module needs into it.
;;
;; A block is an 8-byte header and a payload, both aligned to 8 bytes. Pointers refer
;; to the payload.
;;
;;   block + 0   size class
;;   block + 4   reference count, or unused if the block is free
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
  (func $alloc (export "alloc") (param $size i32) (result i32)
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
        (i32.store (i32.const 8) (i32.wrap_i64 (local.get $end)))
        (i32.store (local.get $block) (local.get $class))))
    (i32.store offset=4 (local.get $block) (i32.const 1))
    (i32.add (local.get $block) (i32.const 8)))

  ;; Makes a payload's block available again, whatever its count is.
  (func $free (export "free") (param $pointer i32)
    (local $block i32) (local $list i32)
    (local.set $block (i32.sub (local.get $pointer) (i32.const 8)))
    (local.set $list (i32.shl (i32.load (local.get $block)) (i32.const 2)))
    (i32.store (local.get $pointer) (i32.load (local.get $list)))
    (i32.store (local.get $list) (local.get $block)))

  ;; The canonical ABI's allocation function. A null `$old` allocates. Alignment is
  ;; never more than 8, which every payload has.
  (func (export "cabi_realloc")
    (param $old i32) (param $old_size i32) (param $align i32) (param $size i32)
    (result i32)
    (local $new i32)
    (if (i32.eqz (local.get $old)) (then (return (call $alloc (local.get $size)))))
    (if (i32.eq
          (call $class (local.get $size))
          (i32.load (i32.sub (local.get $old) (i32.const 8))))
      (then (return (local.get $old))))
    (local.set $new (call $alloc (local.get $size)))
    (memory.copy
      (local.get $new)
      (local.get $old)
      (select (local.get $old_size) (local.get $size)
        (i32.lt_u (local.get $old_size) (local.get $size))))
    (call $free (local.get $old))
    (local.get $new)))
