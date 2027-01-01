**No confirmed defects in this delta partition.**

That verdict is weaker than it sounds: three items could not be closed because the deciding lines sit outside the diff. Items 1 and 2 would be silent wrong-digest bugs if the unseen code is as I describe, so I would not sign off until they are checked.

## Open items (unconfirmed; each needs one out-of-diff check)

### 1. `src/many.rs` ~L90–100: new SME2 fast path discards the kernel's result and removes the 128-message bound

> `let _ = unsafe { crate::sme2::hash_block_run(run, key, flags | CHUNK_START | CHUNK_END | ROOT, outputs.as_flattened_mut()) };`
> `return;`

- **Why it is suspicious:** `self_test.rs` treats the sibling `hash_run` result as "SME2 actually ran" (`sme2_verified`), and its own comment says the SME2 kernel can decline "due to an unexpected SVL or TPIDR2 state". Something must fall back to NEON on a decline.
- **Check (a):** is that fallback inside `sme2::hash_block_run`, or in `many::hash_run` around it? If it is in `hash_run`, the new path returns with `outputs` unwritten.
- **Trigger if so:** SME2 host, `hash_many` or `TreeHasher::hash_many` over 16 or more 64-byte messages, on a call where the kernel declines (for example non-zero `TPIDR2_EL0`). The caller gets stale digests.
- **Check (b):** the kernel previously received at most `TABLE = 128` messages per call and now receives `outputs.len()` unbounded. Confirm that its count register width, any `TABLE`-sized scratch, and the accepted Z3/Lean precondition do not assume 128 or fewer.
- **Check (c):** startup self-test still goes through `hash_run`, so the production route for 16 or more one-block messages is no longer the self-tested one.
- **Severity if (a) or (b) holds:** Critical.
- **Minimal fix:** `if unsafe { hash_block_run(..) } { return; }` and fall through to the existing loop; or chunk at the kernel's proven bound.

### 2. `src/ffi_tweak.rs` ~L800: bit 31 is now a mode flag, but `steps` is only narrowed on the strided path

> `let x86_flags_and_steps = flags_and_steps | 0x8000_0000;`

The strided sibling was narrowed in the same change (~L458–460):

> `let can_strided_kernel = steps < (1u32 << 23);` and `steps & 0x007F_FFFF`

No matching guard appears in `compress_chains_16_on`, and the packing of `flags_and_steps` there is not in the diff.

- **Check:** can `steps >= 2^23` reach the x86 kernel calls in `compress_chains_16_on`? If `flags_and_steps` is `flags | steps << 8`, bit 23 of `steps` aliases the mode bit and higher bits spill into the stride field.
- **Trigger if so:** AVX2 or AVX-512 host, chain call with at least one full SIMD group and `steps = 0x80_0000`. The kernel runs the wrong number of steps and the output silently differs from aarch64 and portable.
- **Severity if reachable:** High.
- **Minimal fix:** guard with `steps < 1 << 23` and fall back otherwise, plus `debug_assert!(flags_and_steps >> 31 == 0)` before the OR.
- **TCB note:** if the Z3 kernel theorem carries `steps < 2^23` as a hypothesis, this call site is where it must be discharged.

### 3. `src/platform.rs` L207, 215, 217, 225, 252, 1188, 1262: `target_vendor = "apple"` → `target_os = "macos"` on positive gates only

No complementary `not(any(..))` line changed. In `sha3_cached()` the first block (`cfg!(target_feature = "sha3")`) keeps its unseen gate.

- **If that gate still names `target_vendor = "apple"`:** on `aarch64-apple-ios`, `tvos`, `watchos` and `visionos`, neither block compiles and the function body is empty. That is an E0308 build break; the same applies to `apple_cores_cached()`.
- **If it already named `macos`:** those targets now build, but `apple_cores_cached()` presumably returns `false` on A-series and M-series iPads, and runtime SHA3 probing is off. That is a routing and performance change only, in the safe direction.
- **Check:** `grep -n 'target_vendor' src/ build.rs`, then `cargo check --target aarch64-apple-ios`.
- **Severity:** Medium if it is the build break; Low otherwise.

## Minor

- **Test code and compiler version:** several tests now use `let modes = [.., Mode::DeriveKey(&ContextKey::new(..))];` and a `match` arm of the same shape (`ffi_output.rs`, `ffi_output_aarch64.rs`). These rely on temporary-lifetime extension through tuple-variant constructors, which only recent stable compilers accept. Confirm against the declared `rust-version`. This affects tests only.
- **Cross-partition:** `Part`, `Batch::blocks`, `Batch::message_blocks`, `throughput::context_key` and `Mode::DeriveKeyWith` are removed or renamed. Confirm that `blake3-servil-multithreaded` and any name-keyed extraction in `tools/verify/*.py` and `Guarantee.lean` fail closed on a missing symbol rather than skipping it.

## Reviewed and found sound

- **`Hash` Debug:** the nibble encoding is correct for 0–15 and cannot overflow (maximum value 102).
- **Strided encoding:** the `0x007F_FFFF` mask makes bit 31 zero by construction, so the integer passed as `*const u64` is never dereferenced even if the guard were wrong. The arbitrary-counter path always sets bit 31.
- **Pointer-width assert:** the `const { assert!(size_of::<usize>() == size_of::<u64>()) }` correctly rejects x32.
- **`Batch::part`:** `end <= len` bounds the multiplication; `slot > 0` holds on every constructor.
- **`Batch::from_checked_slots`:** geometry is asserted in all builds, and the remaining unsafe obligation (zero padding) is upheld in `self_test::many`.
- **`&mut` → `&'a [u8]` reborrow in `from_blocks_with`:** sound, and the `_batch` / `_blocks` test borrows end by NLL before the storage is re-read.
- **`Mode::DeriveKey(&ContextKey)`:** maps to the same key and flags as the old `DeriveKeyWith`, and the unchanged golden constant confirms it.