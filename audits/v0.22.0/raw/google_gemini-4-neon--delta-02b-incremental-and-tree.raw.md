**No confirmed defects in this delta partition.**

### Audit summary (`delta-02b-incremental-and-tree`)

- **`src/incremental.rs`**:
  - Removal of `HintCode`/`PackedState`/`HasherState` and `PoisonOnUnwind` in favor of the crash-only `crate::self_test::Failed` guard covers every mid-mutation path (`update_groups_guarded`, `flush_stage_guarded`, and `consume_framed_prefix`), with `core::mem::forget(guard)` on all normal return paths and preflight length checks occurring prior to guarded mutation.
  - `Hasher::update_with` fast-path delegation to `self.update` when `self.stage.len().saturating_add(input.len()) < min_len` is sound: no slice flushed to `core.update_groups` can reach `min_len`, and length-limit preflight remains enforced in `update`.
  - `Hasher::on_this_core` propagates the own-core platform to `HasherHooks` and pooled `TreeHasher::of_domain(*self.domain, self.chunk_platform)` calls and is preserved across `reset`, `clone`, and `clone_from`.
  - `Hasher::root_output` delegation to `crate::subtree_output` preserves exact subtree alignment (`core.chunk_state.count() == 0` and `counter % (STAGE_LEN / CHUNK_LEN) == 0`, with `1..=STAGE_LEN` staged bytes) and falls back to out-of-line `root_output_cloned` otherwise.

- **`src/output_common.rs`**:
  - `for_each_output_group` accurately partitions across `width` in `{0, 8, 16}` with `PAD8_MIN = 4` and `PAD16_MIN = 9`, guaranteeing `4 <= n <= lane_width <= 16` for every invoked tile and returning the exact dispatched prefix count.
  - `hash_independent_one_block` and `hash_many_keyed_one_block` perform bounds-checked padding (`pad` / `lens` / `cvs` sized to 16), apply the correct single-block root flags (`CHUNK_START | CHUNK_END | ROOT` plus domain/keyed flags), and introduce no key-dependent branches.
  - `reduce_held_parents` and `finalize_staged_plain_by_blocks` align cleanly with `each::reduce_held_parents_with` and the `&[&mut Hasher]` disjointness signature.

- **`src/tree.rs`**:
  - `PlatformKernels::chunk_root` `cfg` gates (`aarch64`, `x86_64`, and `not(any(x86_64, aarch64))`) are mutually exclusive and exhaustive.
  - `NarrowAvx512Kernels` (`degree = 16`) matches `tree`'s `<= degree() * CHUNK_LEN` chunk and `<= 2 * degree()` children (`<= 16` parent blocks) bounds, handles partial chunks and odd trailing CVs properly, and passes matching BLAKE3 flags and counters to `avx512::hash_many_16`.