import Blake3

/-!
# `blake3-servil-core` Lean 4 API Specification (`0.21.0+`)

A standalone, Mathlib-free, Aeneas-free Lean 4 specification of the public
cryptographic API of `blake3-servil-core` (`src/lib.rs`, `src/convenience.rs`,
`src/incremental.rs`, `src/throughput.rs`), anchored directly to the C2SP
BLAKE3 Lean specification (`c2sp/BLAKE3/Blake3.lean`).

Downstream formally verified Rust crates (such as `blincs-verified`, `git-bolt`,
and `b3sum`) can import `Blake3ServilCore` to state their cryptographic backend
assumptions against one versioned, executable, kernel-checkable contract
instead of re-encoding `blake3-servil-core`'s semantics per project.

Strict axiom discipline: `[propext, Classical.choice, Quot.sound]` only.
-/

namespace Blake3ServilCore

/-! ## Crate-level Constants (`src/lib.rs`) -/

def OUT_LEN : Nat := 32
def KEY_LEN : Nat := 32
def BLOCK_LEN : Nat := 64
def CHUNK_LEN : Nat := 1024

/-- Maximum message length accepted by BLAKE3 (`2^64 - 1` bytes). -/
def MAX_MESSAGE_LEN : Nat := 2 ^ 64 - 1

/-- Exclusive upper bound on 64-bit counter `t` where single-block `compress_at`
    is bit-for-bit identical to seeking standard BLAKE3 XOF output to byte
    offset `64 * t` (`64 * t < 2^64`, i.e., `t < 2^58`). -/
def XOF_COUNTER_LIMIT : Nat := 2 ^ 58

/-! ## Modes, Prepared Domains, and `context_key` -/

/-- Exact model of `blake3_servil_core::Mode<'a>`. -/
inductive Mode where
  | plain
  | keyed (key : ByteArray)
  | deriveKey (context : ByteArray)
  | deriveKeyWith (contextKey : ByteArray)

/-- `throughput::context_key(context) -> ContextKey`:
    32-byte key derived from `context` under `IV` with `DERIVE_KEY_CONTEXT`. -/
def contextKey (context : ByteArray) : ByteArray :=
  Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT context OUT_LEN

/-- Prepared `(key, flags)` domain words matching `crate::Domain::from_mode`. -/
structure Domain where
  key : Vector Blake3.Word 8
  flags : Blake3.Word

/-- Derive the prepared 8-word key and domain flag word for `mode`. -/
def Domain.fromMode : Mode → Domain
  | .plain =>
      { key := Blake3.IV, flags := 0 }
  | .keyed k =>
      { key := Blake3.wordsLE k 0 8, flags := Blake3.KEYED_HASH }
  | .deriveKey ctx =>
      { key := Blake3.wordsLE (contextKey ctx) 0 8, flags := Blake3.DERIVE_KEY_MATERIAL }
  | .deriveKeyWith ck =>
      { key := Blake3.wordsLE ck 0 8, flags := Blake3.DERIVE_KEY_MATERIAL }

/-! ## Low-level Single-Block Compression (`Compressor`) -/

/-- Single-block (`input.size ≤ 64`) root compression at arbitrary 64-bit
    counter `counter`, returning the first `outLen` bytes (`outLen ≤ 64`)
    of `BLAKE3_COMPRESS(d.key, wordsLE(input), counter, input.size,
    d.flags | CHUNK_START | CHUNK_END | ROOT)`. -/
def compressBlockRoot (d : Domain) (input : ByteArray) (counter : UInt64) (outLen : Nat) : ByteArray :=
  let block := Blake3.wordsLE input 0 16
  let flags := d.flags ||| Blake3.CHUNK_START ||| Blake3.CHUNK_END ||| Blake3.ROOT
  let words := (Blake3.BLAKE3_COMPRESS d.key block counter input.size.toUInt32 flags).toList
  (Blake3.bytesLE words).extract 0 outLen

/-- Model of `throughput::Compressor`. `onThisCore` is a performance scheduling
    hint (Apple M4/M6 NEON vs SME2) with zero effect on cryptographic outputs. -/
structure Compressor where
  domain : Domain
  onThisCore : Bool := false

def Compressor.new (mode : Mode) : Compressor :=
  { domain := Domain.fromMode mode, onThisCore := false }

def Compressor.withOnThisCore (c : Compressor) : Compressor :=
  { c with onThisCore := true }

/-- `Compressor::compress_at(&self, input, counter) -> Hash` (`32` bytes). -/
def Compressor.compressAt (c : Compressor) (input : ByteArray) (counter : UInt64) : ByteArray :=
  compressBlockRoot c.domain input counter OUT_LEN

/-- `Compressor::compress_at_16(&self, input, counter) -> [u8; 16]`. -/
def Compressor.compressAtTrunc16 (c : Compressor) (input : ByteArray) (counter : UInt64) : ByteArray :=
  compressBlockRoot c.domain input counter 16

/-- `Compressor::compress_many_at<N, 32>(&self, inputs, counters, out)`. -/
def Compressor.compressManyAt (c : Compressor) (inputs : List ByteArray) (counters : List UInt64) : List ByteArray :=
  (inputs.zip counters).map fun (inp, ctr) => c.compressAt inp ctr

/-- `Compressor::compress_many_at<N, 16>(&self, inputs, counters, out)`. -/
def Compressor.compressManyAtTrunc16 (c : Compressor) (inputs : List ByteArray) (counters : List UInt64) : List ByteArray :=
  (inputs.zip counters).map fun (inp, ctr) => c.compressAtTrunc16 inp ctr

/-- `Compressor::compress_many_32_sequential<32>(&self, inputs, start_counter, out)`. -/
def Compressor.compressMany32Sequential (c : Compressor) (inputs : List ByteArray) (startCounter : UInt64) : List ByteArray :=
  inputs.zipIdx.map fun (inp, i) => c.compressAt inp (startCounter + i.toUInt64)

/-- `Compressor::compress_many_32_sequential<16>(&self, inputs, start_counter, out)`. -/
def Compressor.compressMany32SequentialTrunc16 (c : Compressor) (inputs : List ByteArray) (startCounter : UInt64) : List ByteArray :=
  inputs.zipIdx.map fun (inp, i) => c.compressAtTrunc16 inp (startCounter + i.toUInt64)

/-- `Compressor::compress_counter_range<32>(&self, input, start_counter, out)`. -/
def Compressor.compressCounterRange (c : Compressor) (input : ByteArray) (startCounter : UInt64) (count : Nat) : List ByteArray :=
  (List.range count).map fun i => c.compressAt input (startCounter + i.toUInt64)

/-- `Compressor::compress_counter_range<16>(&self, input, start_counter, out)`. -/
def Compressor.compressCounterRangeTrunc16 (c : Compressor) (input : ByteArray) (startCounter : UInt64) (count : Nat) : List ByteArray :=
  (List.range count).map fun i => c.compressAtTrunc16 input (startCounter + i.toUInt64)

/-- Single iterated 16-byte chain starting at `node` and `baseCounter` for `steps` iterations,
    advancing the 64-bit counter by `1` (wrapping mod `2^64`) on each step. -/
def Compressor.compressChain16 (c : Compressor) (node : ByteArray) (baseCounter : UInt64) : Nat → ByteArray
  | 0 => node
  | steps + 1 =>
      let next := c.compressAtTrunc16 node baseCounter
      c.compressChain16 next (baseCounter + 1) steps

/-- `Compressor::compress_chains_16(&self, init, base_counters, steps, out)`. -/
def Compressor.compressChains16Trunc16 (c : Compressor) (init : List ByteArray) (baseCounters : List UInt64) (steps : Nat) : List ByteArray :=
  (init.zip baseCounters).map fun (node, ctr) => c.compressChain16 node ctr steps

/-- `Compressor::compress_chains_16_strided(&self, init, start_counter, lane_stride, steps, out)`. -/
def Compressor.compressChains16StridedTrunc16 (c : Compressor) (init : List ByteArray) (startCounter : UInt64) (laneStride : UInt32) (steps : Nat) : List ByteArray :=
  init.zipIdx.map fun (node, i) =>
    let base := startCounter + i.toUInt64 * laneStride.toUInt64
    c.compressChain16 node base steps

/-- One level of binary Merkle authentication-path folding at level `h`. -/
def Compressor.merkleStepTrunc16 (c : Compressor) (node sib : ByteArray) (idx : UInt32) (h : Nat)
    (baseCounter levelStride : UInt64) : ByteArray × UInt32 :=
  let pair := if (idx &&& 1) == 0 then node ++ sib else sib ++ node
  let nextIdx := idx >>> 1
  let ctr := baseCounter + h.toUInt64 * levelStride + nextIdx.toUInt64
  (c.compressAtTrunc16 pair ctr, nextIdx)

/-- `Compressor::compress_merkle_path_16(&self, leaf, auth_path, leaf_index, base_counter, level_stride)`. -/
def Compressor.compressMerklePathTrunc16 (c : Compressor) (leaf : ByteArray) (authPath : List ByteArray)
    (leafIndex : UInt32) (baseCounter levelStride : UInt64) : ByteArray :=
  let rec go (node : ByteArray) (idx : UInt32) (h : Nat) : List ByteArray → ByteArray
    | [] => node
    | sib :: rest =>
        let (nextNode, nextIdx) := c.merkleStepTrunc16 node sib idx h baseCounter levelStride
        go nextNode nextIdx (h + 1) rest
  go leaf leafIndex 0 authPath

/-- `Compressor::compress_merkle_paths_16` over per-path `(rawLeaf, authPath, leafIndex, leafCounter?, nodeBaseCounter)`. -/
def Compressor.compressMerklePathsTrunc16 (c : Compressor)
    (paths : List (ByteArray × List ByteArray × UInt32 × Option UInt64 × UInt64))
    (levelStride : UInt64) : List ByteArray :=
  paths.map fun (rawLeaf, authPath, idx, leafCtrOpt, nodeBase) =>
    let startNode := match leafCtrOpt with
      | some lc => c.compressAtTrunc16 rawLeaf lc
      | none => rawLeaf
    c.compressMerklePathTrunc16 startNode authPath idx nodeBase levelStride

/-! ## Merkle-Tree API (`TreeHasher`, `convenience`, `Hasher`, `OutputReader`) -/

/-- Concatenate a list of byte slices in order. -/
def concatSlices (slices : List ByteArray) : ByteArray :=
  slices.foldl ByteArray.append ByteArray.empty

/-- Model of `throughput::TreeHasher`. -/
structure TreeHasher where
  domain : Domain
  onThisCore : Bool := false

def TreeHasher.new (mode : Mode) : TreeHasher :=
  { domain := Domain.fromMode mode, onThisCore := false }

def TreeHasher.withOnThisCore (t : TreeHasher) : TreeHasher :=
  { t with onThisCore := true }

def TreeHasher.compressor (t : TreeHasher) : Compressor :=
  { domain := t.domain, onThisCore := t.onThisCore }

/-- `TreeHasher::hash(&self, input) -> Hash` (`32` bytes). -/
def TreeHasher.hash (t : TreeHasher) (input : ByteArray) : ByteArray :=
  Blake3.blake3 t.domain.key t.domain.flags input OUT_LEN

/-- `TreeHasher::hash_slices(&self, slices) -> Hash` (`32` bytes, #809). -/
def TreeHasher.hashSlices (t : TreeHasher) (slices : List ByteArray) : ByteArray :=
  t.hash (concatSlices slices)

/-- `TreeHasher::hash_many(&self, batch, out)`. -/
def TreeHasher.hashMany (t : TreeHasher) (messages : List ByteArray) : List ByteArray :=
  messages.map t.hash

/-- `throughput::hash_many_keyed_one(keys, input, out)`. -/
def hashManyKeyedOne (keys : List ByteArray) (input : ByteArray) : List ByteArray :=
  keys.map fun k => (TreeHasher.new (.keyed k)).hash input

/-- `convenience::hash(input) -> Hash`. -/
def convenienceHash (input : ByteArray) : ByteArray :=
  (TreeHasher.new .plain).hash input

/-- `convenience::hash_with(mode, input) -> Hash`. -/
def convenienceHashWith (mode : Mode) (input : ByteArray) : ByteArray :=
  (TreeHasher.new mode).hash input

/-- `throughput::left_len(len)` for `len ≥ 1025`: byte length of the left subtree. -/
def leftLen (len : Nat) : Nat :=
  let chunks := (len + CHUNK_LEN - 1) / CHUNK_LEN
  Blake3.leftCount chunks * CHUNK_LEN

/-- `TreeHasher::subtree_cv` / `parent_cv` root-node helper on a domain. -/
def Domain.rootNode (d : Domain) (input : ByteArray) : Blake3.Node :=
  let count := max 1 ((input.size + CHUNK_LEN - 1) / CHUNK_LEN)
  let chunks := (Array.range count).map fun i =>
    Blake3.chunkNode d.key d.flags (input.extract (CHUNK_LEN * i) (CHUNK_LEN * (i + 1))) i
  Blake3.tree d.key d.flags chunks

/-- Model of `blake3_servil_core::OutputReader`. -/
structure OutputReader where
  domain : Domain
  message : ByteArray
  position : Nat := 0

def OutputReader.setPosition (r : OutputReader) (pos : Nat) : OutputReader :=
  { r with position := pos }

/-- `OutputReader::fill(&mut self, buf)`: returns `(bytesRead, updatedReader)`. -/
def OutputReader.fill (r : OutputReader) (len : Nat) : ByteArray × OutputReader :=
  let out := (Blake3.blake3 r.domain.key r.domain.flags r.message (r.position + len)).extract r.position (r.position + len)
  (out, { r with position := r.position + len })

/-- Model of `convenience::Hasher` (incremental streaming hasher). -/
structure Hasher where
  domain : Domain
  onThisCore : Bool := false
  absorbed : ByteArray := ByteArray.empty

def Hasher.new (mode : Mode) : Hasher :=
  { domain := Domain.fromMode mode, onThisCore := false, absorbed := ByteArray.empty }

def TreeHasher.hasher (t : TreeHasher) : Hasher :=
  { domain := t.domain, onThisCore := t.onThisCore, absorbed := ByteArray.empty }

def Hasher.withOnThisCore (h : Hasher) : Hasher :=
  { h with onThisCore := true }

def Hasher.update (h : Hasher) (piece : ByteArray) : Hasher :=
  { h with absorbed := h.absorbed ++ piece }

def Hasher.updateList (h : Hasher) (pieces : List ByteArray) : Hasher :=
  pieces.foldl Hasher.update h

def Hasher.finalize (h : Hasher) : ByteArray :=
  Blake3.blake3 h.domain.key h.domain.flags h.absorbed OUT_LEN

def Hasher.finalizeXof (h : Hasher) : OutputReader :=
  { domain := h.domain, message := h.absorbed, position := 0 }

/-! ## Downstream Consumer Interface Contract (`CoreApiContract`) -/

/-- Abstract implementation interface for downstream formal verification proofs
    importing `blake3-servil-core` as a verified cryptographic backend. -/
structure CoreApiImpl where
  compressAt : Mode → Bool → ByteArray → UInt64 → ByteArray
  compressAtTrunc16 : Mode → Bool → ByteArray → UInt64 → ByteArray
  compressManyAt : Mode → Bool → List ByteArray → List UInt64 → List ByteArray
  compressManyAtTrunc16 : Mode → Bool → List ByteArray → List UInt64 → List ByteArray
  compressChains16Trunc16 : Mode → Bool → List ByteArray → List UInt64 → Nat → List ByteArray
  compressMerklePathTrunc16 : Mode → Bool → ByteArray → List ByteArray → UInt32 → UInt64 → UInt64 → ByteArray
  hash : Mode → Bool → ByteArray → ByteArray
  hashSlices : Mode → Bool → List ByteArray → ByteArray
  hashMany : Mode → Bool → List ByteArray → List ByteArray
  hashManyKeyedOne : List ByteArray → ByteArray → List ByteArray
  streamHash : Mode → Bool → List ByteArray → ByteArray
  xofRead : Mode → ByteArray → Nat → Nat → ByteArray

/-- Rust input-domain validity predicate for `Mode`:
    `Mode.keyed` and `Mode.deriveKeyWith` require a 32-byte (`KEY_LEN`) key/context key;
    `Mode.plain` and `Mode.deriveKey` accept any byte string. -/
def Mode.valid : Mode → Prop
  | .plain => True
  | .keyed k => k.size = KEY_LEN
  | .deriveKey _ => True
  | .deriveKeyWith ck => ck.size = KEY_LEN

/-- Fixed input widths accepted by `Compressor::compress_many_at<N, OUT>`
    in Rust (matching `tools/verify/api/Tweak.lean`: `16`, `32`, or `64` bytes). -/
def TweakWidth (n : Nat) : Prop :=
  n = 16 ∨ n = 32 ∨ n = 64

/-- Soundness contract tying any `CoreApiImpl` to the normative C2SP BLAKE3
    specification in `Blake3ServilCore` across Rust's exact input domain:
    - `m.valid`: `k.size = 32` for `Mode.keyed` / `Mode.deriveKeyWith` (and
      UTF-8 bytes for `Mode.deriveKey` in Rust's `&str` type),
    - `inp.size ≤ 64` for `Compressor` single-block operations,
    - uniform `TweakWidth n` (`16`, `32`, or `64` bytes) for `compress_many_at`,
    - `steps < 2^32` (`u32`) and non-wrapping `u64` counters for iterated chains
      and Merkle paths (`auth.length ≤ 32`),
    - uniform message lengths `≤ MAX_MESSAGE_LEN` for `TreeHasher::hash_many`,
    - cumulative message/XOF byte bounds `≤ MAX_MESSAGE_LEN = 2^64 - 1`. -/
structure CoreApiContract (impl : CoreApiImpl) : Prop where
  compressAt_spec : ∀ m own inp ctr, m.valid → inp.size ≤ BLOCK_LEN →
    impl.compressAt m own inp ctr = (Compressor.new m).compressAt inp ctr
  compressAtTrunc16_spec : ∀ m own inp ctr, m.valid → inp.size ≤ BLOCK_LEN →
    impl.compressAtTrunc16 m own inp ctr = (Compressor.new m).compressAtTrunc16 inp ctr
  compressManyAt_spec : ∀ m own inps ctrs, m.valid →
    inps.length = ctrs.length → (∃ n, TweakWidth n ∧ ∀ x ∈ inps, x.size = n) →
    impl.compressManyAt m own inps ctrs = (Compressor.new m).compressManyAt inps ctrs
  compressManyAtTrunc16_spec : ∀ m own inps ctrs, m.valid →
    inps.length = ctrs.length → (∃ n, TweakWidth n ∧ ∀ x ∈ inps, x.size = n) →
    impl.compressManyAtTrunc16 m own inps ctrs = (Compressor.new m).compressManyAtTrunc16 inps ctrs
  compressChains16Trunc16_spec : ∀ m own init ctrs steps, m.valid →
    init.length = ctrs.length → (∀ x ∈ init, x.size = 16) →
    steps < 2 ^ 32 → (∀ c ∈ ctrs, c.toNat + steps < 2 ^ 64) →
    impl.compressChains16Trunc16 m own init ctrs steps = (Compressor.new m).compressChains16Trunc16 init ctrs steps
  compressMerklePathTrunc16_spec : ∀ m own leaf auth idx base stride, m.valid →
    leaf.size = 16 → (∀ s ∈ auth, s.size = 16) → auth.length ≤ 32 →
    (∀ h < auth.length, base.toNat + h * stride.toNat + (idx.toNat >>> (h + 1)) < 2 ^ 64) →
    impl.compressMerklePathTrunc16 m own leaf auth idx base stride =
      (Compressor.new m).compressMerklePathTrunc16 leaf auth idx base stride
  hash_spec : ∀ m own inp, m.valid → inp.size ≤ MAX_MESSAGE_LEN →
    impl.hash m own inp = (TreeHasher.new m).hash inp
  hashSlices_spec : ∀ m own slices, m.valid → (concatSlices slices).size ≤ MAX_MESSAGE_LEN →
    impl.hashSlices m own slices = (TreeHasher.new m).hashSlices slices
  hashMany_spec : ∀ m own msgs, m.valid →
    (∃ msgLen, msgLen ≤ MAX_MESSAGE_LEN ∧ ∀ x ∈ msgs, x.size = msgLen) →
    impl.hashMany m own msgs = (TreeHasher.new m).hashMany msgs
  hashManyKeyedOne_spec : ∀ keys inp, (∀ k ∈ keys, k.size = KEY_LEN) → inp.size ≤ MAX_MESSAGE_LEN →
    impl.hashManyKeyedOne keys inp = hashManyKeyedOne keys inp
  streamHash_spec : ∀ m own chunks, m.valid → (concatSlices chunks).size ≤ MAX_MESSAGE_LEN →
    impl.streamHash m own chunks = ((Hasher.new m).updateList chunks).finalize
  xofRead_spec : ∀ m inp pos len, m.valid → inp.size ≤ MAX_MESSAGE_LEN → pos + len ≤ MAX_MESSAGE_LEN →
    impl.xofRead m inp pos len = (((Hasher.new m).update inp).finalizeXof.setPosition pos |>.fill len).1

end Blake3ServilCore
