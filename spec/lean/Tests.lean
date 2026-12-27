import Blake3ServilCore
import Lean.Data.Json

/-!
# Executable Conformance Tests for `Blake3ServilCore`

Runs via `lean --run spec/lean/Tests.lean test_vectors/test_vectors.json`:
1. Reproduces official BLAKE3 test vectors across `Mode.plain`, `Mode.keyed`,
   `Mode.deriveKey`, and `Mode.deriveKeyWith (contextKey ...)` via `TreeHasher.hash`,
   `TreeHasher.hashSlices`, `Hasher.updateList` + `finalize`, and `OutputReader.fill`.
2. Verifies `Compressor.{compressAt, compressAtTrunc16, compressManyAt,
   compressMany32Sequential, compressCounterRange, compressChains16Trunc16,
   compressChains16StridedTrunc16, compressMerklePathTrunc16,
   compressMerklePathsTrunc16}` self-consistency and XOF seek parity.
-/

open Lean Blake3ServilCore

private def hexByte (b : UInt8) : String :=
  let d := "0123456789abcdef".toList
  s!"{d[b.toNat / 16]!}{d[b.toNat % 16]!}"

private def hex (b : ByteArray) : String := String.join (b.toList.map hexByte)

private def check (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (.userError s!"MISMATCH: {what}")

def main (args : List String) : IO Unit := do
  let [vectorsPath] := args | throw (.userError "usage: Tests.lean test_vectors.json")
  let vs ← IO.ofExcept (Json.parse (← IO.FS.readFile vectorsPath))
  let key := (← IO.ofExcept (vs.getObjValAs? String "key")).toUTF8
  let ctx := (← IO.ofExcept (vs.getObjValAs? String "context_string")).toUTF8
  let ck := contextKey ctx
  let cases ← IO.ofExcept ((← IO.ofExcept (vs.getObjVal? "cases")).getArr?)

  let mut checked := 0
  for c in cases do
    let n ← IO.ofExcept (c.getObjValAs? Nat "input_len")
    if n > 4096 then
      continue
    let input : ByteArray := ⟨(Array.range n).map fun i => (i % 251).toUInt8⟩
    for (field, mode) in [("hash", Mode.plain),
                          ("keyed_hash", Mode.keyed key),
                          ("derive_key", Mode.deriveKey ctx),
                          ("derive_key", Mode.deriveKeyWith ck)] do
      let wantFull ← IO.ofExcept (c.getObjValAs? String field)
      let want32 := wantFull.take 64
      let tree := TreeHasher.new mode
      check (hex (tree.hash input) == want32) s!"TreeHasher.hash n={n} {field}"
      check (hex (tree.withOnThisCore.hash input) == want32) s!"onThisCore n={n} {field}"

      -- Split input into 3 uneven slices and verify both hashSlices and streaming Hasher
      let s1 := input.extract 0 (min 5 n)
      let s2 := input.extract (min 5 n) (min 73 n)
      let s3 := input.extract (min 73 n) n
      check (hex (tree.hashSlices [s1, s2, s3]) == want32) s!"hashSlices n={n} {field}"
      check (hex ((tree.hasher.updateList [s1, s2, s3]).finalize) == want32) s!"Hasher n={n} {field}"

      -- OutputReader seek + fill parity against full XOF vector
      let xofLen := wantFull.length / 2
      let r0 := (tree.hasher.update input).finalizeXof
      let (p1, r1) := r0.fill (min 37 xofLen)
      let (p2, _) := r1.fill (xofLen - min 37 xofLen)
      check (hex (p1 ++ p2) == wantFull) s!"OutputReader n={n} {field}"

      -- Single-block Compressor::compressAt vs XOF at counters 0 and 1
      if n ≤ 64 && xofLen ≥ 96 then
        let comp := tree.compressor
        check (hex (comp.compressAt input 0) == want32) s!"compressAt ctr=0 n={n} {field}"
        check (hex (comp.compressAtTrunc16 input 0) == wantFull.take 32) s!"compressAtTrunc16 ctr=0 n={n} {field}"
        check (hex (comp.compressAt input 1) == (wantFull.drop 128).take 64) s!"compressAt ctr=1 n={n} {field}"
    checked := checked + 1

  -- Fail closed on empty or truncated vector files (official test_vectors.json has 23 cases with n <= 4096)
  check (checked == 23) s!"expected 23 official vector lengths <= 4096, checked {checked}"

  -- Exercise all advertised Compressor & TreeHasher batch, chain, and Merkle-path helpers
  let comp := Compressor.new (.keyed key)
  let b16 : ByteArray := ⟨(Array.range 16).map fun i => (i + 3).toUInt8⟩
  let b16b : ByteArray := ⟨(Array.range 16).map fun i => (i + 11).toUInt8⟩
  let b32 : ByteArray := ⟨(Array.range 32).map fun i => (i + 17).toUInt8⟩
  let b32b : ByteArray := ⟨(Array.range 32).map fun i => (i + 29).toUInt8⟩
  let s0 : ByteArray := ⟨(Array.range 16).map fun i => (i + 41).toUInt8⟩
  let s1 : ByteArray := ⟨(Array.range 16).map fun i => (i + 97).toUInt8⟩

  check (comp.compressManyAt [b16, b32] [10, 25] == [comp.compressAt b16 10, comp.compressAt b32 25]) "compressManyAt"
  check (comp.compressManyAtTrunc16 [b16, b32] [10, 25] == [comp.compressAtTrunc16 b16 10, comp.compressAtTrunc16 b32 25]) "compressManyAtTrunc16"
  check (comp.compressMany32Sequential [b32, b32b] 30 == [comp.compressAt b32 30, comp.compressAt b32b 31]) "compressMany32Sequential"
  check (comp.compressMany32SequentialTrunc16 [b32, b32b] 30 == [comp.compressAtTrunc16 b32 30, comp.compressAtTrunc16 b32b 31]) "compressMany32SequentialTrunc16"

  let chain2 := comp.compressChain16 b16 100 2
  let step1 := comp.compressAtTrunc16 b16 100
  let step2 := comp.compressAtTrunc16 step1 101
  check (chain2 == step2) "compressChain16 2 steps"
  let chain2b := comp.compressChain16 b16b 200 2
  check (comp.compressChains16Trunc16 [b16, b16b] [100, 200] 2 == [chain2, chain2b]) "compressChains16Trunc16"
  check (comp.compressChains16StridedTrunc16 [b16, step1] 100 4 1 == [step1, comp.compressAtTrunc16 step1 104]) "compressChains16StridedTrunc16"
  check (comp.compressCounterRange b32 7 2 == [comp.compressAt b32 7, comp.compressAt b32 8]) "compressCounterRange"
  check (comp.compressCounterRangeTrunc16 b32 7 2 == [comp.compressAtTrunc16 b32 7, comp.compressAtTrunc16 b32 8]) "compressCounterRangeTrunc16"

  -- Merkle path with none leafCounter (idx = 1 -> parent 0, then 0)
  let pathRoot := comp.compressMerklePathTrunc16 b16 [s0, s1] 1 500 16
  let n1 := comp.compressAtTrunc16 (s0 ++ b16) 500
  let n2 := comp.compressAtTrunc16 (n1 ++ s1) 516
  check (pathRoot == n2) "compressMerklePathTrunc16"

  -- Merkle path with some leafCounter AND nonzero parent indices (idx = 5 -> parent 2 at h=0, parent 1 at h=1)
  let leafHashed := comp.compressAtTrunc16 b16 42
  let m1 := comp.compressAtTrunc16 (s0 ++ leafHashed) 502
  let m2 := comp.compressAtTrunc16 (m1 ++ s1) 517
  check (comp.compressMerklePathsTrunc16
    [(b16, [s0, s1], 1, none, 500), (b16, [s0, s1], 5, some 42, 500)] 16 == [pathRoot, m2])
    "compressMerklePathsTrunc16 (none + some leafCounter with nonzero parent indices)"

  -- TreeHasher.hashMany and hashManyKeyedOne parity
  let th := TreeHasher.new (.keyed key)
  check (th.hashMany [b32, b32b] == [th.hash b32, th.hash b32b]) "TreeHasher.hashMany"
  check (hashManyKeyedOne [key, ck] b32 == [(TreeHasher.new (.keyed key)).hash b32, (TreeHasher.new (.keyed ck)).hash b32]) "hashManyKeyedOne"

  IO.println s!"Blake3ServilCore Tests.lean: PASS ({checked} official vector lengths x 4 modes + Compressor/TreeHasher/Hasher/OutputReader checks)"
