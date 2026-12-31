import Route
import BlockClaims

/-! All three entry modes plus `ContextKey::new`. Context strings are
    hashed once through the non-prefetching serial path to produce a
    `ContextKey`, then reused across `Mode::DeriveKey(&ContextKey)`. -/
open Aeneas Aeneas.Std Result actual_api actual_api.throughput OneBlock Walk
namespace Entry
open Serial

/-- C2SP domain `(key, flags)` for each `Mode` variant. -/
def domainOf : Mode → Walk.Domain
  | .Plain => ⟨Blake3.IV,0⟩
  | .Keyed k => ⟨Blake3.wordsLE (bytes k.val) 0 8,Blake3.KEYED_HASH⟩
  | .DeriveKey ck => ⟨Blake3.wordsLE (bytes ck.val) 0 8,Blake3.DERIVE_KEY_MATERIAL⟩

def output (m : Mode) (x : Input) : List UInt8 :=
  (Blake3.blake3 (domainOf m).key (domainOf m).mode (bytes x.val) 32).data.toList

variable [host : Runtime] [pending : Pending] [hot : RootCalls]

noncomputable def prepare (m : Mode) (own : Bool) : Result TreeHasher := do
  let s ← TreeHasher.new m
  if own then TreeHasher.on_this_core s else ok s

/-- Correctness at just this input, so the API proofs can use either
    the general tree proof or the one-chunk path with fewer assumptions. -/
abbrev Exact (run : Input → CV → U8 → Result Hash) (x : Input) :=
  ∀ (key : CV) (f : U8), ∃ v, run x key f = ok v ∧ v.val.map byte =
    (Blake3.blake3 (words key) f.val.toUInt32 (bytes x.val) 32).data.toList

theorem regular (law : Lower host pending hot) (x : Input) : Exact hash_serial x := by
  intro key f
  obtain ⟨p,detected⟩ : ∃ p, platform.Platform.detect = ok p := law.ready
  rw [hash_serial,detected,bind_ok]
  exact from_platform law p x key f false (by simp)

theorem cold (law : Lower host pending hot) (hint : Prefetch host) (x : Input) : Exact hash_serial_cold x := by
  intro key f
  obtain ⟨p,detected⟩ : ∃ p, platform.Platform.detect = ok p := law.ready
  rw [hash_serial_cold,detected,bind_ok]
  exact from_platform law p x key f true (fun _ => hint)

theorem context_from (ctx : Str) (serial : Exact hash_serial ctx) :
    ∃ ck, ContextKey.new ctx = ok ck ∧ bytes ck.val =
      Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT (bytes ctx.val) 32 := by
  let s : Input := ctx
  have utf8 : core.str.Str.as_bytes ctx = ok s := rfl
  obtain ⟨v,run,post⟩ := serial IV 32#u8
  change hash_serial s IV 32#u8 = ok v at run
  refine ⟨v,?_,?_⟩
  · simp only [ContextKey.new,utf8,show DERIVE_KEY_CONTEXT = ok 32#u8 by rw [DERIVE_KEY_CONTEXT]; rfl,
      bind_ok,run,ContextKey.from_bytes]
  · apply ByteArray.ext; apply Array.toList_inj.mp
    rw [data,post,iv_words]; rfl

/-- The full first phase (`ContextKey::new`) for every context. No prefetch premise. -/
theorem context (law : Lower host pending hot) (ctx : Str) :
    ∃ ck, ContextKey.new ctx = ok ck ∧ bytes ck.val =
      Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT (bytes ctx.val) 32 :=
  context_from ctx (regular law ctx)

omit host pending hot in
theorem mode (m : Mode) :
    DomainOf m (domainOf m).key (domainOf m).mode := by
  cases m with
  | Plain => exact .plain
  | Keyed k => exact .keyed k
  | DeriveKey k => exact .derive k

theorem with_from (m : Mode) (x : Input) (domain : DomainOf m (domainOf m).key (domainOf m).mode)
    (serial : Exact hash_serial_cold x) :
    ∃ v, convenience.hash_with m x = ok v ∧ v.val.map byte = output m x := by
  obtain ⟨k,f,found,w,tag⟩ := scratch domain none
  obtain ⟨v,run,post⟩ := serial k f
  refine ⟨v,?_,by rw [post,w,tag]; rfl⟩
  simp only [convenience.hash_with,core.mem.maybe_uninit.MaybeUninit.uninit,bind_ok,found,uncurry_apply_pair,run]

theorem hash_with (law : Lower host pending hot) (hint : Prefetch host) (m : Mode) (x : Input) :
    ∃ v, convenience.hash_with m x = ok v ∧ v.val.map byte = output m x :=
  with_from m x (mode m) (cold law hint x)

theorem plain_from (x : Input) (serial : Exact hash_serial_cold x) :
    ∃ v, convenience.hash x = ok v ∧ convenience.hash_with .Plain x = ok v ∧
      v.val.map byte = (Blake3.hash (bytes x.val) 32).data.toList := by
  obtain ⟨v,run,post⟩ := serial IV 0#u8
  refine ⟨v,?_,?_,?_⟩
  · simp only [convenience.hash,run]
  · simp only [convenience.hash_with,core.mem.maybe_uninit.MaybeUninit.uninit,
      Mode.key,bind_ok,uncurry_apply_pair,run]
  · rw [post,iv_words]; rfl

theorem plain (law : Lower host pending hot) (hint : Prefetch host) (x : Input) :
    ∃ v, convenience.hash x = ok v ∧ convenience.hash_with .Plain x = ok v ∧
      v.val.map byte = (Blake3.hash (bytes x.val) 32).data.toList :=
  plain_from x (cold law hint x)

/-- No cold-call prefetch premise. -/
theorem receiver (tree : HashAll.Inputs host pending hot) (m : Mode) (own : Bool) :
    ∃ s, prepare m own = ok s ∧ (own = true → s.platform = .NEON) ∧ ∀ x : Input, ∃ v,
      s.hash x = ok v ∧ Hash.as_bytes v = ok v ∧ v.val.map byte = output m x := by
  obtain ⟨p,hp⟩ := tree.ready
  obtain ⟨d,init,w,tag⟩ := setup hp (mode m)
  refine ⟨⟨d, if own then .NEON else p⟩,?_,fun ho => by simp [ho],?_⟩
  · rw [prepare,init,bind_ok]; cases own <;> simp [TreeHasher.on_this_core, selected]
  · intro x
    obtain ⟨u,run,value⟩ := HashAll.hash tree ⟨d, if own then .NEON else p⟩ x
    exact ⟨u,run,rfl,by simp only [output,← w,← tag]; exact value⟩

omit host pending hot in
theorem same {v u : Hash} (h : v.val.map byte = u.val.map byte) : v = u := by
  apply Std.Array.ext
  exact List.map_injective_iff.mpr (show Function.Injective byte from
    fun a b e => congrArg (fun t : UInt8 => (⟨t.toBitVec⟩ : U8)) e) h

/-- The public contract: constructing once and hashing repeatedly gives
    precisely the same `Hash` as calling `hash_with` each time. Both return
    the C2SP bytes, not just values equal to each other. -/
theorem equivalent (law : Lower host pending hot) (hint : Prefetch host)
    (tree : HashAll.Inputs host pending hot) (m : Mode) (own : Bool) :
    ∃ s, prepare m own = ok s ∧ (own = true → s.platform = .NEON) ∧ ∀ x : Input, ∃ v,
      s.hash x = ok v ∧ convenience.hash_with m x = ok v ∧ Hash.as_bytes v = ok v ∧
      v.val.map byte = output m x := by
  obtain ⟨s,init,pinned,run⟩ := receiver tree m own
  refine ⟨s,init,pinned,?_⟩
  intro x
  obtain ⟨u,hotCall,access,result⟩ := run x
  obtain ⟨v,once,value⟩ := hash_with law hint m x
  have eq : v = u := same (value.trans result.symm)
  exact ⟨u,hotCall,eq ▸ once,access,result⟩

/-- Derive once and reuse: a single `ContextKey::new` and a single receiver serve all
    subsequent inputs, matching C2SP `Blake3.derive_key`. -/
theorem derive (law : Lower host pending hot) (hint : Prefetch host)
    (tree : HashAll.Inputs host pending hot) (ctx : Str) (own : Bool) :
    ∃ ck s, ContextKey.new ctx = ok ck ∧
      bytes ck.val = Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT (bytes ctx.val) 32 ∧
      prepare (.DeriveKey ck) own = ok s ∧
      ∀ x : Input, ∃ v, s.hash x = ok v ∧ convenience.hash_with (.DeriveKey ck) x = ok v ∧
        v.val.map byte = (Blake3.derive_key (bytes ctx.val) (bytes x.val) 32).data.toList := by
  obtain ⟨ck,got,bytes_eq⟩ := context law ctx
  obtain ⟨s,init,_,use⟩ := equivalent law hint tree (.DeriveKey ck) own
  refine ⟨ck,s,got,bytes_eq,init,?_⟩
  intro x
  obtain ⟨v,run,once,_,value⟩ := use x
  refine ⟨v,run,once,?_⟩
  rw [value,output,domainOf,bytes_eq,Blake3.derive_key]

/-- Two-phase `ContextKey::new` + `Compressor::compress_at` equals C2SP `Blake3.derive_key`
    for every representable 32-byte XOF window. -/
theorem window (law : Lower host pending hot) (short : OneBlock.Short host) (ctx : Str) (own : Bool) (x : Input) (t : U64)
    (h : x.val.length ≤ 64) (ht : t.val < 2^58) :
    ∃ ck, ContextKey.new ctx = ok ck ∧
      OneBlock.call (.DeriveKey ck) own x t = ok ((Blake3.derive_key (bytes ctx.val) (bytes x.val)
        (64*t.val+32)).data.toList.drop (64*t.val)) := by
  obtain ⟨ck,got,phase⟩ := context law ctx
  refine ⟨ck,got,?_⟩
  rw [Blake3.derive_key, ← phase]
  exact OneBlock.derive law.ready law.ordinary short ck own x t h ht

end Entry
