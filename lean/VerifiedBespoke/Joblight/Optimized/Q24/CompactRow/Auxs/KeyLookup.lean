import VerifiedBespoke.Joblight.Optimized.Q24.CompactRow.Auxs.Emit

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open joblight_optimized_compact_q24.optimized

namespace JoblightCompactRowQ24_optimized

/-- A one-based bucket chain. Every successor code is smaller than its predecessor. -/
inductive BucketChain (keys : List I32) (next : List Usize) : Nat → List I32 → Prop
  | nil : BucketChain keys next 0 []
  | link {i : Nat} {key : I32} {code : Usize} {rest : List I32}
      (hk : keys[i]? = some key) (hn : next[i]? = some code)
      (hdecr : code.val ≤ i) (tail : BucketChain keys next code.val rest) :
      BucketChain keys next (i + 1) (key :: rest)

def FoundKey (keys : List I32) (search : I32) (pool : List I32) :
    Option Usize → Prop
  | none => search ∉ pool
  | some i => keys[i.val]? = some search

theorem bucketLookup_spec (keys : alloc.vec.Vec I32) (next : alloc.vec.Vec Usize)
    (search : I32) (head : Usize) (pool : List I32)
    (chain : BucketChain keys.val next.val head.val pool) :
    index.KeyIndex.lookup_loop keys next search head none true ⦃ result =>
      FoundKey keys.val search pool result ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun (code, result, searching) =>
      if searching then
        result = none ∧ ∃ pending, BucketChain keys.val next.val code.val pending ∧
          (search ∈ pending ↔ search ∈ pool)
      else ∃ i : Usize, result = some i ∧ keys.val[i.val]? = some search)
    (measure := fun (code, _, searching) => if searching then code.val + 1 else 0)
  · intro ⟨code, result, searching⟩ hinv
    unfold index.KeyIndex.lookup_loop.body
    cases searching with
    | false =>
      obtain ⟨i, hi, hk⟩ := hinv
      simpa [hi, FoundKey, spec_ok] using hk
    | true =>
      simp only [if_true] at hinv
      obtain ⟨hr, pending, hp, hmem⟩ := hinv
      generalize hcode : code.val = n at hp
      cases hp with
      | nil =>
        have hc : code = 0#usize := UScalar.eq_of_val_eq (by simpa using hcode)
        simp [hc, hr, FoundKey, spec_ok, ← hmem]
      | @link i key succ rest hk hn hdecr ht =>
        have hne : code ≠ 0#usize := by
          intro hc
          have hv := congrArg UScalar.val hc
          simp at hv
          omega
        simp only [if_true, bne_iff_ne, if_pos hne]
        have hsub : code - 1#usize ⦃ ordinal => ordinal.val = i ⦄ := by
          apply spec_mono (Usize.sub_spec (x := code) (y := 1#usize) (by simp; omega))
          intro ordinal ho
          simp at ho
          omega
        apply spec_bind hsub
        intro ordinal ho
        apply spec_bind (index_of_getElem? keys ordinal (by simpa [ho] using hk))
        intro k he
        by_cases hm : key = search
        · simp only [he, if_pos hm, spec_ok]
          exact ⟨⟨ordinal, rfl, by simpa [ho, hm] using hk⟩, by simp⟩
        · simp only [he, if_neg hm]
          apply spec_bind (index_of_getElem? next ordinal (by simpa [ho] using hn))
          intro n nn
          simp only [nn, spec_ok]
          refine ⟨⟨hr, rest, ht, ?_⟩, ?_⟩
          · simpa [Ne.symm hm] using hmem
          · simp only [if_true]
            omega
  · exact ⟨rfl, pool, chain, Iff.rfl⟩

def bucketFor (size : Nat) (key : I32) : Nat :=
  (UScalar.cast .Usize (IScalar.hcast .U32 key)).val % size

def DenseValid (index : index.KeyIndex) : Prop :=
  (∀ key ∈ index.keys.val, 0 ≤ key.val ∧ key.val.toNat < index.slots.val.length) ∧
  ∀ key : I32, 0 ≤ key.val → key.val.toNat < index.slots.val.length →
    ∃ code : Usize, index.slots.val[key.val.toNat]? = some code ∧
      (if code.val = 0 then key ∉ index.keys.val
       else index.keys.val[code.val - 1]? = some key)

def HashValid (index : index.KeyIndex) : Prop :=
  0 < index.slots.val.length ∧ index.next.val.length = index.keys.val.length ∧
  ∀ bucket < index.slots.val.length, ∃ head : Usize, ∃ pool,
    index.slots.val[bucket]? = some head ∧ BucketChain index.keys.val index.next.val head.val pool ∧
    (∀ key, bucketFor index.slots.val.length key = bucket → (key ∈ pool ↔ key ∈ index.keys.val))

def KeyIndexValid (ix : index.KeyIndex) : Prop :=
  ix.keys.val.Nodup ∧ if ix.dense then DenseValid ix else HashValid ix

theorem bucket_spec (ix : index.KeyIndex) (key : I32) (hn : 0 < ix.slots.val.length) :
    ((UScalar.cast .Usize (IScalar.hcast .U32 key)) % ix.slots.len) ⦃ bucket =>
      bucket.val = bucketFor ix.slots.val.length key ⦄ := by
  apply spec_mono (Usize.rem_spec _ (by simpa using Nat.ne_of_gt hn))
  intro bucket hb
  simpa [bucketFor] using hb

theorem lookup_spec (ix : index.KeyIndex) (hv : KeyIndexValid ix) (key : I32) :
    ix.lookup key ⦃ result => FoundKey ix.keys.val key ix.keys.val result ⦄ := by
  unfold index.KeyIndex.lookup
  obtain ⟨_, hv⟩ := hv
  split
  · rename_i hd
    have hvalid : DenseValid ix := by simpa [hd] using hv
    obtain ⟨hrange, hslot⟩ := hvalid
    by_cases hneg : key < 0#i32
    · simp only [if_pos hneg, spec_ok, FoundKey]
      exact fun hm => by have h := (hrange key hm).1; scalar_tac
    · simp only [if_neg hneg]
      have hnonneg : 0 ≤ key.val := by scalar_tac
      apply spec_bind (IScalar.hcast_inBounds_spec .Usize key (by scalar_tac))
      intro pos hp
      have hpos : pos.val = key.val.toNat := by omega
      by_cases hb : pos ≥ ix.slots.len
      · simp only [if_pos hb, spec_ok, FoundKey]
        intro hm
        have h := (hrange key hm).2
        change ix.slots.len.val ≤ pos.val at hb
        simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hb
        omega
      · simp only [if_neg hb]
        have hlt : key.val.toNat < ix.slots.val.length := by
          change ¬ ix.slots.len.val ≤ pos.val at hb
          simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hb
          omega
        obtain ⟨code, hc, hrep⟩ := hslot key hnonneg hlt
        apply spec_bind (index_of_getElem? ix.slots pos (by simpa [hpos] using hc))
        intro c heq
        simp only [heq]
        by_cases hz : code = 0#usize
        · simp [hz, spec_ok, FoundKey] at hrep ⊢
          exact hrep
        · have hn : code.val ≠ 0 := by
            intro h
            exact hz (UScalar.eq_of_val_eq (by simpa using h))
          simp only [if_neg hz, if_neg hn] at hrep ⊢
          apply spec_bind (Usize.sub_spec (x := code) (y := 1#usize) (by simp; omega))
          intro ordinal ho
          simpa [FoundKey, spec_ok, ho] using hrep
  · rename_i hd
    have hvalid : HashValid ix := by simpa [hd] using hv
    obtain ⟨hn, _, hbucket⟩ := hvalid
    simp only [lift, bind_tc_ok]
    apply spec_bind (bucket_spec ix key hn)
    intro bucket hb
    have blt : bucket.val < ix.slots.val.length := by
      rw [hb]
      exact Nat.mod_lt _ hn
    obtain ⟨head, pool, hhead, hchain, hmem⟩ := hbucket bucket.val blt
    apply spec_bind (index_of_getElem? ix.slots bucket hhead)
    intro code hc
    simp only [hc]
    apply spec_mono (bucketLookup_spec ix.keys ix.next key head pool hchain)
    intro found hf
    cases found with
    | none => exact fun hk => hf ((hmem key hb.symm).mpr hk)
    | some g => exact hf

end JoblightCompactRowQ24_optimized
