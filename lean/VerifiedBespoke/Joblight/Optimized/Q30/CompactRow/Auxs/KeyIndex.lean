import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.HashLookup
import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Initialize
import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.DenseSize

open Aeneas Aeneas.Std
open joblight_optimized_compact_q30
open optimized.index

namespace JoblightCompactRowQ30_optimized

def DirectIndex (index : KeyIndex) : Prop :=
  index.dense = true ∧ ∀ key : I32,
    if h : 0 ≤ key.val ∧ key.val.toNat < index.slots.val.length then
      let code := index.slots.val[key.val.toNat]
      if code.val = 0 then key ∉ index.keys.val
      else index.keys.val[code.val - 1]? = some key
    else key ∉ index.keys.val

private theorem cast_direct_key (key : I32) (hn : 0 ≤ key.val) :
    (IScalar.hcast .Usize key).val = key.val.toNat := by
  have hbound : key.val ≤ UScalar.max .Usize := by rw [UScalar.max_USize_eq]; scalar_tac
  have h := IScalar.hcast_inBounds_spec .Usize key ⟨hn, hbound⟩
  simp only [lift, WP.spec_ok] at h
  omega

theorem direct_lookup (index : KeyIndex) (key : I32) (hindex : DirectIndex index) :
    index.lookup key ⦃ found => LookupResult index.keys key (key ∈ index.keys.val) found ⦄ := by
  have ⟨hd, hslots⟩ := hindex
  have hs := hslots key
  unfold KeyIndex.lookup
  simp only [hd, if_true, lift, bind_tc_ok, alloc.vec.Vec.index_slice_index]
  split
  · rename_i hlt
    change key.val < (0#i32).val at hlt
    have hlt' : ¬ 0 ≤ key.val := by simpa using hlt
    have hf : ¬ (0 ≤ key.val ∧ key.val.toNat < index.slots.val.length) := fun hp => hlt' hp.1
    simpa only [dif_neg hf, WP.spec_ok, LookupResult] using hs
  · rename_i hge
    change ¬ key.val < (0#i32).val at hge
    have hge' : 0 ≤ key.val := by simpa using hge
    have hcast := cast_direct_key key hge'
    split
    · rename_i hb
      have hle : index.slots.val.length ≤ key.val.toNat := by
        change index.slots.val.length ≤ (IScalar.hcast .Usize key).val at hb
        simpa only [hcast] using hb
      have hf : ¬ (0 ≤ key.val ∧ key.val.toNat < index.slots.val.length) :=
        fun hp => (Nat.not_lt_of_ge hle) hp.2
      simpa only [dif_neg hf, WP.spec_ok, LookupResult] using hs
    · rename_i hb
      have hlt : (IScalar.hcast .Usize key).val < index.slots.val.length := Nat.lt_of_not_ge hb
      have hlt' : key.val.toNat < index.slots.val.length := by simpa only [hcast] using hlt
      simp only [dif_pos (And.intro hge' hlt')] at hs
      step as ⟨code, hc⟩
      have hc' : index.slots.val[key.val.toNat] = code := by simpa only [hcast] using hc.symm
      rw [hc'] at hs
      split
      · rename_i hz
        have hz' : code.val = 0 := hz ▸ (by simp)
        simpa only [if_pos hz', WP.spec_ok, LookupResult] using hs
      · rename_i hz
        have hz' : code.val ≠ 0 := fun hzero => hz (UScalar.eq_of_val_eq (by simpa using hzero))
        simp only [if_neg hz'] at hs
        step as ⟨ordinal, hord⟩
        simpa only [LookupResult, hord] using hs

private theorem direct_update (index : KeyIndex) (key : I32) (keys' : alloc.vec.Vec I32)
    (hindex : DirectIndex index) (hlo : 0 ≤ key.val) (hhi : key.val.toNat < index.slots.val.length)
    (hnew : keys'.val = index.keys.val ++ [key]) :
    DirectIndex { index with
      keys := keys'
      slots := index.slots.set (IScalar.hcast .Usize key) keys'.len } := by
  let slot := IScalar.hcast .Usize key
  let slots' := index.slots.set slot keys'.len
  have hslot : slot.val = key.val.toNat := cast_direct_key key hlo
  have hlen : slots'.val.length = index.slots.val.length := by simp [slots', alloc.vec.Vec.set_val_eq]
  refine ⟨hindex.1, ?_⟩
  intro x
  have hx := hindex.2 x
  change (if h : 0 ≤ x.val ∧ x.val.toNat < slots'.val.length then
    let c := slots'.val[x.val.toNat]
    if c.val = 0 then x ∉ keys'.val else keys'.val[c.val - 1]? = some x
    else x ∉ keys'.val)
  by_cases he : x = key
  · subst x
    rw [dif_pos ⟨hlo, hlen.symm ▸ hhi⟩]
    have hg : slots'.val[key.val.toNat]? = some keys'.len := by
      simp [slots', alloc.vec.Vec.set_val_eq, hslot, hhi]
    have he := (List.getElem?_eq_some_iff.mp hg).2
    have hc : keys'.len.val = index.keys.val.length + 1 := by simp [hnew]
    rw [he, if_neg (by omega), hc]
    simp [hnew]
  · by_cases hb : 0 ≤ x.val ∧ x.val.toNat < index.slots.val.length
    · rw [dif_pos ⟨hb.1, hlen.symm ▸ hb.2⟩]
      simp only [dif_pos hb] at hx
      have hn : slot.val ≠ x.val.toNat := by
        rw [hslot]
        intro heq
        apply he
        apply IScalar.eq_of_val_eq
        omega
      have hg : slots'.val[x.val.toNat]? = some index.slots.val[x.val.toNat] := by
        simp only [slots', alloc.vec.Vec.set_val_eq, List.getElem?_set, if_neg hn,
          List.getElem?_eq_getElem hb.2]
      have hc := (List.getElem?_eq_some_iff.mp hg).2
      rw [hc]
      dsimp only
      split
      · rename_i hzero
        simp only [if_pos hzero] at hx
        simp [hnew, hx, he]
      · rename_i hzero
        simp only [if_neg hzero] at hx
        have hbound := (List.getElem?_eq_some_iff.mp hx).1
        simpa only [hnew, List.getElem?_append_left hbound] using hx
    · rw [dif_neg (fun hn => hb ⟨hn.1, hlen ▸ hn.2⟩)]
      simp only [dif_neg hb] at hx
      simp [hnew, hx, he]

theorem direct_insert (index : KeyIndex) (key : I32) (h : DirectIndex index)
    (hlo : 0 ≤ key.val) (hhi : key.val.toNat < index.slots.val.length)
    (hcap : index.keys.val.length < Usize.max) :
    index.insert key ⦃ result => DirectIndex result ∧ result.slots.val.length = index.slots.val.length ∧
      (result.keys.val = index.keys.val ∨
        (result.keys.val = index.keys.val ++ [key] ∧ key ∉ index.keys.val)) ∧
      ∀ x, x ∈ result.keys.val ↔ x ∈ index.keys.val ∨ x = key ⦄ := by
  unfold KeyIndex.insert
  step with direct_lookup index key h as ⟨found, hf⟩
  cases found with
  | some ord =>
    have hget : index.keys.val[ord.val]? = some key := hf
    obtain ⟨hord, heq⟩ := List.getElem?_eq_some_iff.mp hget
    have hmem : key ∈ index.keys.val := heq ▸ List.getElem_mem hord
    refine ⟨h, rfl, Or.inl rfl, ?_⟩
    intro x
    exact ⟨Or.inl, fun hx => hx.elim id (fun e => e.symm ▸ hmem)⟩
  | none =>
    have hnot : key ∉ index.keys.val := hf
    simp only [h.1, if_true, lift, bind_tc_ok]
    step as ⟨keys', hkeys'⟩
    have hslot : (IScalar.hcast .Usize key).val < index.slots.val.length := by
      simpa only [cast_direct_key key hlo] using hhi
    step as ⟨_, write, _, hwrite⟩
    simp only [hwrite]
    refine ⟨by simpa only [h.1] using direct_update index key keys' h hlo hhi hkeys',
      ?_, Or.inr ⟨hkeys', hnot⟩, ?_⟩
    · simp [alloc.vec.Vec.set_val_eq]
    · simp [hkeys']

private theorem direct_new_loop (rows : alloc.vec.Vec (I32 × I32)) (slots : alloc.vec.Vec Usize)
    (size : Nat) (hzero : slots.val = List.replicate size 0#usize)
    (hbound : ∀ row ∈ rows.val, 0 ≤ row.1.val ∧ row.1.val.toNat < size) :
    KeyIndex.new_loop ⟨0#usize, rows.len⟩ rows
      ⟨alloc.vec.Vec.new I32, slots, alloc.vec.Vec.new Usize, true⟩ ⦃ index =>
        DirectIndex index ∧ index.keys.val.length ≤ rows.val.length ∧ index.keys.val.Nodup ∧
          ∀ key, key ∈ index.keys.val ↔ key ∈ rows.val.map Prod.fst ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun (r, index) => r.end.val = rows.val.length ∧ r.start.val ≤ r.end.val ∧
      DirectIndex index ∧ index.slots.val.length = size ∧ index.keys.val.length ≤ r.start.val ∧
      index.keys.val.Nodup ∧ ∀ key, key ∈ index.keys.val ↔ key ∈ (rows.val.take r.start.val).map Prod.fst)
    (measure := fun (r, _) => r.end.val - r.start.val)
  · rintro ⟨r, index⟩ ⟨he, hsle, hinv, hsize, hlen, hnodup, hkeys⟩
    unfold KeyIndex.new_loop.body
    simp only [alloc.vec.Vec.index_slice_index]
    step as ⟨o, r', ho, hrend⟩
    by_cases h : r.start.val < r.end.val
    · simp only [if_pos h] at ho
      obtain ⟨hn, hnext⟩ := ho
      simp only [hn]
      have hi : r.start.val < rows.val.length := by omega
      step as ⟨key, payload, hrow⟩
      have hcap : index.keys.val.length < Usize.max := by
        have := rows.len_ineq
        omega
      have hm : (key, payload) ∈ rows.val := hrow.symm ▸ List.getElem_mem hi
      obtain ⟨hlo, hhi⟩ := hbound _ hm
      have hhi' : key.val.toNat < index.slots.val.length := hsize ▸ hhi
      step with direct_insert index key hinv hlo hhi' hcap as ⟨idx, hidx, hslots, hidxLen, hmem⟩
      refine ⟨?_, ?_, hidx, hslots.trans hsize, ?_, ?_, ?_, ?_⟩
      · simpa only [hrend] using he
      · rw [hrend, hnext]
        omega
      · rw [hnext]
        rcases hidxLen with hl | ⟨hl, _⟩
        · rw [hl]
          omega
        · rw [hl, List.length_append]
          simp only [List.length_singleton]
          omega
      · rcases hidxLen with hl | ⟨hl, hf⟩
        · simpa only [hl] using hnodup
        · simpa only [hl] using append_key_nodup hnodup hf
      · intro x
        rw [hmem, hkeys, hnext, List.take_succ_eq_append_getElem hi, ← hrow]
        simp
      · simp only [hrend, hnext]
        omega
    · simp only [if_neg h] at ho
      obtain ⟨hn, _⟩ := ho
      simp only [hn, WP.spec_ok]
      refine ⟨hinv, by omega, hnodup, ?_⟩
      have hfull : rows.val.take r.start.val = rows.val := List.take_of_length_le (by omega)
      simpa only [hfull] using hkeys
  · refine ⟨by simp, by simp, ?_, by simp [hzero], by simp, by simp, by simp⟩
    refine ⟨rfl, ?_⟩
    intro key
    by_cases h : 0 ≤ key.val ∧ key.val.toNat < slots.val.length
    · rw [dif_pos h]
      have hz : slots.val[key.val.toNat] = 0#usize := by
        have hget : slots.val[key.val.toNat]? = some 0#usize := by
          have hi := h.2
          rw [hzero, List.length_replicate] at hi
          simp [hzero, hi]
        exact (List.getElem?_eq_some_iff.mp hget).2
      simp [hz]
    · simp [dif_neg h]

/-- The key index covers every input key, and every indexed key came
from the input column. Successful lookups supply an ordinal in the keys vector. -/
def KeyMatches (rows : List (I32 × I32)) (index : KeyIndex) : Prop :=
  index.keys.val.length ≤ rows.length ∧ index.keys.val.Nodup ∧ ∀ key,
    index.lookup key ⦃ found => LookupResult index.keys key (key ∈ rows.map Prod.fst) found ⦄ ∧
      (key ∈ index.keys.val ↔ key ∈ rows.map Prod.fst)

theorem key_index_new (rows : alloc.vec.Vec (I32 × I32)) :
    KeyIndex.new rows ⦃ index => KeyMatches rows.val index ⦄ := by
  unfold KeyIndex.new
  step with shared_dense_size rows as ⟨direct, _, hkeys⟩
  by_cases h : direct.val > 0
  · have hgt : direct > 0#usize := by simpa using h
    simp only [if_pos hgt, bind_tc_ok]
    step with fallback_filled as ⟨slots, hslots⟩
    have hbounds : ∀ row ∈ rows.val, 0 ≤ row.1.val ∧ row.1.val.toNat < direct.val := by
      intro row hr
      obtain ⟨hlo, hhi⟩ := hkeys (by omega) row hr
      exact ⟨hlo, by omega⟩
    rw [show decide (direct > 0#usize) = true from decide_eq_true hgt]
    step with direct_new_loop rows slots direct.val hslots hbounds as ⟨index, hi, hlen, hnodup, hmem⟩
    refine ⟨hlen, hnodup, ?_⟩
    intro key
    refine ⟨?_, hmem key⟩
    apply WP.spec_mono (direct_lookup index key hi)
    intro o ho
    cases o with
    | none => exact fun hm => ho ((hmem key).mpr hm)
    | some _ => exact ho
  · have hngt : ¬ direct > 0#usize := by simpa using h
    simp only [if_neg hngt]
    have hsize :
        (if rows.len > 0#usize then Result.ok rows.len else Result.ok 1#usize) ⦃ size => 0 < size.val ⦄ := by
      split
      · rename_i hl
        simpa only [WP.spec_ok] using (show 0 < rows.len.val by scalar_tac)
      · simp
    step with hsize as ⟨size, hpos⟩
    step with fallback_filled as ⟨slots, hslots⟩
    rw [show decide (direct > 0#usize) = false from decide_eq_false hngt]
    step with hash_new_loop rows slots size.val hslots hpos as ⟨index, hi, hlen, hnodup, hmem⟩
    refine ⟨hlen, hnodup, ?_⟩
    intro key
    refine ⟨?_, hmem key⟩
    apply WP.spec_mono (hash_lookup index key hi)
    intro o ho
    cases o with
    | none => exact fun hm => ho ((hmem key).mpr hm)
    | some _ => exact ho

end JoblightCompactRowQ30_optimized
