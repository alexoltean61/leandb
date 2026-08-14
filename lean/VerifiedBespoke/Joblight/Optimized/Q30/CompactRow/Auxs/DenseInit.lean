import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Model

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_optimized_compact_q30
open optimized.compact.q30

namespace JoblightCompactRowQ30_optimized

set_option maxHeartbeats 2000000

def denseSlots (rows : List KeyRow) : List Nat := rows.map (fun row => denseKey row.1)

theorem denseKey_nonneg (key : I32) (h : 0 ≤ key.val) : (denseKey key : Int) = key.val := by
  have hc := IScalar.hcast_inBounds_spec .Usize key ⟨h, by scalar_tac⟩
  simpa only [denseKey, lift, WP.spec_ok] using hc

@[step]
theorem dense_size_spec (titles : Vec KeyRow) :
    dense_size titles ⦃ result => ∀ size, result = some size →
      size.val ≤ 4194304 ∧ ∀ j ∈ denseSlots titles.val, j < size.val ⦄ := by
  unfold dense_size dense_size_loop
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, largest⟩ =>
      iter.end = titles.len ∧ iter.start ≤ iter.end ∧
      0 ≤ largest.val ∧ largest.val < 4194304 ∧
      ∀ j key value, j < iter.start.val → titles.val[j]? = some (key, value) →
        0 ≤ key.val ∧ key.val ≤ largest.val)
    (measure := fun (iter, _) => iter.end.val - iter.start.val)
  · rintro ⟨iter, largest⟩ ⟨hend, hstart, hlo, hhi, hall⟩
    dsimp only
    unfold dense_size_loop.body
    step
    split
    · step with IScalar.hcast_inBounds_spec .Usize largest (by constructor <;> scalar_tac)
        as ⟨last, hlast⟩
      step as ⟨size, hsize⟩
      intro s hs
      cases hs
      refine ⟨by scalar_tac, ?_⟩
      intro j hj
      obtain ⟨⟨key, value⟩, hmem, hkey⟩ := List.mem_map.mp hj
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
      have hb := (List.getElem?_eq_some_iff.mp hk).1
      obtain ⟨hkeylo, hkeyhi⟩ := hall k key value (by grind) hk
      have hd := denseKey_nonneg key hkeylo
      change denseKey key = j at hkey
      omega
    next i =>
      simp at o_post1
      step as ⟨key, value, hrow⟩
      have hcur : titles.val[iter.start.val]? = some (key, value) := by grind
      have hkeep (new : I32) (hmon : largest.val ≤ new.val)
          (hk : 0 ≤ key.val ∧ key.val ≤ new.val) :
          ∀ j key' value', j < iter1.start.val → titles.val[j]? = some (key', value') →
            0 ≤ key'.val ∧ key'.val ≤ new.val := by
        intro j key' value' hj hget
        by_cases hold : j < iter.start.val
        · obtain ⟨hl, hu⟩ := hall j key' value' hold hget
          exact ⟨hl, hu.trans hmon⟩
        · have heq : j = iter.start.val := by grind
          have : key' = key := by grind
          simpa [this] using hk
      split
      · simp
      · split
        · simp
        · split
          · simp only [WP.spec_ok]
            refine ⟨by grind, by grind, by scalar_tac, ?_, ?_, by grind⟩
            · simp only [DENSE_KEY_LIMIT] at *
              scalar_tac
            · exact hkeep key (by scalar_tac) ⟨by scalar_tac, le_rfl⟩
          · simp only [WP.spec_ok]
            refine ⟨by grind, by grind, hlo, hhi, ?_, by grind⟩
            exact hkeep largest le_rfl (by constructor <;> scalar_tac)
  · simp

@[step]
theorem dense_init_positions_spec (size : Usize) :
    DenseTitleIndex.new_loop0 { start := 0#usize, «end» := size } (Vec.new U32)
      ⦃ positions => positions.val = List.replicate size.val 0#u32 ⦄ := by
  unfold DenseTitleIndex.new_loop0
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, positions⟩ => iter.end = size ∧ iter.start ≤ size ∧
      positions.val = List.replicate iter.start.val 0#u32)
    (measure := fun (iter, _) => size.val - iter.start.val)
  · rintro ⟨iter, positions⟩ ⟨hend, hstart, hvals⟩
    dsimp only
    unfold DenseTitleIndex.new_loop0.body
    step
    split
    · simp only [WP.spec_ok]
      have he : iter.start = size := by grind
      simpa [he] using hvals
    next i =>
      simp at o_post1
      have hcap : positions.val.length < Usize.max := by
        simp only [hvals, List.length_replicate]
        scalar_tac
      step as ⟨positions1, hpositions1⟩
      refine ⟨by grind, by grind, ?_, by grind⟩
      rw [hpositions1, hvals, o_post1.2.2]
      exact List.replicate_succ'.symm
  · simp

@[step]
theorem dense_init_payloads_spec (size : Usize) :
    DenseTitleIndex.new_loop3 { start := 0#usize, «end» := size } (Vec.new I32)
      ⦃ values => values.val = List.replicate size.val 0#i32 ⦄ := by
  unfold DenseTitleIndex.new_loop3
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, values⟩ => iter.end = size ∧ iter.start ≤ size ∧
      values.val = List.replicate iter.start.val 0#i32)
    (measure := fun (iter, _) => size.val - iter.start.val)
  · rintro ⟨iter, values⟩ ⟨hend, hstart, hvals⟩
    dsimp only
    unfold DenseTitleIndex.new_loop3.body
    step
    split
    · simp only [WP.spec_ok]
      have he : iter.start = size := by grind
      simpa [he] using hvals
    next i =>
      simp at o_post1
      have hcap : values.val.length < Usize.max := by
        simp only [hvals, List.length_replicate]
        scalar_tac
      step as ⟨values1, hvalues1⟩
      refine ⟨by grind, by grind, ?_, by grind⟩
      rw [hvalues1, hvals, o_post1.2.2]
      exact List.replicate_succ'.symm
  · simp

def DenseMarkRep (size : Nat) (positions : Vec U32) (titles : List Nat) : Prop :=
  positions.val.length = size ∧ titles.Nodup ∧ ∀ j, j < size → ∃ v,
    positions.val[j]? = some v ∧ v.val = if j ∈ titles then 1 else 0

@[step]
theorem dense_mark_titles_spec (titles : Vec KeyRow) (size : Nat) (positions : Vec U32)
    (hslots : ∀ j ∈ denseSlots titles.val, j < size)
    (hzero : positions.val = List.replicate size 0#u32) :
    mark_titles titles positions ⦃ result => result.1 = true →
      DenseMarkRep size result.2 (denseSlots titles.val) ⦄ := by
  unfold mark_titles mark_titles_loop
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, slots⟩ => iter.end = titles.len ∧ iter.start ≤ iter.end ∧
      DenseMarkRep size slots (denseSlots (titles.val.take iter.start.val)))
    (measure := fun (iter, _) => iter.end.val - iter.start.val)
  · rintro ⟨iter, slots⟩ ⟨hend, hstart, hlen, hnodup, hvals⟩
    dsimp only
    unfold mark_titles_loop.body
    step
    split
    · simp only [WP.spec_ok]
      have he : iter.start.val = titles.val.length := by grind
      intro _
      simpa [DenseMarkRep, he] using And.intro hlen (And.intro hnodup hvals)
    next i =>
      simp at o_post1
      step as ⟨movie, value, hrow⟩
      let key := IScalar.hcast .Usize movie
      simp only [lift, bind_tc_ok]
      have hrow' : titles.val[iter.start.val]? = some (movie, value) := by grind
      have htake : denseSlots (titles.val.take iter1.start.val) =
          denseSlots (titles.val.take iter.start.val) ++ [key.val] := by
        rw [o_post1.2.2, List.take_add_one, hrow']
        simp [denseSlots, key, denseKey]
      have hkey : key.val < size := by
        apply hslots
        exact List.mem_map.mpr ⟨(movie, value), List.mem_of_getElem? hrow', rfl⟩
      obtain ⟨old, hold, holdval⟩ := hvals key.val hkey
      have hlookup : slots.index_usize key = ok old := by simp [Vec.index_usize, hold]
      rw [hlookup, bind_tc_ok]
      split
      · simp
      next hnot =>
        have hpos : key.val < slots.val.length := by omega
        step as ⟨previous, back, hprevious, hback⟩
        have hnew : key.val ∉ denseSlots (titles.val.take iter.start.val) := by
          intro hm
          rw [if_pos hm] at holdval
          scalar_tac
        rw [hback]
        refine ⟨by grind, by grind, ?_, by grind⟩
        refine ⟨by simpa [Vec.set] using hlen, ?_, ?_⟩
        · rw [htake, List.nodup_append_comm]
          exact List.nodup_cons.mpr ⟨hnew, hnodup⟩
        · intro j hj
          rw [htake]
          by_cases hsame : key.val = j
          · subst j
            refine ⟨1#u32, ?_, by simp⟩
            change ((slots.set key 1#u32).val)[key.val]? = _
            simp only [Vec.set, List.getElem?_set, if_pos hpos, ite_true]
          · obtain ⟨v, hv, hval⟩ := hvals j hj
            refine ⟨v, ?_, by simpa [List.mem_append, Ne.symm hsame] using hval⟩
            change ((slots.set key 1#u32).val)[j]? = _
            simpa only [Vec.set, List.getElem?_set, if_neg hsame] using hv
  · refine ⟨by simp, by scalar_tac, ?_⟩
    refine ⟨by simp [hzero], by simp [denseSlots], ?_⟩
    intro j hj
    exact ⟨0#u32, by simp [hzero, hj], by simp [denseSlots]⟩

end JoblightCompactRowQ30_optimized
