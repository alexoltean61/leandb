import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Generated

open Aeneas Aeneas.Std
open joblight_optimized_compact_q30
open optimized.compact.q30

namespace JoblightCompactRowQ30_optimized

/-- A successful dense size places every title key within the direct-address table. -/
theorem compact_dense_size (titles : alloc.vec.Vec (I32 × I32)) :
    dense_size titles ⦃ out => ∀ size, out = some size →
      size.val ≤ 4194304 ∧ ∀ t ∈ titles.val, 0 ≤ t.1.val ∧ t.1.val < (size.val : Int) ⦄ := by
  unfold dense_size
  apply loop.spec_decr_nat
    (inv := fun (r, largest) => r.end.val = titles.val.length ∧ r.start.val ≤ r.end.val ∧
      0 ≤ largest.val ∧ largest.val < 4194304 ∧
      ∀ t ∈ titles.val.take r.start.val, 0 ≤ t.1.val ∧ t.1.val ≤ largest.val)
    (measure := fun (r, _) => r.end.val - r.start.val)
  · rintro ⟨r, largest⟩ ⟨hend, hstart, hlo, hhi, hprefix⟩
    unfold dense_size_loop.body
    simp only [alloc.vec.Vec.index_slice_index]
    step as ⟨o, r', ho, he⟩
    by_cases h : r.start.val < r.end.val
    · simp only [h, if_true] at ho
      obtain ⟨hn, hs⟩ := ho
      simp only [hn]
      have hi : r.start.val < titles.val.length := by omega
      step as ⟨key, payload, hr⟩
      have hlimit : DENSE_KEY_LIMIT.val = 4194304 := by rw [DENSE_KEY_LIMIT]; decide
      split
      · simp
      · rename_i hnonneg
        split
        · simp
        · rename_i hsmall
          change ¬ key.val < (0#i32).val at hnonneg
          change ¬ DENSE_KEY_LIMIT.val ≤ key.val at hsmall
          have hklo : 0 ≤ key.val := by simpa using hnonneg
          have hkhi : key.val < 4194304 := by simpa [hlimit] using hsmall
          have htake : titles.val.take r'.start.val = titles.val.take r.start.val ++ [(key, payload)] := by
            rw [hs, List.take_succ_eq_append_getElem hi, ← hr]
          have hnextEnd : r'.end.val = titles.val.length := by simpa [he] using hend
          have hnextLe : r'.start.val ≤ r'.end.val := by rw [he, hs]; omega
          have hdecr : r'.end.val - r'.start.val < r.end.val - r.start.val := by rw [he, hs]; omega
          split
          · rename_i hlarge
            change largest.val < key.val at hlarge
            refine ⟨hnextEnd, hnextLe, hklo, hkhi, ?_, hdecr⟩
            intro t ht
            rw [htake, List.mem_append, List.mem_singleton] at ht
            rcases ht with ht | rfl
            · obtain ⟨htlo, hthi⟩ := hprefix _ ht
              change 0 ≤ t.1.val ∧ t.1.val ≤ key.val
              exact ⟨htlo, by omega⟩
            · exact ⟨hklo, le_rfl⟩
          · rename_i hlarge
            change ¬ largest.val < key.val at hlarge
            refine ⟨hnextEnd, hnextLe, hlo, hhi, ?_, hdecr⟩
            intro t ht
            rw [htake, List.mem_append, List.mem_singleton] at ht
            rcases ht with ht | rfl
            · exact hprefix _ ht
            · change 0 ≤ key.val ∧ key.val ≤ largest.val
              exact ⟨hklo, by omega⟩
    · simp only [h, if_false] at ho
      obtain ⟨hn, _⟩ := ho
      simp only [hn]
      have hcast : 0 ≤ largest.val ∧ largest.val ≤ UScalar.max .Usize :=
        ⟨hlo, by rw [UScalar.max_USize_eq]; scalar_tac⟩
      step with IScalar.hcast_inBounds_spec .Usize largest hcast as ⟨n, hnval⟩
      step as ⟨size, hsize⟩
      intro result hresult
      cases hresult
      have hfull : titles.val.take r.start.val = titles.val := List.take_of_length_le (by omega)
      rw [hfull] at hprefix
      refine ⟨?_, ?_⟩
      · omega
      · intro t ht
        obtain ⟨htlo, hthi⟩ := hprefix t ht
        exact ⟨htlo, by omega⟩
  · simp

private theorem shared_dense_size_loop (rows : alloc.vec.Vec (I32 × I32)) :
    optimized.index.dense_size_loop ⟨0#usize, rows.len⟩ rows true 0#i32 ⦃ suitable largest =>
      0 ≤ largest.val ∧ largest.val < 4194304 ∧
      (suitable = true → ∀ t ∈ rows.val, 0 ≤ t.1.val ∧ t.1.val ≤ largest.val) ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun (r, suitable, largest) => r.end.val = rows.val.length ∧ r.start.val ≤ r.end.val ∧
      0 ≤ largest.val ∧ largest.val < 4194304 ∧
      (suitable = true → ∀ t ∈ rows.val.take r.start.val, 0 ≤ t.1.val ∧ t.1.val ≤ largest.val))
    (measure := fun (r, _, _) => r.end.val - r.start.val)
  · rintro ⟨r, suitable, largest⟩ ⟨hend, hstart, hlo, hhi, hprefix⟩
    unfold optimized.index.dense_size_loop.body
    simp only [alloc.vec.Vec.index_slice_index]
    step as ⟨o, r', ho, he⟩
    by_cases h : r.start.val < r.end.val
    · simp only [if_pos h] at ho
      obtain ⟨hn, hs⟩ := ho
      simp only [hn]
      have hi : r.start.val < rows.val.length := by omega
      step as ⟨key, payload, hget⟩
      have hlimit : optimized.index.DENSE_LIMIT.val = 4194304 := by
        rw [optimized.index.DENSE_LIMIT]
        decide
      have hnextEnd : r'.end.val = rows.val.length := by simpa [he] using hend
      have hnextLe : r'.start.val ≤ r'.end.val := by rw [he, hs]; omega
      have hdecr : r'.end.val - r'.start.val < r.end.val - r.start.val := by rw [he, hs]; omega
      split
      · exact ⟨hnextEnd, hnextLe, hlo, hhi, by simp, hdecr⟩
      · rename_i hnonneg
        split
        · exact ⟨hnextEnd, hnextLe, hlo, hhi, by simp, hdecr⟩
        · rename_i hsmall
          change ¬ key.val < (0#i32).val at hnonneg
          change ¬ optimized.index.DENSE_LIMIT.val ≤ key.val at hsmall
          have hklo : 0 ≤ key.val := by simpa using hnonneg
          have hkhi : key.val < 4194304 := by simpa [hlimit] using hsmall
          have htake : rows.val.take r'.start.val = rows.val.take r.start.val ++ [(key, payload)] := by
            rw [hs, List.take_succ_eq_append_getElem hi, ← hget]
          split
          · rename_i hlarge
            change largest.val < key.val at hlarge
            refine ⟨hnextEnd, hnextLe, hklo, hkhi, ?_, hdecr⟩
            intro htflag t ht
            rw [htake, List.mem_append, List.mem_singleton] at ht
            rcases ht with ht | rfl
            · obtain ⟨htlo, hthi⟩ := hprefix htflag _ ht
              change 0 ≤ t.1.val ∧ t.1.val ≤ key.val
              exact ⟨htlo, by omega⟩
            · exact ⟨hklo, le_rfl⟩
          · rename_i hlarge
            change ¬ largest.val < key.val at hlarge
            refine ⟨hnextEnd, hnextLe, hlo, hhi, ?_, hdecr⟩
            intro htflag t ht
            rw [htake, List.mem_append, List.mem_singleton] at ht
            rcases ht with ht | rfl
            · exact hprefix htflag _ ht
            · change 0 ≤ key.val ∧ key.val ≤ largest.val
              exact ⟨hklo, by omega⟩
    · simp only [if_neg h] at ho
      obtain ⟨hn, _⟩ := ho
      simp only [hn, WP.spec_ok]
      have hfull : rows.val.take r.start.val = rows.val := List.take_of_length_le (by omega)
      exact ⟨hlo, hhi, by simpa only [hfull] using hprefix⟩
  · simp

theorem shared_dense_size (rows : alloc.vec.Vec (I32 × I32)) :
    optimized.index.dense_size rows ⦃ size =>
      size.val ≤ 4194304 ∧ (size.val ≠ 0 →
        ∀ t ∈ rows.val, 0 ≤ t.1.val ∧ t.1.val < (size.val : Int)) ⦄ := by
  unfold optimized.index.dense_size
  step with shared_dense_size_loop as ⟨suitable, largest, hlo, hhi, hkeys⟩
  split
  · rename_i ht
    have hcast : 0 ≤ largest.val ∧ largest.val ≤ UScalar.max .Usize :=
      ⟨hlo, by rw [UScalar.max_USize_eq]; scalar_tac⟩
    step with IScalar.hcast_inBounds_spec .Usize largest hcast as ⟨n, hn⟩
    step as ⟨size, hsize⟩
    refine ⟨by omega, ?_⟩
    intro _ t htmem
    obtain ⟨htlo, hthi⟩ := hkeys ht t htmem
    exact ⟨htlo, by omega⟩
  · simp

end JoblightCompactRowQ30_optimized
