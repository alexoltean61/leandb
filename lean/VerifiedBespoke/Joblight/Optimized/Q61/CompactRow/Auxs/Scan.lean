import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Auxs.Loops

open Aeneas Aeneas.Std Result
open joblight_optimized_compact_q61

namespace JoblightCompactRowQ61_optimized

open optimized.compact.q61

def infoPairs (code : I32) (rows : List MovieInfo) : List (I32 × I32) :=
  (rows.filter fun row => decide (row.info_type_id = code)).map fun row =>
    (row.movie_id, row.id)

theorem infoPairs_append (code : I32) (xs ys : List MovieInfo) :
    infoPairs code (xs ++ ys) = infoPairs code xs ++ infoPairs code ys := by
  simp [infoPairs]

theorem infoPairs_length_le (code : I32) (xs : List MovieInfo) :
    (infoPairs code xs).length ≤ xs.length := by
  simpa [infoPairs] using
    (List.length_filter_le (p := fun row : MovieInfo => decide (row.info_type_id = code)) xs)

theorem filter_info_idx_spec (rows : alloc.vec.Vec MovieInfo) :
    optimized.q61.execute_loop0 ⟨0#usize, rows.len⟩ rows
      (alloc.vec.Vec.new (I32 × I32)) ⦃ output =>
      output.val = infoPairs 100#i32 rows.val ⦄ := by
  unfold optimized.q61.execute_loop0
  apply loop.spec_decr_nat
    (measure := fun (it, _) => it.end.val - it.start.val)
    (inv := fun (it, out) => it.end.val = rows.val.length ∧ it.start.val ≤ it.end.val ∧
      out.val = infoPairs 100#i32 (rows.val.take it.start.val))
  · intro ⟨it, out⟩ ⟨hend, hbound, hout⟩
    unfold optimized.q61.execute_loop0.body
    by_cases h : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec
      simp only [r_post1]
      have hi : it.start.val < rows.val.length := by omega
      step
      have hnewend := congrArg UScalar.val r_post3
      have htake := List.take_succ_eq_append_getElem hi
      rw [← row_post] at htake
      have hcap : out.val.length < Usize.max := by
        have hlen := infoPairs_length_le 100#i32 (rows.val.take it.start.val)
        rw [List.length_take] at hlen
        have := rows.property
        rw [hout]
        omega
      split
      · rename_i heq
        step
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [r_post2, htake, infoPairs_append]
        simp only [infoPairs, hout, info_idx1_post, List.filter_cons, heq, decide_true, if_true, List.filter_nil, List.map_cons, List.map_nil]
      · rename_i hne
        simp only [WP.spec_ok]
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [r_post2, htake, infoPairs_append]
        simp only [infoPairs, hout, List.filter_cons, hne, decide_false, Bool.false_eq_true, if_false, List.filter_nil, List.map_nil, List.append_nil]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec
      simp only [r_post1, WP.spec_ok]
      have he : it.start.val = rows.val.length := by omega
      simpa [he] using hout
  · simp [infoPairs]

/-- Filled vectors preserve the requested length and value at every index. -/
theorem filled_spec (len value : Usize) :
    optimized.index.filled len value ⦃ result =>
      result.val = List.replicate len.val value ⦄ := by
  unfold optimized.index.filled optimized.index.filled_loop
  apply loop.spec_decr_nat
    (measure := fun (it, _) => it.end.val - it.start.val)
    (inv := fun (it, out) => it.end = len ∧ it.start.val ≤ len.val ∧
      out.val = List.replicate it.start.val value)
  · intro ⟨it, out⟩ ⟨hend, hbound, hout⟩
    unfold optimized.index.filled_loop.body
    by_cases h : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec
      simp only [r_post1]
      have hcap : out.val.length < Usize.max := by
        have hmax : len.val ≤ Usize.max := by scalar_tac
        rw [hout, List.length_replicate]
        rw [hend] at h
        omega
      step
      refine ⟨r_post3.trans hend, ?_, ?_, ?_⟩
      · rw [r_post2, ← hend]; omega
      · simp [*, List.replicate_succ']
      · rw [r_post2, r_post3]; omega
    · step with core.iter.range.IteratorRange.next_Usize_none_spec
      simp only [r_post1, WP.spec_ok]
      have he : it.start.val = len.val := by rw [hend] at h; omega
      simpa [he] using hout
  · simp

end JoblightCompactRowQ61_optimized
