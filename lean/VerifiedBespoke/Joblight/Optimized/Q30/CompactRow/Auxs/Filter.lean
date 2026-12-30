import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Generated

open Aeneas Aeneas.Std
open joblight_optimized_compact_q30
open optimized.compact.q30

namespace JoblightCompactRowQ30_optimized

def eligibleTitles (titles : List TitleRow) : List (I32 × I32) :=
  (titles.filter fun t => decide (t.production_year.val > 1990)).map fun t => (t.id, t.id)

theorem eligibleTitles_length_le (titles : List TitleRow) :
    (eligibleTitles titles).length ≤ titles.length := by
  simp only [eligibleTitles, List.length_map]
  exact List.length_filter_le _ _

theorem filter_titles (v : alloc.vec.Vec TitleRow) :
    q30_compact_loop0 ⟨0#usize, v.len⟩ v (alloc.vec.Vec.new _) ⦃ res =>
      res.val = eligibleTitles v.val ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun (iter, acc) => iter.end.val = v.val.length ∧
      iter.start.val ≤ iter.end.val ∧ acc.val = eligibleTitles (v.val.take iter.start.val))
    (measure := fun (iter, _) => iter.end.val - iter.start.val)
  · intro ⟨iter, acc⟩ ⟨hend, hstart, hacc⟩
    unfold q30_compact_loop0.body
    simp only [alloc.vec.Vec.index_slice_index]
    step as ⟨next, iter', hnext, hnextEnd⟩
    by_cases h : iter.start.val < iter.end.val
    · simp only [h, if_true] at hnext
      obtain ⟨hn, hstep⟩ := hnext
      simp only [hn]
      have hi : iter.start.val < v.val.length := by omega
      step as ⟨title, htitle⟩
      have htake : v.val.take iter'.start.val =
          v.val.take iter.start.val ++ [v.val[iter.start.val]] := by
        rw [hstep, ← List.take_concat_get hi, List.concat_eq_append]
      have hlen : acc.val.length < Usize.max := by
        have h₁ := eligibleTitles_length_le (v.val.take iter.start.val)
        have h₂ := v.len_ineq
        rw [hacc]
        rw [List.length_take] at h₁
        omega
      have hyear : (optimized.q30.YEAR_GT : I32).val = 1990 := by
        rw [optimized.q30.YEAR_GT]
        decide
      split
      · rename_i hp
        step as ⟨acc', happ⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa [hnextEnd] using hend
        · simpa [hnextEnd, hstep] using h
        · have hp' : title.production_year.val > 1990 := by
            change optimized.q30.YEAR_GT.val < title.production_year.val at hp
            simpa only [hyear] using hp
          simp [happ, htake, eligibleTitles, ← htitle, hp', hacc]
        · simp [hnextEnd, hstep]
          omega
      · rename_i hp
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa [hnextEnd] using hend
        · simpa [hnextEnd, hstep] using h
        · have hp' : ¬ title.production_year.val > 1990 := by
            change ¬ optimized.q30.YEAR_GT.val < title.production_year.val at hp
            simpa only [hyear] using hp
          simp [htake, eligibleTitles, ← htitle, hp', hacc]
        · simp [hnextEnd, hstep]
          omega
    · simp only [h, if_false] at hnext
      obtain ⟨hn, _⟩ := hnext
      simp only [hn, WP.spec_ok]
      have heq : iter.start.val = v.val.length := by omega
      simpa [heq] using hacc
  · simp [eligibleTitles]

end JoblightCompactRowQ30_optimized
