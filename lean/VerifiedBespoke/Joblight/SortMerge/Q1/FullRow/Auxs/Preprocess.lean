import VerifiedBespoke.Joblight.SortMerge.Q1.FullRow.Auxs.Enumerate
import VerifiedBespoke.Joblight.SortMerge.Q1.FullRow.Auxs.Pending
import VerifiedBespoke.Joblight.SortMerge.Q1.FullRow.Auxs.Collect

open Aeneas Aeneas.Std alloc.vec Result
open joblight_sort_merge_q1.schema joblight_sort_merge_q1.sort_merge
open JOBLight
open scoped JOBLight

namespace JoblightSortMergeQ1

/-- Preprocessing reduces the extracted query to its sorted-input traversal contract. -/
theorem q1_spec_of_traversal (db : Db)
    (hsize : (db.movie_companies.val).length * (db.titles.val).length *
      (db.movie_info_idxs.val).length ≤ Usize.max)
    (htraverse : ∀ (inputs : Vec (Vec KeyRow)) (positions : Vec Usize),
      inputs.val.length = 3 → InputsSorted inputs → PositionsValid inputs positions →
      (∀ r, r < 3 → positions.val[r]!.val = 0) →
      inputs.val[0]!.val.length * inputs.val[1]!.val.length *
        inputs.val[2]!.val.length ≤ Usize.max →
      q1.query_loop3 positions inputs (Vec.new RowMcTMiIdx) ⦃ res =>
        ∀ tuple, tuple ∈ ↟res ↔
          ProjectedWitness inputs.val[0]!.val inputs.val[1]!.val
            inputs.val[2]!.val tuple ⦄) :
    q1.q1 db ⦃ res => ↟res = q1_fol.output ↟db ⦄ := by
  unfold q1.q1 q1.query
  step as ⟨mc, hmc⟩
  step as ⟨mc1, hmcp, hmcs⟩
  step as ⟨inputs, hinputs⟩
  step as ⟨positions, hpositions⟩
  step as ⟨ts, hts⟩
  step as ⟨ts1, htsp, htss⟩
  step as ⟨inputs1, hinputs1⟩
  step as ⟨positions1, hpositions1⟩
  step as ⟨mi, hmi⟩
  step as ⟨mi1, hmip, hmis⟩
  step as ⟨inputs2, hinputs2⟩
  step as ⟨positions2, hpositions2⟩
  have hins : inputs2.val = [mc1, ts1, mi1] := by
    simp [hinputs2, hinputs1, hinputs]
  have hpos : positions2.val = [0#usize, 0#usize, 0#usize] := by
    simp [hpositions2, hpositions1, hpositions]
  have hlen : inputs2.val.length = 3 := by simp [hins]
  have hsorted : InputsSorted inputs2 := by
    intro r hr
    rw [hins] at hr ⊢
    simp only [List.length_cons, List.length_nil] at hr
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · simpa using hmcs
    · simpa using htss
    · simpa using hmis
  have hzero : ∀ r, r < 3 → positions2.val[r]!.val = 0 := by
    intro r hr
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;>
      simp [hpos]
  have hvalid : PositionsValid inputs2 positions2 := by
    refine ⟨by simp [hpos, hins], ?_⟩
    intro r hr
    have hz := hzero r (by omega)
    omega
  have hmclen : mc1.val.length ≤ (db.movie_companies.val).length := by
    rw [hmcp.length_eq, hmc]
    exact List.length_filterMap_le _ _
  have htslen : ts1.val.length ≤ (db.titles.val).length := by
    rw [htsp.length_eq, hts, List.length_map]
  have hmilen : mi1.val.length ≤ (db.movie_info_idxs.val).length := by
    rw [hmip.length_eq, hmi]
    exact List.length_filterMap_le _ _
  have hcapacity : inputs2.val[0]!.val.length * inputs2.val[1]!.val.length *
      inputs2.val[2]!.val.length ≤ Usize.max := by
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul hmclen htslen) hmilen
    simpa [hins] using hmul.trans hsize
  apply WP.spec_mono (htraverse inputs2 positions2 hlen hsorted hvalid hzero hcapacity)
  intro res hres
  apply Finset.ext
  intro tuple
  rw [hres tuple]
  simp only [hins, List.getElem!_cons_zero, List.getElem!_cons_succ]
  rw [projectedWitness_perm hmcp htsp hmip]
  rw [hmc, hts, hmi]
  exact projectedWitness_iff_fol db tuple

#print axioms q1_spec_of_traversal

end JoblightSortMergeQ1
