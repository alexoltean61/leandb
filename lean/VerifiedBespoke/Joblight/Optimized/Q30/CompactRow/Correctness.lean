import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Contract
import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Filter
import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.DenseScatter
import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Scatter

open Aeneas Aeneas.Std
open joblight_optimized_compact_q30
open optimized.compact.q30
open scoped JoblightCompactRowQ30_optimized

namespace JoblightCompactRowQ30_optimized

private theorem no_eligible_titles (db : CompactDb) (h : eligibleTitles db.titles.val = []) :
    answerRows db = [] := by
  unfold answerRows
  apply List.flatMap_eq_nil_iff.mpr
  intro cast _
  unfold castAnswers
  apply List.flatMap_eq_nil_iff.mpr
  intro t ht
  have ht' : t ∈ db.titles.val ∧ t.id = cast.1 ∧ t.production_year.val > 1990 := by
    simpa only [List.mem_filter, decide_eq_true_eq] using ht
  have hm : (t.id, t.id) ∈ eligibleTitles db.titles.val :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨ht'.1, decide_eq_true ht'.2.2⟩)
  simp [h] at hm

private theorem no_companies (db : CompactDb) (h : db.movie_companies.val = []) :
    answerRows db = [] := by
  unfold answerRows
  apply List.flatMap_eq_nil_iff.mpr
  intro cast _
  simp [castAnswers, h]

/-- Both successful execution paths produce the SQL answer bag. The membership
equivalence in `mem_answerRows_iff` then gives soundness and completeness. -/
theorem q30_refines (db : CompactDb) (h : ProofContract.expectedHyp db) :
    q30_compact db ⦃ res => (↟res : Relation (sorts q30_fol)) = q30_fol.output (↟db) ⦄ := by
  have dense (titles : alloc.vec.Vec (I32 × I32))
      (ht : titles.val = eligibleTitles db.titles.val) :
      DenseTitleIndex.new titles db.movie_companies ⦃ found =>
        ∀ idx, found = some idx → DenseMatches db idx ⦄ := by
    apply dense_new_of_ranges db
    intro hc size _ hb marked hm
    exact dense_build_spec db hc size (by simpa only [ht] using hb) marked
      (by simpa only [ht] using hm)
  have fallback (titles : alloc.vec.Vec (I32 × I32))
      (ht : titles.val = eligibleTitles db.titles.val) :
      optimized.q30.TitleIndex.new titles db.movie_companies ⦃ idx => FallbackMatches db idx ⦄ := by
    apply fallback_new_of_grouped db titles ht
    intro keys hk ids hids
    have htlen : titles.val.length ≤ db.titles.val.length := by
      rw [ht]
      exact eligibleTitles_length_le _
    have hfit : keys.keys.val.length < Usize.max := hk.1.trans_lt (htlen.trans_lt h.1.1)
    exact group_column_of_scatter db.movie_companies keys hk hfit ids hids
      (fallback_scatter db.movie_companies keys hk ids hids)
  apply WP.spec_mono (P₀ := fun res => res.val = answerRows db)
  · unfold q30_compact
    step with filter_titles as ⟨titles, ht⟩
    split
    · rename_i hzero
      have hn : titles.val = [] := List.length_eq_zero_iff.mp (by scalar_tac)
      simp [no_eligible_titles db (ht.symm.trans hn)]
    · split
      · rename_i hzero
        have hn : db.movie_companies.val = [] := List.length_eq_zero_iff.mp (by scalar_tac)
        simp [no_companies db hn]
      · step with dense titles ht as ⟨found, hfound⟩
        cases found with
        | none =>
          step with fallback titles ht as ⟨idx, hi⟩
          exact fallback_execute db idx hi h.2
        | some idx =>
          exact dense_execute db idx (hfound idx rfl) h.2
  · exact abs_eq_of_answerRows db

def q30_solution : JoblightCompactRowQ30_optimized.ProofContract.ExpectedSolution where
  hyp := JoblightCompactRowQ30_optimized.ProofContract.expectedHyp
  refines := q30_refines

end JoblightCompactRowQ30_optimized
