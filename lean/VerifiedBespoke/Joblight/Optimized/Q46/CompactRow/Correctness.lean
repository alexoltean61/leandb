import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Contract
import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Prepare

open Aeneas Aeneas.Std
open joblight_optimized_compact_q46.optimized
open joblight_optimized_compact_q46.optimized.compact.q46 (CompactDb q46_compact)

namespace JoblightCompactRowQ46_optimized

/-- Soundness sends each emitted tuple to a satisfying FOL assignment.
Completeness represents every satisfying assignment in the returned vector. -/
theorem q46_membership (db : CompactDb) (hinput : InputCapacity db)
    (hanswer : AnswerCapacity db) :
    q46_compact db ⦃ res => ∀ tuple : DBTuple (sorts q46_fol),
      tuple ∈ ↟res ↔ tuple ∈ q46_fol.output ↟db ⦄ := by
  unfold q46_compact q46.query
  apply WP.spec_bind (prepare_spec db hinput)
  intro plan hplan
  obtain ⟨keys, hn, hgroups, hcover, hs⟩ := hplan
  have hcap : (allRows plan.groups.val (groupData db keys)).length ≤ Usize.max := by
    rw [hgroups]
    exact (allRows_length_le_answerCount db keys hn).trans hanswer
  apply WP.spec_mono (execute_spec plan (groupData db keys) hs hcap)
  intro res hrows tuple
  rw [q46_fol_membership]
  simp only [RecordAbs.relAbs, List.mem_toFinset, List.mem_map, hrows, hgroups,
    allRows_membership db keys hcover]

/-- Total correctness for the extracted optimized compact Q46 entry point. -/
def q46_solution : ProofContract.ExpectedSolution where
  hyp := ProofContract.expectedHyp
  refines := by
    intro db h
    obtain ⟨hinput, hanswer⟩ := h
    apply WP.spec_mono (q46_membership db hinput hanswer)
    intro res hmem
    exact Finset.ext hmem

end JoblightCompactRowQ46_optimized
