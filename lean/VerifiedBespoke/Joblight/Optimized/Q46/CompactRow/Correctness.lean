import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Contract
import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Planner

open Aeneas Aeneas.Std WP joblight_optimized_compact_q46
open optimized.compact.q46
open scoped JoblightCompactRowQ46_optimized

namespace JoblightCompactRowQ46_optimized

/-- Total refinement uses the planner's exact row membership and the executor's
checked traversal bound. `abstract_eq_output` establishes both directions of
FOL output membership. -/
theorem refines_of_prepare (db : CompactDb) (hcap : AnswerCapacity db)
    (hprep : prepareCompact db ⦃ plan => Prepared db plan ⦄) :
    q46_compact db ⦃ out => ↟out = q46_fol.output ↟db ⦄ := by
  unfold q46_compact optimized.q46.query
  apply spec_bind hprep
  intro plan hs
  obtain ⟨columns, hvalid, hlen, hmem⟩ := hs
  apply spec_mono (execute_spec plan columns hvalid (Nat.le_trans hlen hcap))
  intro out hout
  exact abstract_eq_output db out (fun row => by rw [hout]; exact hmem row)

def q46_solution : JoblightCompactRowQ46_optimized.ProofContract.ExpectedSolution where
  hyp := JoblightCompactRowQ46_optimized.ProofContract.expectedHyp
  refines := fun db h => refines_of_prepare db h.2 (prepare_compact_spec db h.1)

end JoblightCompactRowQ46_optimized
