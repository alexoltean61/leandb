import VerifiedBespoke.Correctness
import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Spec

-- Proof solution: JoblightCompactRowQ30_optimized.q30_solution
open Aeneas Aeneas.Std
open joblight_optimized_compact_q30.optimized.compact.q30 JoblightCompactRowQ30_optimized
open scoped JoblightCompactRowQ30_optimized

namespace JoblightCompactRowQ30_optimized.ProofContract

abbrev ExpectedSolution := CorrectnessSolution q30_compact q30_fol

def expectedHyp (db : CompactDb) : Prop :=
  InputCapacity db ∧ AnswerCapacity db

end JoblightCompactRowQ30_optimized.ProofContract
