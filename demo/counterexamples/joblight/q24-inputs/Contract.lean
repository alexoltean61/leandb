import VerifiedBespoke.Correctness
import VerifiedBespoke.Joblight.Optimized.Q24.CompactRow.Spec

-- Proof solution: JoblightCompactRowQ24_optimized.q24_solution
open Aeneas Aeneas.Std
open joblight_optimized_compact_q24.optimized.compact.q24 JoblightCompactRowQ24_optimized
open scoped JoblightCompactRowQ24_optimized

namespace JoblightCompactRowQ24_optimized.ProofContract

abbrev ExpectedSolution := CorrectnessSolution q24_compact q24_fol

def expectedHyp (db : CompactDb) : Prop :=
  InputCapacity db ∧ AnswerCapacity db

end JoblightCompactRowQ24_optimized.ProofContract
