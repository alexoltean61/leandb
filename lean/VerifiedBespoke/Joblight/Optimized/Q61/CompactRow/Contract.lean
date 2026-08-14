-- Generated from src/joblight/joblight_no_agg.sql and the extracted compact schema.
import VerifiedBespoke.Correctness
import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Spec

-- Proof solution: JoblightCompactRowQ61_optimized.q61_solution
open Aeneas Aeneas.Std JoblightCompactRowQ61_optimized
open scoped JoblightCompactRowQ61_optimized

namespace JoblightCompactRowQ61_optimized.ProofContract

abbrev ExpectedSolution := CorrectnessSolution joblight_optimized_compact_q61.optimized.compact.q61.q61_compact q61_fol

def expectedHyp (db : joblight_optimized_compact_q61.optimized.compact.q61.CompactDb) : Prop :=
  InputCapacity db ∧ AnswerCapacity db

end JoblightCompactRowQ61_optimized.ProofContract
