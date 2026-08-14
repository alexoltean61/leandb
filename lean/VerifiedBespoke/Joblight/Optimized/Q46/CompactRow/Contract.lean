-- Generated from src/joblight/joblight_no_agg.sql and the extracted compact schema.
import VerifiedBespoke.Correctness
import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Spec

-- Proof solution: JoblightCompactRowQ46_optimized.q46_solution
open Aeneas Aeneas.Std JoblightCompactRowQ46_optimized
open scoped JoblightCompactRowQ46_optimized

namespace JoblightCompactRowQ46_optimized.ProofContract

abbrev ExpectedSolution := CorrectnessSolution joblight_optimized_compact_q46.optimized.compact.q46.q46_compact q46_fol

def expectedHyp (db : joblight_optimized_compact_q46.optimized.compact.q46.CompactDb) : Prop :=
  InputCapacity db ∧ AnswerCapacity db

end JoblightCompactRowQ46_optimized.ProofContract
