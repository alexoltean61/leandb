-- Generated from src/joblight/joblight_no_agg.sql and the demo's integer column layout.
import VerifiedBespoke.Correctness
import VerifiedBespoke.Joblight.Demo.Q18.FullRow.Spec

-- Proof solution: JoblightDemoQ18.q18_solution
open Aeneas Aeneas.Std JoblightDemoQ18
open scoped JoblightDemoQ18

namespace JoblightDemoQ18.ProofContract

abbrev ExpectedSolution := CorrectnessSolution checkedRun q18_fol

def expectedHyp (db : DemoQuery.Db) : Prop :=
  wellFormed db ∧ answerCount db ≤ Usize.max

end JoblightDemoQ18.ProofContract
