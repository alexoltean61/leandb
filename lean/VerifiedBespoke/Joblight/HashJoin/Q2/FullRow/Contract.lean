import VerifiedBespoke.Correctness
import VerifiedBespoke.Joblight.HashJoin.Q2.FullRow.Spec

-- Proof solution: JoblightHashJoinQ2.q2_solution
open Aeneas Aeneas.Std joblight_hash_join_q2.schema
open scoped JOBLight

namespace JoblightHashJoinQ2.ProofContract

abbrev ExpectedSolution :=
  letI : DBAbs Db := JoblightHashJoinQ2.instDBAbsDb
  letI : RecordAbs RowMcTMiIdx q2_fol :=
    JoblightHashJoinQ2.instRecordAbsRowMcTMiIdxQueryQ2_fol
  CorrectnessSolution joblight_hash_join_q2.hash_join.q2.q2 q2_fol

/-- Q2 uses the same conservative three-input output bound as JOB-light Q1. -/
def expectedHyp (db : Db) : Prop :=
  db.movie_companies.val.length * db.titles.val.length *
    db.movie_info_idxs.val.length ≤ Usize.max

end JoblightHashJoinQ2.ProofContract
