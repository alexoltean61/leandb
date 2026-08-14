import VerifiedBespoke.Correctness
import VerifiedBespoke.Joblight.HashJoin.Q1.FullRow.Auxs.Spec

-- Proof solution: JoblightHashJoinQ1.q1_solution
open Aeneas Aeneas.Std
open scoped JOBLight

namespace JoblightHashJoinQ1.ProofContract

abbrev ExpectedSolution :=
  letI : DBAbs joblight_hash_join_q1.schema.Db := JoblightHashJoinQ1.instDBAbsDb
  letI : RecordAbs joblight_hash_join_q1.schema.RowMcTMiIdx q1_fol :=
    JoblightHashJoinQ1.instRecordAbsRowMcTMiIdxQueryQ1_fol
  CorrectnessSolution joblight_hash_join_q1.hash_join.q1.q1 q1_fol

def expectedHyp (db : joblight_hash_join_q1.schema.Db) : Prop :=
  db.movie_companies.val.length * db.titles.val.length *
    db.movie_info_idxs.val.length ≤ Usize.max

end JoblightHashJoinQ1.ProofContract
