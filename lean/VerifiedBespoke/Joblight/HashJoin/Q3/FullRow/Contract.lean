-- Fixed contract used by the existing hash-join Q3 proof.
import VerifiedBespoke.Correctness
import VerifiedBespoke.Joblight.HashJoin.Q3.FullRow.Spec

-- Proof solution: JoblightHashJoinQ3.q3_solution
open Aeneas Aeneas.Std
open scoped JOBLight

namespace JoblightHashJoinQ3.ProofContract

abbrev ExpectedSolution :=
  letI : DBAbs joblight_hash_join_q3.schema.Db := JoblightHashJoinQ3.instDBAbsDb
  letI : RecordAbs joblight_hash_join_q3.schema.RowMcTMiIdx q3_fol :=
    JoblightHashJoinQ3.instRecordAbsRowMcTMiIdxQueryQ3_fol
  CorrectnessSolution joblight_hash_join_q3.hash_join.q3_4.q3 q3_fol

def expectedHyp (db : joblight_hash_join_q3.schema.Db) : Prop :=
  db.movie_companies.val.length * db.titles.val.length *
    db.movie_info_idxs.val.length ≤ Usize.max

end JoblightHashJoinQ3.ProofContract
