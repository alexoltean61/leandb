import VerifiedBespoke.Correctness
import VerifiedBespoke.Joblight.NestedLoop.Q1.FullRow.Auxs.Spec

-- Proof solution: JoblightQ1.q1_solution
open Aeneas Aeneas.Std
open JOBLight
open scoped JOBLight

namespace JoblightQ1.ProofContract

abbrev ExpectedSolution :=
  letI : DBAbs joblight.schema.Db := JoblightQ1.instDBAbsDb
  letI : RecordAbs joblight.schema.RowMcTMiIdx q1_fol :=
    JoblightQ1.instRecordAbsRowMcTMiIdxQueryQ1_fol
  CorrectnessSolution joblight.nested_loop.q1.q1 q1_fol

def expectedHyp (db : joblight.schema.Db) : Prop :=
  db.movie_companies.val.length * db.titles.val.length *
    db.movie_info_idxs.val.length ≤ Usize.max

end JoblightQ1.ProofContract
