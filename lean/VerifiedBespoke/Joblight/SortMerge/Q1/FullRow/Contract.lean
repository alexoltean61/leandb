import VerifiedBespoke.Correctness
import VerifiedBespoke.Joblight.SortMerge.Q1.FullRow.Auxs.Spec

-- Proof solution: JoblightSortMergeQ1.q1_solution
open Aeneas Aeneas.Std
open scoped JOBLight

namespace JoblightSortMergeQ1.ProofContract

abbrev ExpectedSolution :=
  letI : DBAbs joblight_sort_merge_q1.schema.Db := JoblightSortMergeQ1.instDBAbsDb
  letI : RecordAbs joblight_sort_merge_q1.schema.RowMcTMiIdx q1_fol :=
    JoblightSortMergeQ1.instRecordAbsRowMcTMiIdxQueryQ1_fol
  CorrectnessSolution joblight_sort_merge_q1.sort_merge.q1.q1 q1_fol

def expectedHyp (db : joblight_sort_merge_q1.schema.Db) : Prop :=
  db.movie_companies.val.length * db.titles.val.length *
    db.movie_info_idxs.val.length ≤ Usize.max

end JoblightSortMergeQ1.ProofContract
