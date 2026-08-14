import VerifiedBespoke.Joblight.SortMerge.Q1.FullRow.Contract
import VerifiedBespoke.Joblight.SortMerge.Q1.FullRow.Auxs.Preprocess
import VerifiedBespoke.Joblight.SortMerge.Q1.FullRow.Auxs.Traverse

open Aeneas Aeneas.Std joblight_sort_merge_q1.schema
open joblight_sort_merge_q1.sort_merge
open JOBLight
open scoped JOBLight

namespace JoblightSortMergeQ1

/-- Sort-merge Q1 terminates and computes exactly the existing FOL query result.
The conservative output-capacity bound allows duplicate keys and duplicate rows;
no primary-key or presorted-input assumption is imposed. -/
def q1_solution : ProofContract.ExpectedSolution where
  hyp := ProofContract.expectedHyp
  refines := by
    intro db hsize
    apply q1_spec_of_traversal db hsize
    intro inputs positions h3 hsorted hvalid hzero hcapacity
    apply traversal_spec inputs positions h3 hsorted hvalid hzero hcapacity
    intro current hcurrent
    exact next_group_spec inputs current (by omega) hsorted hcurrent

end JoblightSortMergeQ1

#print axioms JoblightSortMergeQ1.q1_solution
