import VerifiedBespoke.Joblight.SortMerge.Q1.FullRow.Auxs.Collect

open Aeneas Aeneas.Std

namespace JoblightSortMergeQ1

abbrev SortRow := I32 × I32

def rowLE (a b : SortRow) : Bool := decide (a.1.val ≤ b.1.val)

/-- A proof-only description of the sorted runs between merge-sort passes. -/
inductive SortedRuns (width : Nat) : List SortRow → Prop where
  | nil : SortedRuns width []
  | last (xs : List SortRow) (hlen : xs.length ≤ width)
      (hsorted : xs.Pairwise (fun a b => rowLE a b)) : SortedRuns width xs
  | cons (xs tail : List SortRow) (hlen : xs.length = width)
      (hsorted : xs.Pairwise (fun a b => rowLE a b)) (htail : SortedRuns width tail) :
      SortedRuns width (xs ++ tail)

theorem SortedRuns.take_sorted {w : Nat} {xs : List SortRow}
    (h : SortedRuns w xs) : (xs.take w).Pairwise (fun a b => rowLE a b) := by
  cases h with
  | nil => simp
  | last xs hlen hs => exact hs.take
  | cons xs tail hlen hs ht => simpa [← hlen] using hs

theorem SortedRuns.drop_run {w : Nat} {xs : List SortRow}
    (h : SortedRuns w xs) : SortedRuns w (xs.drop w) := by
  cases h with
  | nil => simpa using SortedRuns.nil (width := w)
  | last xs hlen hs => simpa [List.drop_eq_nil_of_le hlen] using SortedRuns.nil (width := w)
  | cons xs tail hlen hs ht => simpa [← hlen] using ht

theorem SortedRuns.of_one (xs : List SortRow) : SortedRuns 1 xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons [x] xs rfl (by simp) ih

theorem SortedRuns.sorted {w : Nat} {xs : List SortRow}
    (h : SortedRuns w xs) (hlen : xs.length ≤ w) : xs.Pairwise (fun a b => rowLE a b) := by
  cases h with
  | nil => simp
  | last xs _ hs => exact hs
  | cons xs tail hxs hs ht =>
    have : tail = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_append] at hlen
      omega
    simpa [this] using hs

/-- The list-level effect of one pass. It is used only to state and prove
properties of the extracted imperative merge-sort loops. -/
def mergePass (width : Nat) (xs : List SortRow) : List SortRow :=
  if _hw : width = 0 then xs
  else if _hx : xs = [] then []
  else (xs.take width).merge ((xs.drop width).take width) rowLE ++
    mergePass width (xs.drop (width + width))
termination_by xs.length
decreasing_by
  have : 0 < xs.length := List.length_pos_iff.mpr _hx
  simp only [List.length_drop]
  omega

@[simp] theorem mergePass_nil (w : Nat) : mergePass w [] = [] := by
  rw [mergePass]
  split
  · rfl
  · simp

theorem mergePass_unfold (w : Nat) (xs : List SortRow) (hw : 0 < w) :
    mergePass w xs = (xs.take w).merge ((xs.drop w).take w) rowLE ++
      mergePass w (xs.drop (w + w)) := by
  rw [mergePass]
  split
  · omega
  · split
    · subst xs; simp
    · rfl

theorem mergePass_perm (w : Nat) (xs : List SortRow) (hw : 0 < w) :
    (mergePass w xs).Perm xs := by
  by_cases hx : xs = []
  · subst xs; simp
  · rw [mergePass_unfold w xs hw]
    have ht := mergePass_perm w (xs.drop (w + w)) hw
    have hm := List.merge_perm_append (le := rowLE) (xs := xs.take w)
      (ys := (xs.drop w).take w)
    have he : xs.take w ++ (xs.drop w).take w ++ xs.drop (w + w) = xs := by
      rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    exact (hm.append ht).trans (List.Perm.of_eq he)
termination_by xs.length
decreasing_by
  have : 0 < xs.length := List.length_pos_iff.mpr hx
  simp only [List.length_drop]
  omega

theorem mergePass_sorted (w : Nat) (xs : List SortRow) (hw : 0 < w)
    (hs : SortedRuns w xs) : SortedRuns (w + w) (mergePass w xs) := by
  by_cases hx : xs = []
  · subst xs; simp only [mergePass_nil]; exact .nil
  · rw [mergePass_unfold w xs hw]
    have ht := mergePass_sorted w (xs.drop (w + w)) hw
      (by simpa [List.drop_drop] using hs.drop_run.drop_run)
    have hm : ((xs.take w).merge ((xs.drop w).take w) rowLE).Pairwise (fun a b => rowLE a b) := by
      apply List.pairwise_merge
      · intro a b c hab hbc
        simp only [rowLE, decide_eq_true_eq] at hab hbc ⊢
        omega
      · intro a b
        simp only [rowLE, Bool.or_eq_true, decide_eq_true_eq]
        omega
      · exact hs.take_sorted
      · exact hs.drop_run.take_sorted
    by_cases hshort : xs.length ≤ w + w
    · have hempty : xs.drop (w + w) = [] := List.drop_eq_nil_of_le hshort
      rw [hempty, mergePass_nil, List.append_nil]
      apply SortedRuns.last _ _ hm
      simp only [List.length_merge, List.length_take, List.length_drop]
      omega
    · apply SortedRuns.cons _ _ _ hm ht
      simp only [List.length_merge, List.length_take, List.length_drop]
      omega
termination_by xs.length
decreasing_by
  have : 0 < xs.length := List.length_pos_iff.mpr hx
  simp only [List.length_drop]
  omega

end JoblightSortMergeQ1
