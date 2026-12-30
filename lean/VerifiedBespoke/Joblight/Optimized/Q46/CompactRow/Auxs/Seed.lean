import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Iteration

open Aeneas Aeneas.Std WP Result
open joblight_optimized_compact_q46 optimized.compact.q46 optimized.q46

namespace JoblightCompactRowQ46_optimized

theorem intervalRows_list (xs : List α) (f : α → List β) (i : Nat) :
    intervalRows (fun n => xs[n]?.toList.flatMap f) i xs.length = (xs.drop i).flatMap f := by
  by_cases hi : i < xs.length
  · rw [intervalRows_step _ hi, List.getElem?_eq_getElem hi, List.drop_eq_getElem_cons hi]
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [intervalRows_list xs f (i + 1)]
  · rw [intervalRows_empty _ (by omega), List.drop_eq_nil_iff.mpr (by omega)]
    rfl
termination_by xs.length - i

private abbrev compactInput := CompactDb.Insts.JoblightOptimizedQ46Q46Input

def seedRow (kind : I32) (row : MovieInfo) : List (I32 × I32) :=
  if row.info_type_id = kind then [(row.movie_id, row.id)] else []

/-- Select the indexed movie-info rows of the requested type, retaining their
keys, payloads, and multiplicities in input order. -/
theorem scan_2_spec (db : CompactDb) (kind : I32) :
    scan_2 kind compactInput db ⦃ out => out.val = db.movie_info_idxs.val.flatMap (seedRow kind) ⦄ := by
  let xs := db.movie_info_idxs.val
  let contribution := fun (i : Nat) => xs[i]?.toList.flatMap (seedRow kind)
  let update := fun i (v : alloc.vec.Vec (I32 × I32)) => do
    let (key, id, info) ← compactInput.movie_info_idx_row db i
    if info = kind then alloc.vec.Vec.push v (key, id) else ok v
  let it : core.ops.range.Range Usize := ⟨0#usize, alloc.vec.Vec.len db.movie_info_idxs⟩
  have hrows : intervalRows contribution it.start.val it.end.val = xs.flatMap (seedRow kind) := by
    change intervalRows contribution 0 xs.length = _
    rw [intervalRows_list, List.drop_zero]
  have hlength : (xs.flatMap (seedRow kind)).length ≤ xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hx : (seedRow kind x).length ≤ 1 := by
        unfold seedRow
        split <;> simp
      omega
  have hcap : (xs.flatMap (seedRow kind)).length ≤ Usize.max :=
    Nat.le_trans hlength db.movie_info_idxs.property
  have hs := appendRange_spec contribution update it (alloc.vec.Vec.new (I32 × I32))
    (by change ([] ++ intervalRows contribution it.start.val it.end.val).length ≤ Usize.max; simpa only [hrows, List.nil_append] using hcap)
    (by
      intro i v _ hi hroom
      change i.val < xs.length at hi
      unfold update
      simp only [CompactDb.Insts.JoblightOptimizedQ46Q46Input.movie_info_idx_row,
        Aeneas.Std.bind_assoc_eq, Aeneas.Std.bind_tc_ok, alloc.vec.Vec.index_slice_index]
      apply spec_bind (alloc.vec.Vec.index_usize_spec _ _ hi)
      intro row hrow
      change row = xs[i.val] at hrow
      simp only [hrow, contribution, List.getElem?_eq_getElem hi, Option.toList_some, List.flatMap_singleton] at *
      unfold seedRow at *
      split
      · next heq =>
        simp only [heq, if_true, List.length_append, List.length_singleton] at hroom
        exact alloc.vec.Vec.push_spec _ _ (by omega)
      · simp [spec_ok, *])
  change (_ ⦃ (out : alloc.vec.Vec (I32 × I32)) => out.val = [] ++ intervalRows contribution it.start.val it.end.val ⦄) at hs
  simp only [hrows, List.nil_append] at hs
  have hbody (iter : core.ops.range.Range Usize) (v : alloc.vec.Vec (I32 × I32)) :
      scan_2_loop.body kind compactInput db iter v =
      (do
        let (o, next) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
        match o with
        | none => ok (ControlFlow.done v)
        | some i =>
          let r ← update i v
          ok (ControlFlow.cont (next, r))) := by
    unfold scan_2_loop.body
    apply congrArg (Bind.bind (core.iter.range.IteratorRange.next core.iter.range.StepUsize iter))
    funext p
    rcases p with ⟨_ | i, next⟩
    · rfl
    · dsimp only
      unfold update
      simp only [Aeneas.Std.bind_assoc_eq]
      apply congrArg (Bind.bind (compactInput.movie_info_idx_row db i))
      funext p
      rcases p with ⟨key, id, info⟩
      by_cases h : info = kind <;> simp [h]
  unfold scan_2 scan_2_loop
  simp only [CompactDb.Insts.JoblightOptimizedQ46Q46Input.movie_info_idx_len, Aeneas.Std.bind_tc_ok]
  simp only [hbody]
  exact hs

end JoblightCompactRowQ46_optimized
