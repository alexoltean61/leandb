import VerifiedBespoke.Joblight.HashJoin.Q3.FullRow.Generated

open Aeneas Aeneas.Std alloc.vec Result ControlFlow

namespace JoblightHashJoinQ3

theorem index_eq {α : Type} (v : Vec α) (i : Usize) (x : α)
    (h : v.val[i.val]? = some x) : v.index_usize i = ok x := by
  simp [Vec.index_usize, h]

def slice {α : Type} (xs : List α) (start stop : Nat) : List α :=
  (xs.drop start).take (stop - start)

theorem mem_slice_iff {α : Type} (xs : List α) (x : α) (start stop : Nat) :
    x ∈ slice xs start stop ↔ ∃ j, start ≤ j ∧ j < stop ∧ xs[j]? = some x := by
  simp only [slice, List.mem_iff_getElem?]
  constructor
  · rintro ⟨i, hi⟩
    have hit := (List.getElem?_eq_some_iff.mp hi).1
    rw [List.getElem?_take_of_lt (by simp at hit; omega), List.getElem?_drop] at hi
    exact ⟨start + i, by omega, by simp at hit; omega, hi⟩
  · rintro ⟨j, hstart, hstop, hj⟩
    refine ⟨j-start, ?_⟩
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_of_le hstart]
    exact hj

theorem flatMap_one {α β : Type} (xs : List α) (f : α → β) :
    xs.flatMap (fun x => [f x]) = xs.map f := by
  induction xs <;> simp_all

theorem length_flatMap_const {α β : Type} (xs : List α) (f : α → List β) (cost : Nat)
    (h : ∀ x, (f x).length = cost) : (xs.flatMap f).length = xs.length * cost := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [h, ih, Nat.add_mul, Nat.add_comm]

/-- A checked range traversal appends exactly the chunks produced at each index. -/
theorem range_append_spec {α β : Type} (v : Vec α) (start stop : Usize) (acc : Vec β)
    (f : α → List β) (cost : Nat) (hcost : ∀ x, (f x).length = cost)
    (hstart : start.val ≤ stop.val) (hstop : stop.val ≤ v.val.length)
    (hcap : acc.val.length + (stop.val - start.val) * cost ≤ Usize.max)
    (visit : α → Vec β → Result (Vec β))
    (hvisit : ∀ x res, res.val.length + cost ≤ Usize.max →
      visit x res ⦃ out => out.val = res.val ++ f x ⦄)
    (body : core.ops.range.Range Usize → Vec β →
      Result (ControlFlow (core.ops.range.Range Usize × Vec β) (Vec β)))
    (hbody : ∀ iter res, body iter res = do
      let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
      match o with
      | none => ok (done res)
      | some i =>
        let x ← Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i
        let res1 ← visit x res
        ok (cont (iter1, res1))) :
    loop (fun (iter, res) => body iter res) (⟨start, stop⟩, acc) ⦃ out =>
      out.val = acc.val ++ (slice v.val start.val stop.val).flatMap f ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun (iter, res) => iter.end = stop ∧
      start.val ≤ iter.start.val ∧ iter.start.val ≤ stop.val ∧
      res.val = acc.val ++ (slice v.val start.val iter.start.val).flatMap f)
    (measure := fun (iter, _) => stop.val - iter.start.val)
  · rintro ⟨iter, res⟩ ⟨he, hlo, hhi, hvals⟩
    dsimp only
    rw [hbody]
    step
    split
    · have h : iter.start.val = stop.val := by grind
      simpa only [WP.spec_ok, h] using hvals
    next i =>
      simp at o_post1
      step as ⟨x, hx⟩
      have hcur : iter.start.val < stop.val := by grind
      have hcost1 : res.val.length + cost ≤ Usize.max := by
        have hm := Nat.mul_le_mul_right cost
          (show iter.start.val - start.val + 1 ≤ stop.val - start.val by omega)
        have hl : (slice v.val start.val iter.start.val).length ≤
            iter.start.val - start.val := List.length_take_le _ _
        have hm' := Nat.mul_le_mul_right cost hl
        rw [hvals, List.length_append, length_flatMap_const _ f cost hcost]
        rw [Nat.add_mul, Nat.one_mul] at hm
        omega
      step with hvisit x res hcost1 as ⟨out, hout⟩
      have hget : v.val[iter.start.val]? = some x := by grind
      have hslice : slice v.val start.val iter1.start.val =
          slice v.val start.val iter.start.val ++ [x] := by
        unfold slice
        rw [o_post1.2.2, show iter.start.val + 1 - start.val =
          iter.start.val - start.val + 1 by omega]
        rw [List.take_add_one, List.getElem?_drop, Nat.add_sub_of_le hlo, hget]
        rfl
      refine ⟨by grind, by omega, by omega, ?_, by omega⟩
      rw [hout, hvals, hslice, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  · simp [slice, hstart]

theorem whole_range_append_spec {α β : Type} (v : Vec α) (acc : Vec β)
    (f : α → List β) (cost : Nat) (hcost : ∀ x, (f x).length = cost)
    (hcap : acc.val.length + v.val.length * cost ≤ Usize.max)
    (visit : α → Vec β → Result (Vec β))
    (hvisit : ∀ x res, res.val.length + cost ≤ Usize.max →
      visit x res ⦃ out => out.val = res.val ++ f x ⦄)
    (body : core.ops.range.Range Usize → Vec β →
      Result (ControlFlow (core.ops.range.Range Usize × Vec β) (Vec β)))
    (hbody : ∀ iter res, body iter res = do
      let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
      match o with
      | none => ok (done res)
      | some i =>
        let x ← Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i
        let res1 ← visit x res
        ok (cont (iter1, res1))) :
    loop (fun (iter, res) => body iter res) (⟨0#usize, v.len⟩, acc) ⦃ out =>
      out.val = acc.val ++ v.val.flatMap f ⦄ := by
  have h := range_append_spec v 0#usize v.len acc f cost hcost (by scalar_tac)
    (by simp) (by simpa using hcap) visit hvisit body hbody
  simpa [slice] using h

end JoblightHashJoinQ3
