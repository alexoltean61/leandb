import Aeneas

open Aeneas Aeneas.Std alloc.vec Result ControlFlow

namespace Verif

/-- A proof rule for an extracted vector traversal. Each iteration preserves soundness
    and prior membership, establishes membership for its own witnesses, and appends at
    most `cost` rows. The rule handles indexing, capacity, processed prefixes and termination. -/
theorem forEach_spec {α β : Type} (v : Vec α) (acc : Vec β) (cost : Nat)
    (member : Vec β → Prop) (answer : Prop) (witness : α → Prop)
    {visit : core.ops.range.Range Usize → α → Vec β →
      Result (ControlFlow (core.ops.range.Range Usize × Vec β) (Vec β))}
    (body : core.ops.range.Range Usize → Vec β →
      Result (ControlFlow (core.ops.range.Range Usize × Vec β) (Vec β)))
    (hbody : ∀ iter res, body iter res = do
      let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
      match o with
      | none => ok (done res)
      | some i =>
        let x ← Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i
        visit iter1 x res)
    (hsize : acc.val.length + v.val.length * cost ≤ Usize.max)
    (hsound : member acc → answer)
    (hvisit : ∀ iter x, x ∈ v.val → ∀ res, res.val.length + cost ≤ Usize.max →
      (member res → answer) → visit iter x res ⦃ r =>
        ∃ res1, r = cont (iter, res1) ∧ res1.val.length ≤ res.val.length + cost ∧
        (member res1 → answer) ∧ (member res → member res1) ∧
        (witness x → member res1) ⦄) :
    loop (fun (iter, res) => body iter res)
      ({ start := 0#usize, «end» := v.len }, acc) ⦃ res =>
        res.val.length ≤ acc.val.length + v.val.length * cost ∧
        (member res → answer) ∧ (member acc → member res) ∧
        (∀ x ∈ v.val, witness x → member res) ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, res⟩ =>
      iter.end = v.length ∧ iter.start ≤ iter.end ∧
      res.val.length ≤ acc.val.length + iter.start.val * cost ∧
      (member res → answer) ∧ (member acc → member res) ∧
      (∀ j x, j < iter.start.val → v.val[j]? = some x → witness x → member res))
    (measure := fun (iter, _) => iter.end - iter.start)
  · rintro ⟨iter, res⟩ ⟨hend, hstart, hlen, hs, hp, hall⟩
    dsimp only
    rw [hbody]
    simp only [Vec.index_slice_index]
    step
    split
    · simp only [WP.spec_ok]
      refine ⟨by grind, hs, hp, ?_⟩
      intro x hx hw
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
      exact hall j x (by grind) hj hw
    next i =>
      simp at o_post1
      step
      have hx : x ∈ v.val := by grind
      have hcap : res.val.length + cost ≤ Usize.max := by
        have hmul := Nat.mul_le_mul_right cost
          (show iter.start.val + 1 ≤ v.val.length by grind)
        simp only [Nat.add_mul, Nat.one_mul] at hmul
        omega
      apply WP.spec_mono (hvisit iter1 x hx res hcap hs)
      rintro _ ⟨res1, rfl, hlen1, hs1, hp1, hx1⟩
      dsimp only
      refine ⟨by grind, by grind, ?_, hs1, fun h => hp1 (hp h), ?_, by grind⟩
      · rw [o_post1.2.2, Nat.add_mul, Nat.one_mul]
        omega
      · intro j y hj hget hw
        by_cases hlt : j < iter.start.val
        · exact hp1 (hall j y hlt hget hw)
        · have hsame : y = x := by grind
          exact hx1 (hsame ▸ hw)
  · simp
    exact hsound

/-- Exact filter/projection traversal, retaining duplicate rows. -/
theorem collect_spec {α β : Type} (v : Vec α) (f : α → Option β)
    (body : core.ops.range.Range Usize → Vec β →
      Result (ControlFlow (core.ops.range.Range Usize × Vec β) (Vec β)))
    (hbody : ∀ iter acc, body iter acc = do
      let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
      match o with
      | none => ok (done acc)
      | some i =>
        let x ← Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i
        match f x with
        | none => ok (cont (iter1, acc))
        | some y =>
          let acc1 ← Vec.push acc y
          ok (cont (iter1, acc1))) :
    loop (fun (iter, acc) => body iter acc)
      ({ start := 0#usize, «end» := v.len }, Vec.new β) ⦃ res =>
        res.val = v.val.filterMap f ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, acc⟩ => iter.end = v.length ∧ iter.start ≤ iter.end ∧
      acc.val = (v.val.take iter.start.val).filterMap f)
    (measure := fun (iter, _) => iter.end - iter.start)
  · rintro ⟨iter, acc⟩ ⟨hend, hstart, hacc⟩
    dsimp only
    rw [hbody]
    simp only [Vec.index_slice_index]
    step
    split
    · simp only [WP.spec_ok]
      simpa [show iter.start.val = v.val.length by grind] using hacc
    next i =>
      simp at o_post1
      step
      have htake : v.val.take iter1.start.val = v.val.take iter.start.val ++ [x] := by
        rw [o_post1.2.2]
        rw [List.take_add_one]
        congr 1
        have hx : v.val[iter.start.val]? = some x := by grind
        simp [hx]
      have hcap : acc.val.length < Usize.max := by
        have := List.length_filterMap_le f (v.val.take iter.start.val)
        rw [← hacc] at this
        have := List.length_take_le iter.start.val v.val
        have hv : v.val.length ≤ Usize.max := v.property
        have hi : iter.start.val < v.val.length := by grind
        omega
      split
      next hnone =>
        simp only [WP.spec_ok]
        refine ⟨by grind, by grind, ?_, by grind⟩
        simpa only [htake, List.filterMap_append, List.filterMap_cons,
          List.filterMap_nil, hnone, List.append_nil] using hacc
      next y hsome =>
        step as ⟨acc1, hacc1⟩
        refine ⟨by grind, by grind, ?_, by grind⟩
        simpa only [htake, List.filterMap_append, List.filterMap_cons,
          List.filterMap_nil, hsome, hacc1] using congrArg (· ++ [y]) hacc

  · simp

end Verif

#print axioms Verif.forEach_spec
