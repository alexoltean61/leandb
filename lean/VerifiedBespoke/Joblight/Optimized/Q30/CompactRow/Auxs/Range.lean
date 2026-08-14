import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Model

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_optimized_compact_q30.schema

namespace JoblightCompactRowQ30_optimized

set_option maxHeartbeats 2000000

/-- A range traversal with an exact append specification for each visit. -/
theorem forRange_spec {β : Type} (lo hi : Usize) (acc : Vec β) (cost : Nat)
    (outputs : Nat → List β)
    (body : core.ops.range.Range Usize → Vec β →
      Result (ControlFlow (core.ops.range.Range Usize × Vec β) (Vec β)))
    (visit : core.ops.range.Range Usize → Usize → Vec β →
      Result (ControlFlow (core.ops.range.Range Usize × Vec β) (Vec β)))
    (hbody : ∀ iter res, body iter res = do
      let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
      match o with
      | none => ok (done res)
      | some i => visit iter1 i res)
    (horder : lo.val ≤ hi.val)
    (hsize : acc.val.length + (hi.val - lo.val) * cost ≤ Usize.max)
    (hvisit : ∀ iter i, lo.val ≤ i.val → i.val < hi.val →
      ∀ res, res.val.length + cost ≤ Usize.max →
      visit iter i res ⦃ r => ∃ res1,
        r = cont (iter, res1) ∧ res1.val.length ≤ res.val.length + cost ∧
        res1.val = res.val ++ outputs i.val ⦄) :
    loop (fun (iter, res) => body iter res)
      ({ start := lo, «end» := hi }, acc) ⦃ res =>
        res.val.length ≤ acc.val.length + (hi.val - lo.val) * cost ∧
        res.val = acc.val ++ (List.range (hi.val - lo.val)).flatMap
          (fun offset => outputs (lo.val + offset)) ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, res⟩ => iter.end = hi ∧ lo.val ≤ iter.start.val ∧
      iter.start.val ≤ hi.val ∧
      res.val.length ≤ acc.val.length + (iter.start.val - lo.val) * cost ∧
      res.val = acc.val ++ (List.range (iter.start.val - lo.val)).flatMap
        (fun offset => outputs (lo.val + offset)))
    (measure := fun (iter, _) => hi.val - iter.start.val)
  · rintro ⟨iter, res⟩ ⟨hend, hlo, hhi, hlen, hres⟩
    dsimp only
    rw [hbody]
    step
    split
    · simp only [WP.spec_ok]
      have heq : iter.start.val = hi.val := by grind
      simpa only [heq] using And.intro hlen hres
    next i =>
      simp at o_post1
      have hival : i.val = iter.start.val := by grind
      have hinext : iter1.start.val = iter.start.val + 1 := by grind
      have hilt : i.val < hi.val := by grind
      have hcap : res.val.length + cost ≤ Usize.max := by
        have hm := Nat.mul_le_mul_right cost
          (show iter.start.val - lo.val + 1 ≤ hi.val - lo.val by omega)
        simp only [Nat.add_mul, Nat.one_mul] at hm
        omega
      apply WP.spec_mono (hvisit iter1 i (by omega) hilt res hcap)
      rintro _ ⟨res1, rfl, hlen1, hres1⟩
      dsimp only
      have hsucc : iter1.start.val - lo.val = (iter.start.val - lo.val) + 1 := by omega
      refine ⟨by grind, by omega, by grind, ?_, ?_, by omega⟩
      · rw [hsucc, Nat.add_mul, Nat.one_mul]
        omega
      · rw [hres1, hres, hsucc, List.range_succ, List.flatMap_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [List.append_assoc]
        congr 2
        congr 1
        omega
  · simp [horder]

/-- Reading a bounded interval by increasing indices gives its list slice. -/
theorem range_slice {α : Type} [Inhabited α] (xs : List α) (lo hi : Nat)
    (horder : lo ≤ hi) (hbound : hi ≤ xs.length) :
    (List.range (hi - lo)).map (fun offset => xs[lo + offset]!) =
      (xs.drop lo).take (hi - lo) := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_take, List.length_drop]
    omega
  · intro i hleft hright
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    have hb : lo + i < xs.length := by
      simp only [List.length_map, List.length_range] at hleft
      omega
    exact List.getElem!_of_getElem? (List.getElem?_eq_getElem hb)

theorem range_repeat (n : Nat) (rows : List RowTCiMc) :
    (List.range n).flatMap (fun _ => rows) = repeatedRows n rows := by
  simp only [List.flatMap_def, List.map_const', List.length_range, repeatedRows]

@[simp]
theorem repeatedRows_length (n : Nat) (rows : List RowTCiMc) :
    (repeatedRows n rows).length = n * rows.length := by
  simp [repeatedRows, List.map_replicate]

theorem emit_interval_spec (v : Vec I32) (movie cast : I32) (lo hi : Usize)
    (acc : Vec RowTCiMc)
    (body : core.ops.range.Range Usize → Vec RowTCiMc →
      Result (ControlFlow (core.ops.range.Range Usize × Vec RowTCiMc) (Vec RowTCiMc)))
    (hbody : ∀ iter res, body iter res = do
      let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
      match o with
      | none => ok (done res)
      | some i =>
        let id ← Vec.index (core.slice.index.SliceIndexUsizeSlice I32) v i
        let out ← Vec.push res (⟨movie, cast, id⟩ : RowTCiMc)
        ok (cont (iter1, out)))
    (horder : lo.val ≤ hi.val) (hbound : hi.val ≤ v.val.length)
    (hcap : acc.val.length + (hi.val - lo.val) ≤ Usize.max) :
    loop (fun (iter, res) => body iter res) ({start := lo, «end» := hi}, acc)
      ⦃ out => out.val = acc.val ++ projectedRows movie cast
        ((v.val.drop lo.val).take (hi.val - lo.val)) ⦄ := by
  have h := forRange_spec lo hi acc 1 (fun i => [⟨movie, cast, v.val[i]!⟩])
    body
    (fun iter i res => do
      let id ← Vec.index (core.slice.index.SliceIndexUsizeSlice I32) v i
      let out ← Vec.push res (⟨movie, cast, id⟩ : RowTCiMc)
      ok (cont (iter, out)))
    hbody horder (by simpa using hcap) (by
      intro iter i _ hi res hres
      have hb : i.val < v.val.length := hi.trans_le hbound
      step as ⟨id, hid⟩
      step as ⟨out, hout⟩
      refine ⟨out, rfl, by simp [hout], ?_⟩
      rw [hout]
      congr 2
      congr 1
      simpa only [hid] using (List.getElem!_of_getElem? (List.getElem?_eq_getElem hb)).symm)
  apply WP.spec_mono h
  intro out hout
  rw [hout.2, ← List.map_eq_flatMap]
  unfold projectedRows
  rw [← range_slice v.val lo.val hi.val horder hbound, List.map_map]
  rfl

end JoblightCompactRowQ30_optimized
