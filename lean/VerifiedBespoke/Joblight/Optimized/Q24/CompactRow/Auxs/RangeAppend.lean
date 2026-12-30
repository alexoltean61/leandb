import VerifiedBespoke.Joblight.Optimized.Q24.CompactRow.Generated

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow

namespace JoblightCompactRowQ24_optimized

/-- A range loop that appends the chunk associated with each visited element. -/
theorem rangeAppend_spec {α β : Type}
    (src : List α) (chunk : α → List β)
    (append : Usize → alloc.vec.Vec β → Result (alloc.vec.Vec β))
    (happend : ∀ i (hi : i.val < src.length) out,
      out.val.length + (chunk src[i.val]).length ≤ Usize.max →
      append i out ⦃ next => next.val = out.val ++ chunk src[i.val] ⦄)
    (r : core.ops.range.Range Usize) (out : alloc.vec.Vec β)
    (hr : r.start.val ≤ r.end.val) (he : r.end.val ≤ src.length)
    (hcap : out.val.length +
      (((src.take r.end.val).drop r.start.val).flatMap chunk).length ≤ Usize.max) :
    (loop (fun (iter, output) => do
      let (idx, iter') ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
      match idx with
      | none => ok (done output)
      | some i =>
        let output' ← append i output
        ok (cont (iter', output'))) (r, out)) ⦃ result =>
      result.val = out.val ++ ((src.take r.end.val).drop r.start.val).flatMap chunk ⦄ := by
  let target := out.val ++ ((src.take r.end.val).drop r.start.val).flatMap chunk
  have htarget : target.length ≤ Usize.max := by simpa [target] using hcap
  apply loop.spec_decr_nat
    (inv := fun (iter, output) =>
      iter.end = r.end ∧ iter.start.val ≤ iter.end.val ∧
      output.val ++ ((src.take r.end.val).drop iter.start.val).flatMap chunk = target)
    (measure := fun (iter, _) => iter.end.val - iter.start.val)
  · intro ⟨iter, output⟩ ⟨hend, hle, hrest⟩
    dsimp at hend hle hrest ⊢
    by_cases hlt : iter.start.val < iter.end.val
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec iter hlt)
      rintro ⟨idx, iter'⟩ hn
      rcases hn with ⟨hidx, hs, he'⟩
      simp only [hidx]
      have hi : iter.start.val < src.length := by rw [hend] at hlt; omega
      have hit : iter.start.val < (src.take r.end.val).length := by
        simp only [List.length_take, Nat.min_eq_left he]
        rwa [hend] at hlt
      have hsplit :
          ((src.take r.end.val).drop iter.start.val).flatMap chunk =
          chunk src[iter.start.val] ++
            ((src.take r.end.val).drop (iter.start.val + 1)).flatMap chunk := by
        rw [List.drop_eq_getElem_cons hit]
        simp
      rw [hsplit, ← hs] at hrest
      have hc : output.val.length + (chunk src[iter.start.val]).length ≤ Usize.max := by
        have hl := congrArg List.length hrest
        simp only [List.length_append] at hl
        omega
      apply spec_bind (happend iter.start hi output hc)
      intro next hnext
      simp only [spec_ok]
      refine ⟨⟨he'.trans hend, ?_, ?_⟩, ?_⟩
      · rw [hs, he']
        omega
      · rw [hnext, List.append_assoc, hrest]
      · rw [he', hs]
        omega
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec iter (by omega))
      rintro ⟨idx, iter'⟩ hn
      simp only [hn.1]
      have hd : (src.take r.end.val).drop iter.start.val = [] := by
        apply List.drop_eq_nil_of_le
        rw [List.length_take, Nat.min_eq_left he, ← hend]
        omega
      simpa [hd, target] using hrest
  · exact ⟨rfl, hr, rfl⟩

end JoblightCompactRowQ24_optimized
