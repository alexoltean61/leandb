import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Generated

open Aeneas Aeneas.Std
open joblight_optimized_compact_q30
open optimized.compact.q30

namespace JoblightCompactRowQ30_optimized

private def fillBody (value : α) (r : core.ops.range.Range Usize) (out : alloc.vec.Vec α) :
    Result (ControlFlow (core.ops.range.Range Usize × alloc.vec.Vec α) (alloc.vec.Vec α)) := do
  let (i, r') ← core.iter.range.IteratorRange.next core.iter.range.StepUsize r
  match i with
  | none => Result.ok (.done out)
  | some _ =>
    let out' ← out.push value
    Result.ok (.cont (r', out'))

private theorem fill_spec (value : α) (count : Usize) :
    loop (fun (r, out) => fillBody value r out) (⟨0#usize, count⟩, alloc.vec.Vec.new α) ⦃ res =>
      res.val = List.replicate count.val value ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun (r, out) => r.end = count ∧ r.start.val ≤ count.val ∧
      out.val = List.replicate r.start.val value)
    (measure := fun (r, _) => r.end.val - r.start.val)
  · rintro ⟨r, out⟩ ⟨hrend, hstart, hout⟩
    unfold fillBody
    step as ⟨o, r', ho, he⟩
    by_cases h : r.start.val < r.end.val
    · simp only [if_pos h] at ho
      obtain ⟨hn, hs⟩ := ho
      simp only [hn]
      have hlen : out.val.length < Usize.max := by
        have hmax : count.val ≤ Usize.max := by scalar_tac
        rw [hout, List.length_replicate]
        rw [hrend] at h
        omega
      step as ⟨out', hout'⟩
      refine ⟨he.trans hrend, ?_, ?_, ?_⟩
      · rw [hs, ← hrend]
        omega
      · rw [hout', hout, hs, List.replicate_succ']
      · simp only [he, hs]
        omega
    · simp only [if_neg h] at ho
      obtain ⟨hn, _⟩ := ho
      have hd : r.start.val = count.val := by rw [hrend] at h; omega
      simpa only [hn, WP.spec_ok, hd] using hout
  · simp

theorem dense_zero_positions (size : Usize) :
    DenseTitleIndex.new_loop0 ⟨0#usize, size⟩ (alloc.vec.Vec.with_capacity U32 size) ⦃ res =>
      res.val = List.replicate size.val 0#u32 ⦄ :=
  fill_spec 0#u32 size

theorem dense_zero_payloads (size : Usize) :
    DenseTitleIndex.new_loop3 ⟨0#usize, size⟩ (alloc.vec.Vec.with_capacity I32 size) ⦃ res =>
      res.val = List.replicate size.val 0#i32 ⦄ :=
  fill_spec 0#i32 size

theorem fallback_filled (size value : Usize) :
    optimized.index.filled size value ⦃ res => res.val = List.replicate size.val value ⦄ :=
  fill_spec value size

theorem fallback_zero_payloads (size : Usize) :
    optimized.join.scatter_loop0 ⟨0#usize, size⟩ (alloc.vec.Vec.new I32) ⦃ res =>
      res.val = List.replicate size.val 0#i32 ⦄ :=
  fill_spec 0#i32 size

end JoblightCompactRowQ30_optimized
