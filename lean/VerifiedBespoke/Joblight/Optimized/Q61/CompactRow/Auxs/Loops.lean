import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Generated

open Aeneas Aeneas.Std Result ControlFlow
open joblight_optimized_compact_q61

namespace JoblightCompactRowQ61_optimized

abbrev UsizeRange := core.ops.range.Range Usize

/-- The range-loop form shared by the extracted scans and nested emitters. -/
def rangeLoop (visit : Usize → σ → Result σ) (finish : σ → τ)
    (it : UsizeRange) (state : σ) : Result τ :=
  loop (fun (iter, acc) => do
    let (next, iter') ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
    match next with
    | none => ok (done (finish acc))
    | some index => do
      let acc' ← visit index acc
      ok (cont (iter', acc'))) (it, state)

theorem rangeLoop_spec (visit : Usize → σ → Result σ) (finish : σ → τ)
    (it : UsizeRange) (state : σ) (inv : Nat → σ → Prop)
    (hstart : it.start.val ≤ it.end.val) (hinv : inv it.start.val state)
    (hvisit : ∀ index acc, it.start.val ≤ index.val → index.val < it.end.val →
      inv index.val acc → visit index acc ⦃ acc' => inv (index.val + 1) acc' ⦄)
    (hfinish : ∀ acc, inv it.end.val acc → post (finish acc)) :
    rangeLoop visit finish it state ⦃ post ⦄ := by
  unfold rangeLoop
  apply loop.spec_decr_nat
    (measure := fun (iter, _) => iter.end.val - iter.start.val)
    (inv := fun (iter, acc) => iter.end = it.end ∧ it.start.val ≤ iter.start.val ∧
      iter.start.val ≤ iter.end.val ∧ inv iter.start.val acc)
  · intro ⟨iter, acc⟩ ⟨hend, hle, hbound, hacc⟩
    by_cases h : iter.start.val < iter.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec
      simp only [r_post1]
      have hs := hvisit iter.start acc hle (hend ▸ h) hacc
      step with hs
      refine ⟨r_post3.trans hend, ?_, ?_, ?_, ?_⟩
      · rw [r_post2]; omega
      · rw [r_post2, r_post3]; omega
      · rw [r_post2]; assumption
      · rw [r_post2, r_post3]; omega
    · step with core.iter.range.IteratorRange.next_Usize_none_spec
      simp only [r_post1]
      simp only [WP.spec_ok]
      have he : iter.start.val = it.end.val := by rw [← hend]; omega
      exact hfinish acc (he ▸ hacc)
  · exact ⟨rfl, le_rfl, hstart, hinv⟩

/-- List of contributions from a half-open range. -/
def rangeRows (start stop : Nat) (rows : Nat → List α) : List α :=
  (List.range' start (stop - start)).flatMap rows

theorem rangeRows_done (start stop : Nat) (rows : Nat → List α) (h : stop ≤ start) :
    rangeRows start stop rows = [] := by
  simp [rangeRows, Nat.sub_eq_zero_of_le h]

theorem rangeRows_next (start stop : Nat) (rows : Nat → List α) (h : start < stop) :
    rangeRows start stop rows = rows start ++ rangeRows (start + 1) stop rows := by
  have he : stop - start = (stop - (start + 1)) + 1 := by omega
  unfold rangeRows
  conv_lhs => rw [he, List.range'_succ]
  rfl

/-- Append a list of contributions with a checked capacity bound for each visit. -/
theorem rangeLoop_append_spec (visit : Usize → σ → Result σ) (finish : σ → τ)
    (view : σ → List α) (finalView : τ → List α)
    (valid : σ → Prop) (finalValid : τ → Prop)
    (it : UsizeRange) (state : σ) (rows : Nat → List α)
    (hstart : it.start.val ≤ it.end.val) (hvalid : valid state)
    (hcap : (view state ++ rangeRows it.start.val it.end.val rows).length ≤ Usize.max)
    (hvisit : ∀ i acc, it.start.val ≤ i.val → i.val < it.end.val → valid acc →
      (view acc ++ rows i.val).length ≤ Usize.max →
      visit i acc ⦃ acc' => valid acc' ∧ view acc' = view acc ++ rows i.val ⦄)
    (hfinish : ∀ acc, valid acc → finalValid (finish acc) ∧ finalView (finish acc) = view acc) :
    rangeLoop visit finish it state ⦃ result =>
      finalValid result ∧ finalView result = view state ++ rangeRows it.start.val it.end.val rows ⦄ := by
  apply rangeLoop_spec visit finish it state
    (fun i acc => valid acc ∧ view acc ++ rangeRows i it.end.val rows =
      view state ++ rangeRows it.start.val it.end.val rows) hstart ⟨hvalid, rfl⟩
  · intro i acc hlow hhigh ⟨hv, heq⟩
    rw [rangeRows_next _ _ _ hhigh, ← List.append_assoc] at heq
    have hle := congrArg List.length heq
    rw [List.length_append] at hle
    apply WP.spec_mono (hvisit i acc hlow hhigh hv (by omega))
    rintro acc' ⟨hv', ha⟩
    exact ⟨hv', by rw [ha, heq]⟩
  · intro acc ⟨hv, heq⟩
    obtain ⟨hf, he⟩ := hfinish acc hv
    refine ⟨hf, ?_⟩
    simpa [he, rangeRows_done _ _ _ le_rfl] using heq

end JoblightCompactRowQ61_optimized
