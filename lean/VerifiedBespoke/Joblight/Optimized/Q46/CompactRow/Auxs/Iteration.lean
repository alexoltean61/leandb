import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Generated

open Aeneas Aeneas.Std WP Result ControlFlow
open joblight_optimized_compact_q46

namespace JoblightCompactRowQ46_optimized

/-- Concatenate the contributions of the indices in the half-open interval. -/
def intervalRows (rows : Nat → List α) (start stop : Nat) : List α :=
  (List.range' start (stop - start)).flatMap rows

theorem intervalRows_step (rows : Nat → List α) {start stop : Nat} (h : start < stop) :
    intervalRows rows start stop = rows start ++ intervalRows rows (start + 1) stop := by
  unfold intervalRows
  conv_lhs => rw [show stop - start = (stop - (start + 1)) + 1 by omega, List.range'_succ]
  rfl

theorem intervalRows_empty (rows : Nat → List α) {start stop : Nat} (h : stop ≤ start) :
    intervalRows rows start stop = [] := by
  simp [intervalRows, Nat.sub_eq_zero_of_le h]

/-- Total specification of a range loop that appends one list per index.
The invariant reserves space for every element still to be appended. -/
theorem appendRange_spec
    (rows : Nat → List α) (appendAt : Usize → alloc.vec.Vec α → Result (alloc.vec.Vec α))
    (iter : core.ops.range.Range Usize) (acc : alloc.vec.Vec α)
    (hcap : (acc.val ++ intervalRows rows iter.start.val iter.end.val).length ≤ Usize.max)
    (hstep : ∀ i v, iter.start.val ≤ i.val → i.val < iter.end.val →
      (v.val ++ rows i.val).length ≤ Usize.max →
      appendAt i v ⦃ r => r.val = v.val ++ rows i.val ⦄) :
    loop (fun (it, v) => do
      let (opt, next) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
      match opt with
      | none => ok (done v)
      | some i =>
        let r ← appendAt i v
        ok (cont (next, r))) (iter, acc)
    ⦃ r => r.val = acc.val ++ intervalRows rows iter.start.val iter.end.val ⦄ := by
  let target := acc.val ++ intervalRows rows iter.start.val iter.end.val
  apply loop.spec_decr_nat
    (measure := fun (it, _) => it.end.val - it.start.val)
    (inv := fun (it, v) => it.end = iter.end ∧ iter.start.val ≤ it.start.val ∧
      v.val ++ intervalRows rows it.start.val it.end.val = target)
  · rintro ⟨it, v⟩ ⟨hend, hstart, htarget⟩
    dsimp only
    by_cases hlt : it.start.val < it.end.val
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
      rintro ⟨opt, next⟩ h
      change opt = some it.start ∧ next.start.val = it.start.val + 1 ∧ next.end = it.end at h
      rcases h with ⟨hopt, hnext, hnextEnd⟩
      simp only [hopt]
      rw [intervalRows_step rows hlt, ← List.append_assoc] at htarget
      have hroom : (v.val ++ rows it.start.val).length ≤ Usize.max := by
        have hlen := congrArg List.length htarget
        rw [List.length_append] at hlen
        change target.length ≤ Usize.max at hcap
        omega
      apply spec_bind (hstep it.start v hstart (hend ▸ hlt) hroom)
      intro result hresult
      simp only [spec_ok]
      refine ⟨⟨hnextEnd.trans hend, by omega, ?_⟩, ?_⟩
      · rw [hresult, hnextEnd, hnext, htarget]
      · rw [hnextEnd, hnext]
        omega
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
      rintro ⟨opt, next⟩ h
      change opt = none ∧ next = it at h
      rcases h with ⟨hopt, _⟩
      simpa [hopt, spec_ok, intervalRows_empty rows (show it.end.val ≤ it.start.val by omega)] using htarget
  · exact ⟨rfl, Nat.le_refl _, rfl⟩


/-- A checked forward range iteration with a state invariant indexed by
the number of entries consumed. -/
theorem rangeFold_spec
    (update : Usize → σ → Result σ) (finish : σ → β)
    (iter : core.ops.range.Range Usize) (state : σ)
    (inv : Nat → σ → Prop) (post : β → Prop)
    (hstart : iter.start.val ≤ iter.end.val)
    (hinit : inv iter.start.val state)
    (hupdate : ∀ i s, i.val < iter.end.val → inv i.val s →
      update i s ⦃ s' => inv (i.val + 1) s' ⦄)
    (hfinish : ∀ s, inv iter.end.val s → post (finish s)) :
    loop (fun (it, s) => do
      let (opt, next) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
      match opt with
      | none => ok (done (finish s))
      | some i =>
        let r ← update i s
        ok (cont (next, r))) (iter, state) ⦃ post ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (it, _) => it.end.val - it.start.val)
    (inv := fun (it, s) => it.end = iter.end ∧ it.start.val ≤ it.end.val ∧ inv it.start.val s)
  · rintro ⟨it, s⟩ ⟨hend, hle, hinv⟩
    dsimp only
    by_cases hlt : it.start.val < it.end.val
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
      rintro ⟨opt, next⟩ h
      change opt = some it.start ∧ next.start.val = it.start.val + 1 ∧ next.end = it.end at h
      rcases h with ⟨hopt, hnext, hnextEnd⟩
      simp only [hopt]
      apply spec_bind (hupdate it.start s (hend ▸ hlt) hinv)
      intro s' hs'
      simp only [spec_ok]
      refine ⟨⟨hnextEnd.trans hend, by rw [hnextEnd, hnext]; omega, ?_⟩, ?_⟩
      · rwa [hnext]
      · rw [hnextEnd, hnext]
        omega
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
      rintro ⟨opt, next⟩ h
      change opt = none ∧ next = it at h
      simp only [h.1]
      have hi : it.start.val = iter.end.val := by rw [← hend]; omega
      exact hfinish s (hi ▸ hinv)
  · exact ⟨rfl, hstart, hinit⟩

theorem filled_spec (len value : Usize) :
    optimized.index.filled len value ⦃ v => v.val = List.replicate len.val value ⦄ := by
  have hcap : len.val ≤ Usize.max := by scalar_tac
  have hs := appendRange_spec (fun _ => [value]) (fun _ v => alloc.vec.Vec.push v value)
    ⟨0#usize, len⟩ (alloc.vec.Vec.new Usize)
    (by simpa [intervalRows, ← List.map_eq_flatMap, List.map_const'] using hcap)
    (by
      intro i v _ _ hv
      apply alloc.vec.Vec.push_spec
      have hh : v.val.length + 1 ≤ Usize.max := by simpa using hv
      omega)
  have hrows : intervalRows (fun _ => [value]) 0 len.val = List.replicate len.val value := by
    simp [intervalRows, ← List.map_eq_flatMap, List.map_const']
  change (_ ⦃ (r : alloc.vec.Vec Usize) => r.val = [] ++ intervalRows (fun _ => [value]) 0 len.val ⦄) at hs
  rw [hrows, List.nil_append] at hs
  exact hs

end JoblightCompactRowQ46_optimized
