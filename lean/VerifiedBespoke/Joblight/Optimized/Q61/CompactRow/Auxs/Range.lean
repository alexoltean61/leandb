import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Auxs.Model

open Aeneas Aeneas.Std alloc.vec Result ControlFlow

namespace JoblightCompactRowQ61_optimized

abbrev Range := core.ops.range.Range Usize

/-- Traverse an extracted range, establishing the invariant at the next index
    after each visit and decreasing the unvisited length. -/
theorem rangeLoop_spec {σ β : Type} (lo hi : Usize) (init : σ)
    (body : Range → σ → Result (ControlFlow (Range × σ) β))
    (finish : σ → β) (visit : Range → Usize → σ → Result (ControlFlow (Range × σ) β))
    (inv : Nat → σ → Prop)
    (hbody : ∀ iter s, body iter s = do
      let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
      match o with
      | none => ok (done (finish s))
      | some i => visit iter1 i s)
    (horder : lo.val ≤ hi.val) (hinit : inv lo.val init)
    (hvisit : ∀ next i s, lo.val ≤ i.val → i.val < hi.val → inv i.val s →
      visit next i s ⦃ r => ∃ s', r = cont (next, s') ∧ inv (i.val + 1) s' ⦄) :
    loop (fun (iter, s) => body iter s) ({start := lo, «end» := hi}, init)
      ⦃ r => ∃ s, r = finish s ∧ inv hi.val s ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun (iter, s) => iter.end = hi ∧ lo.val ≤ iter.start.val ∧
      iter.start.val ≤ hi.val ∧ inv iter.start.val s)
    (measure := fun (iter, _) => hi.val - iter.start.val)
  · rintro ⟨iter, s⟩ ⟨hend, hlo, hhi, hs⟩
    dsimp only
    rw [hbody]
    step
    split
    · simp only [WP.spec_ok]
      have he : iter.start.val = hi.val := by grind
      exact ⟨s, rfl, he ▸ hs⟩
    next i =>
      simp at o_post1
      have he : i.val = iter.start.val := by grind
      apply WP.spec_mono (hvisit iter1 i s (he.symm ▸ hlo) (by grind) (he.symm ▸ hs))
      rintro _ ⟨s', rfl, hs'⟩
      dsimp only
      exact ⟨by grind, by grind, by grind, by simpa [← o_post1.2.2, he] using hs', by grind⟩
  · exact ⟨rfl, Nat.le_refl _, horder, hinit⟩

def rangeOutputs {β : Type} (outputs : Nat → List β) (lo hi : Nat) : List β :=
  (List.range (hi - lo)).flatMap (fun offset => outputs (lo + offset))

theorem rangeOutputs_succ {β : Type} (outputs : Nat → List β) {lo i : Nat} (h : lo ≤ i) :
    rangeOutputs outputs lo (i + 1) = rangeOutputs outputs lo i ++ outputs i := by
  have hs : i + 1 - lo = i - lo + 1 := by omega
  simp [rangeOutputs, hs, List.range_succ, show lo + (i - lo) = i by omega]

theorem rangeOutputs_length_le {β : Type} (outputs : Nat → List β) (lo : Nat) {i hi : Nat}
    (h : i ≤ hi) :
    (rangeOutputs outputs lo i).length ≤ (rangeOutputs outputs lo hi).length := by
  have he : (List.range (hi - lo)).take (i - lo) = List.range (i - lo) := by
    rw [List.take_range, Nat.min_eq_left (by omega)]
  have hh := congrArg (fun xs : List Nat => (xs.flatMap fun j => outputs (lo + j)).length)
    (List.take_append_drop (i - lo) (List.range (hi - lo)))
  rw [he, List.flatMap_append, List.length_append] at hh
  unfold rangeOutputs
  omega

/-- Each visit uses the budget of its exact appended list, including when the
    sizes of consecutive visits differ. -/
theorem rangeAppend_spec {β γ : Type} (lo hi : Usize) (acc : Vec β)
    (outputs : Nat → List β)
    (body : Range → Vec β → Result (ControlFlow (Range × Vec β) γ))
    (finish : Vec β → γ)
    (visit : Range → Usize → Vec β → Result (ControlFlow (Range × Vec β) γ))
    (hbody : ∀ iter res, body iter res = do
      let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
      match o with
      | none => ok (done (finish res))
      | some i => visit iter1 i res)
    (horder : lo.val ≤ hi.val)
    (hsize : acc.val.length + (rangeOutputs outputs lo.val hi.val).length ≤ Usize.max)
    (hvisit : ∀ iter i res, lo.val ≤ i.val → i.val < hi.val →
      res.val.length + (outputs i.val).length ≤ Usize.max →
      visit iter i res ⦃ r => ∃ res1, r = cont (iter, res1) ∧
        res1.val = res.val ++ outputs i.val ⦄) :
    loop (fun (iter, res) => body iter res) ({ start := lo, «end» := hi }, acc)
      ⦃ r => ∃ res, r = finish res ∧ res.val = acc.val ++ rangeOutputs outputs lo.val hi.val ⦄ := by
  apply rangeLoop_spec lo hi acc body finish visit
    (fun i res => res.val = acc.val ++ rangeOutputs outputs lo.val i) hbody horder
  · simp [rangeOutputs]
  · intro iter i res hlo hhi hres
    have hnext := rangeOutputs_succ outputs hlo
    have hcap : res.val.length + (outputs i.val).length ≤ Usize.max := by
      rw [hres, List.length_append, Nat.add_assoc, ← List.length_append, ← hnext]
      exact (Nat.add_le_add_left (rangeOutputs_length_le outputs lo.val (by omega)) _).trans hsize
    apply WP.spec_mono (hvisit iter i res hlo hhi hcap)
    rintro _ ⟨out, rfl, hout⟩
    exact ⟨out, rfl, by rw [hout, hres, hnext, List.append_assoc]⟩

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

theorem rangeOutputs_values {α β : Type} [Inhabited α]
    (xs : List α) (f : α → List β) {lo hi : Nat} (hlo : lo ≤ hi) (hhi : hi ≤ xs.length) :
    rangeOutputs (fun i => f xs[i]!) lo hi = ((xs.drop lo).take (hi - lo)).flatMap f := by
  rw [← range_slice xs lo hi hlo hhi]
  simp [rangeOutputs, List.flatMap_map]

/-- A loop can thread a borrowed value alongside its output vector. -/
theorem rangeAppendThread_spec {τ β : Type} (lo hi : Usize) (borrow : τ) (acc : Vec β)
    (outputs : Nat → List β)
    (body : Range → τ → Vec β → Result (ControlFlow (Range × τ × Vec β) (Vec β)))
    (visit : Range → Usize → τ → Vec β → Result (ControlFlow (Range × τ × Vec β) (Vec β)))
    (hbody : ∀ iter x res, body iter x res = do
      let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
      match o with
      | none => ok (done res)
      | some i => visit iter1 i x res)
    (horder : lo.val ≤ hi.val)
    (hsize : acc.val.length + (rangeOutputs outputs lo.val hi.val).length ≤ Usize.max)
    (hvisit : ∀ iter i res, lo.val ≤ i.val → i.val < hi.val →
      res.val.length + (outputs i.val).length ≤ Usize.max →
      visit iter i borrow res ⦃ r => ∃ res1, r = cont (iter, borrow, res1) ∧
        res1.val = res.val ++ outputs i.val ⦄) :
    loop (fun (iter, x, res) => body iter x res) ({ start := lo, «end» := hi }, borrow, acc)
      ⦃ res => res.val = acc.val ++ rangeOutputs outputs lo.val hi.val ⦄ := by
  apply WP.spec_mono (rangeLoop_spec lo hi (borrow, acc)
    (fun iter s => body iter s.1 s.2) Prod.snd (fun iter i s => visit iter i s.1 s.2)
    (fun i (x, res) => x = borrow ∧ res.val = acc.val ++ rangeOutputs outputs lo.val i)
    (fun iter s => hbody iter s.1 s.2) horder (by simp [rangeOutputs]) ?_)
  · rintro res ⟨⟨x, out⟩, rfl, _, hout⟩
    exact hout
  · rintro iter i ⟨x, res⟩ hlo hhi ⟨hx, hres⟩
    cases hx
    have hnext := rangeOutputs_succ outputs hlo
    have hcap : res.val.length + (outputs i.val).length ≤ Usize.max := by
      rw [hres, List.length_append, Nat.add_assoc, ← List.length_append, ← hnext]
      exact (Nat.add_le_add_left (rangeOutputs_length_le outputs lo.val (by omega)) _).trans hsize
    apply WP.spec_mono (hvisit iter i res hlo hhi hcap)
    rintro _ ⟨out, rfl, hout⟩
    exact ⟨(borrow, out), rfl, rfl, by rw [hout, hres, hnext, List.append_assoc]⟩

end JoblightCompactRowQ61_optimized
