import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Emit
import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Semantics

open Aeneas Aeneas.Std
open joblight_optimized_compact_q30
open optimized.compact.q30

namespace JoblightCompactRowQ30_optimized

private def scanBody (v : alloc.vec.Vec α) (emit : α → alloc.vec.Vec β → Result (alloc.vec.Vec β))
    (r : core.ops.range.Range Usize) (out : alloc.vec.Vec β) :
    Result (ControlFlow (core.ops.range.Range Usize × alloc.vec.Vec β) (alloc.vec.Vec β)) := do
  let (o, r') ← core.iter.range.IteratorRange.next core.iter.range.StepUsize r
  match o with
  | none => Result.ok (.done out)
  | some i =>
    let a ← v.index_usize i
    let out' ← emit a out
    Result.ok (.cont (r', out'))

private theorem scan_spec (v : alloc.vec.Vec α) (rows : α → List β)
    (emit : α → alloc.vec.Vec β → Result (alloc.vec.Vec β))
    (hemit : ∀ a ∈ v.val, ∀ out, out.val.length + (rows a).length ≤ Usize.max →
      emit a out ⦃ res => res.val = out.val ++ rows a ⦄)
    (hcap : (v.val.flatMap rows).length ≤ Usize.max) :
    loop (fun (r, out) => scanBody v emit r out)
      (⟨0#usize, v.len⟩, alloc.vec.Vec.new β) ⦃ res => res.val = v.val.flatMap rows ⦄ := by
  have h := appendRange_spec (scanBody v emit) v rows
    ⟨0#usize, v.len⟩ (alloc.vec.Vec.new β) (by simp) (by simp)
    (by simpa [rangeRows_all] using hcap)
    (by
      intro r out hr
      obtain ⟨⟨o, r'⟩, hnext, ho, _⟩ :=
        WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec r hr)
      simp [scanBody, hnext, ho])
    (by
      intro r out hi hr hfit
      unfold scanBody
      step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, hs, he⟩
      simp only [ho]
      step as ⟨a, ha⟩
      have hamem : a ∈ v.val := ha ▸ List.getElem_mem hi
      have hsafe : out.val.length + (rows a).length ≤ Usize.max := by simpa [ha] using hfit
      step with hemit a hamem out hsafe as ⟨out', hout⟩
      exact ⟨r', out', rfl, hs, he, by simpa [ha] using hout⟩)
  simpa [rangeRows_all] using h

/-- Every in-range dense slot supplies exactly the payloads for its movie. An
out-of-range key has no matches. -/
def DenseMatches (db : CompactDb) (index : DenseTitleIndex) : Prop :=
  ∀ cast : I32 × I32,
    let key := IScalar.hcast .Usize cast.1
    if h : key.val < index.ranges.val.length then
      let r := index.ranges.val[key.val]
      r.start.val ≤ r.end.val ∧ r.end.val ≤ index.companies.val.length ∧
        (rangeRows index.companies r.start.val r.end.val).map (makeRow cast.1 cast.2) =
          castAnswers db cast
    else castAnswers db cast = []

private def denseEmit (index : DenseTitleIndex) (cast : I32 × I32)
    (out : alloc.vec.Vec schema.RowTCiMc) : Result (alloc.vec.Vec schema.RowTCiMc) := do
  let key ← lift (IScalar.hcast .Usize cast.1)
  if key < index.ranges.len then
    let r ← index.ranges.index_usize key
    let first ← lift (UScalar.cast .Usize r.start)
    let last ← lift (UScalar.cast .Usize r.end)
    DenseTitleIndex.execute_loop0_loop0 ⟨first, last⟩ index.companies out cast.1 cast.2
  else Result.ok out

private theorem denseEmit_spec (db : CompactDb) (index : DenseTitleIndex)
    (hmatch : DenseMatches db index) (cast : I32 × I32)
    (out : alloc.vec.Vec schema.RowTCiMc)
    (hcap : out.val.length + (castAnswers db cast).length ≤ Usize.max) :
    denseEmit index cast out ⦃ res => res.val = out.val ++ castAnswers db cast ⦄ := by
  have hm := hmatch cast
  unfold denseEmit
  simp only [lift, bind_tc_ok]
  split
  · rename_i h
    have hk : (IScalar.hcast .Usize cast.1).val < index.ranges.val.length := h
    simp only [dif_pos hk] at hm
    obtain ⟨hstart, hend, hrows⟩ := hm
    step as ⟨r, hr⟩
    let first := UScalar.cast .Usize r.start
    let last := UScalar.cast .Usize r.end
    change DenseTitleIndex.execute_loop0_loop0 ⟨first, last⟩ index.companies out cast.1 cast.2 ⦃
      res => res.val = out.val ++ castAnswers db cast ⦄
    have hf : first.val = r.start.val := U32.cast_Usize_val_eq _
    have hl : last.val = r.end.val := U32.cast_Usize_val_eq _
    have hs : first.val ≤ last.val := by simpa only [hf, hl, hr] using hstart
    have he : last.val ≤ index.companies.val.length := by simpa only [hl, hr] using hend
    have heq : (rangeRows index.companies first.val last.val).map (makeRow cast.1 cast.2) =
        castAnswers db cast := by simpa only [hf, hl, hr] using hrows
    have hfit : out.val.length + (rangeRows index.companies first.val last.val).length ≤ Usize.max := by
      rw [← heq, List.length_map] at hcap
      exact hcap
    step with dense_emit_range index.companies cast.1 cast.2 ⟨first, last⟩ out hs he hfit as ⟨res, hres⟩
    rw [hres, heq]
  · rename_i h
    have hk : ¬ (IScalar.hcast .Usize cast.1).val < index.ranges.val.length := h
    simp only [dif_neg hk] at hm
    simp [hm]

theorem dense_execute (db : CompactDb) (index : DenseTitleIndex)
    (hmatch : DenseMatches db index) (hcap : AnswerCapacity db) :
    DenseTitleIndex.execute index db.cast_infos ⦃ res => res.val = answerRows db ⦄ := by
  unfold DenseTitleIndex.execute DenseTitleIndex.execute_loop0
  have heq : (fun (r, out) => DenseTitleIndex.execute_loop0.body index db.cast_infos r out) =
      (fun (r, out) => scanBody db.cast_infos (denseEmit index) r out) := by
    funext state
    obtain ⟨r, out⟩ := state
    unfold DenseTitleIndex.execute_loop0.body scanBody
    simp only [alloc.vec.Vec.index_slice_index]
    apply (bind_eq_iff _ _ _).mpr
    rintro ⟨next, r'⟩ _
    cases next with
    | none => rfl
    | some i =>
      apply (bind_eq_iff _ _ _).mpr
      rintro ⟨movie, cast⟩ _
      let key := IScalar.hcast .Usize movie
      change (if key < index.ranges.len then do
        let slot ← index.ranges.index_usize key
        let res ← DenseTitleIndex.execute_loop0_loop0
          ⟨UScalar.cast .Usize slot.start, UScalar.cast .Usize slot.end⟩ index.companies out movie cast
        Result.ok (ControlFlow.cont (r', res))
      else Result.ok (ControlFlow.cont (r', out))) =
        (do
          let res ← denseEmit index (movie, cast) out
          Result.ok (ControlFlow.cont (r', res)))
      simp only [denseEmit, lift, bind_tc_ok]
      by_cases hk : key < index.ranges.len
      · simp only [key, if_pos hk, bind_assoc_eq]
      · simp only [key, if_neg hk, bind_tc_ok]
  rw [heq]
  apply scan_spec _ (castAnswers db)
  · intro cast _ out hfit
    exact denseEmit_spec db index hmatch cast out hfit
  · change (answerRows db).length ≤ Usize.max
    rwa [answerRows_length db]

/-- A successful lookup identifies a bounded company slice and the number of
qualifying title rows. An absent key has an empty answer chunk. -/
def FallbackMatches (db : CompactDb) (index : optimized.q30.TitleIndex) : Prop :=
  ∀ cast : I32 × I32, optimized.index.KeyIndex.lookup index.keys cast.1 ⦃ found =>
    match found with
    | none => castAnswers db cast = []
    | some group => ∃ first last count : Usize,
        index.companies.offsets.val[group.val]? = some first ∧
        index.companies.offsets.val[group.val + 1]? = some last ∧
        index.title_counts.val[group.val]? = some count ∧
        first.val ≤ last.val ∧ last.val ≤ index.companies.values.val.length ∧
        (List.replicate count.val
          ((rangeRows index.companies.values first.val last.val).map (makeRow cast.1 cast.2))).flatten =
          castAnswers db cast ⦄

private theorem fallbackEmit_spec (db : CompactDb) (index : optimized.q30.TitleIndex)
    (hmatch : FallbackMatches db index) (cast : I32 × I32)
    (out : alloc.vec.Vec schema.RowTCiMc)
    (hcap : out.val.length + (castAnswers db cast).length ≤ Usize.max) :
    index.emit cast.1 cast.2 out ⦃ res => res.val = out.val ++ castAnswers db cast ⦄ := by
  unfold optimized.q30.TitleIndex.emit
  step with hmatch cast as ⟨found, hf⟩
  cases found with
  | none => simp_all
  | some group =>
    obtain ⟨first, last, count, hfirst, hlast, hcount, hs, he, hrows⟩ := hf
    obtain ⟨hg₀, hfirst⟩ := List.getElem?_eq_some_iff.mp hfirst
    obtain ⟨hg₁, hlast⟩ := List.getElem?_eq_some_iff.mp hlast
    obtain ⟨hgc, hcount⟩ := List.getElem?_eq_some_iff.mp hcount
    have hmax := index.companies.offsets.len_ineq
    step as ⟨first', hf'⟩
    step as ⟨succ, hsucc⟩
    step as ⟨last', hl'⟩
    step as ⟨count', hc'⟩
    have eq₁ : first' = first := hf'.trans hfirst
    have eq₂ : last' = last := hl'.trans (by simpa only [hsucc] using hlast)
    have eq₃ : count' = count := hc'.trans hcount
    subst first' last' count'
    have hfit : out.val.length + count.val * (last.val - first.val) ≤ Usize.max := by
      rwa [← hrows, length_replicate_flatten, List.length_map, rangeRows_length _ he] at hcap
    step with fallback_emit_repeat as ⟨res, hres⟩
    rw [hres, eq₁, eq₂, eq₃, hrows]

theorem fallback_execute (db : CompactDb) (index : optimized.q30.TitleIndex)
    (hmatch : FallbackMatches db index) (hcap : AnswerCapacity db) :
    q30_compact_loop1 ⟨0#usize, db.cast_infos.len⟩ db.cast_infos index (alloc.vec.Vec.new _) ⦃ res =>
      res.val = answerRows db ⦄ := by
  unfold q30_compact_loop1
  have heq : (fun (r, out) => q30_compact_loop1.body db.cast_infos index r out) =
      (fun (r, out) => scanBody db.cast_infos (fun cast => index.emit cast.1 cast.2) r out) := by
    funext state
    obtain ⟨r, out⟩ := state
    unfold q30_compact_loop1.body scanBody
    simp only [alloc.vec.Vec.index_slice_index]
    rfl
  rw [heq]
  apply scan_spec _ (castAnswers db)
  · intro cast _ out hfit
    exact fallbackEmit_spec db index hmatch cast out hfit
  · change (answerRows db).length ≤ Usize.max
    rwa [answerRows_length db]

end JoblightCompactRowQ30_optimized
