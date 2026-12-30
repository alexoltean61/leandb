import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Grouping

open Aeneas Aeneas.Std WP Result

namespace JoblightCompactRowQ46_optimized

def bucketValues (classify : α → Option (Usize × I32)) (rows : List α) (group : Nat) : List I32 :=
  rows.filterMap fun row => (classify row).bind fun (g, payload) =>
    if g.val = group then some payload else none

private theorem bucketValues_append (classify : α → Option (Usize × I32)) (xs ys : List α)
    (g : Nat) : bucketValues classify (xs ++ ys) g = bucketValues classify xs g ++ bucketValues classify ys g :=
  List.filterMap_append

private theorem bucketValues_added (classify : α → Option (Usize × I32)) (xs : List α)
    (row : α) (ord : Usize) (value : I32) (hclass : classify row = some (ord, value)) (g : Nat) :
    bucketValues classify (xs ++ [row]) g =
      bucketValues classify xs g ++ if ord.val = g then [value] else [] := by
  rw [bucketValues_append]
  congr 1
  unfold bucketValues
  by_cases hg : ord.val = g <;> simp [hclass, hg]

/-- The offsets place a destination slice for each group inside the value
vector, with successive slices disjoint. -/
structure ScatterLayout (classify : α → Option (Usize × I32)) (rows : List α)
    (groups : Nat) (base : Nat → Nat) (size : Nat) : Prop where
  bounded : ∀ g < groups, base g + (bucketValues classify rows g).length ≤ size
  ordered : ∀ g < groups, ∀ h < groups, g < h →
    base g + (bucketValues classify rows g).length ≤ base h

/-- Write pointers account for the processed rows, and each written part of a
group slice contains its payloads in scan order. -/
structure ScatterAt (classify : α → Option (Usize × I32)) (seen : List α)
    (groups : Nat) (base : Nat → Nat) (size : Nat)
    (positions : alloc.vec.Vec Usize) (values : alloc.vec.Vec I32) : Prop where
  positions_length : positions.val.length = groups
  values_length : values.val.length = size
  position_eq : ∀ g < groups, positions.val[g]?.map (UScalar.val (ty := .Usize)) =
    some (base g + (bucketValues classify seen g).length)
  values_eq : ∀ g < groups, ∀ i < (bucketValues classify seen g).length,
    values.val[base g + i]? = (bucketValues classify seen g)[i]?

/-- The common checked write performed by the three scatter loops. -/
def scatterWrite (positions : alloc.vec.Vec Usize) (values : alloc.vec.Vec I32)
    (g : Usize) (payload : I32) : Result (alloc.vec.Vec Usize × alloc.vec.Vec I32) := do
  let p ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) positions g
  let (_, setValue) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice I32) values p
  let next ← p + 1#usize
  let (_, setPosition) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) positions g
  ok (setPosition next, setValue payload)

theorem scatterWrite_bind (positions : alloc.vec.Vec Usize) (values : alloc.vec.Vec I32)
    (g : Usize) (payload : I32) (f : alloc.vec.Vec Usize × alloc.vec.Vec I32 → Result β) :
    (do let s ← scatterWrite positions values g payload; f s) =
    (do
      let p ← alloc.vec.Vec.index_usize positions g
      let (_, setValue) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice I32) values p
      let next ← p + 1#usize
      let (_, setPosition) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) positions g
      f (setPosition next, setValue payload)) := by
  simp only [scatterWrite, alloc.vec.Vec.index_slice_index, Aeneas.Std.bind_assoc_eq]
  congr 1
  funext p
  congr 1
  funext z
  rcases z with ⟨_, setValue⟩
  change (do
      let s ← (do
        let next ← p + 1#usize
        let (_, setPosition) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) positions g
        ok (setPosition next, setValue payload))
      f s) = (do
      let next ← p + 1#usize
      let (_, setPosition) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) positions g
      f (setPosition next, setValue payload))
  rw [Aeneas.Std.bind_assoc_eq]
  apply congrArg (Bind.bind (p + 1#usize))
  funext next
  rw [Aeneas.Std.bind_assoc_eq]
  apply congrArg (Bind.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) positions g))
  funext z
  rcases z with ⟨_, setPosition⟩
  rfl

/-- A write extends just the selected slice and increments just its pointer.
The full layout provides the bounds needed for both checked indices and
the pointer increment. -/
theorem scatterWrite_spec (classify : α → Option (Usize × I32)) (seen rest : List α)
    (row : α) (ord : Usize) (payload : I32)
    (groups : Nat) (base : Nat → Nat) (size : Nat)
    (positions : alloc.vec.Vec Usize) (values : alloc.vec.Vec I32)
    (hstate : ScatterAt classify seen groups base size positions values)
    (hlayout : ScatterLayout classify ((seen ++ [row]) ++ rest) groups base size)
    (ho : ord.val < groups) (hclass : classify row = some (ord, payload)) :
    scatterWrite positions values ord payload ⦃ positions' values' =>
      ScatterAt classify (seen ++ [row]) groups base size positions' values' ⦄ := by
  obtain ⟨hpsize, hvsize, hpos, hvalues⟩ := hstate
  have hi : ord.val < positions.val.length := hpsize ▸ ho
  unfold scatterWrite
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
  apply spec_bind (alloc.vec.Vec.index_usize_spec positions ord hi)
  intro p hp
  have hstart : p.val = base ord.val + (bucketValues classify seen ord.val).length := by
    have h := hpos ord.val ho
    rw [List.getElem?_eq_getElem hi, ← hp] at h
    exact Option.some.inj h
  have hfull (g : Nat) :
      (bucketValues classify (seen ++ [row]) g).length ≤
        (bucketValues classify ((seen ++ [row]) ++ rest) g).length := by
    simp only [bucketValues_append, List.length_append]
    omega
  have hseen (g : Nat) :
      (bucketValues classify seen g).length ≤
        (bucketValues classify ((seen ++ [row]) ++ rest) g).length := by
    simp only [bucketValues_append, List.length_append]
    omega
  have hnewLen : (bucketValues classify (seen ++ [row]) ord.val).length =
      (bucketValues classify seen ord.val).length + 1 := by
    rw [bucketValues_added classify seen row ord payload hclass, if_pos rfl,
      List.length_append, List.length_singleton]
  have hb : p.val < values.val.length := by
    have hb := hlayout.bounded ord.val ho
    have hh := hfull ord.val
    omega
  apply spec_bind (alloc.vec.Vec.index_mut_usize_spec values p hb)
  rintro ⟨old, setValue⟩ hvalue
  change old = _ ∧ setValue = _ at hvalue
  have hcap : p.val + (1#usize).val ≤ UScalar.max .Usize := by
    have hm := values.property
    rw [UScalar.max_USize_eq]
    change p.val + 1 ≤ Usize.max
    omega
  apply spec_bind (UScalar.add_spec hcap)
  intro next hn
  change next.val = p.val + 1 at hn
  apply spec_bind (alloc.vec.Vec.index_mut_usize_spec positions ord hi)
  rintro ⟨curr, setPos⟩ hset
  change curr = _ ∧ setPos = _ at hset
  apply (spec_ok _).mpr
  change ScatterAt classify (seen ++ [row]) groups base size (setPos next) (setValue payload)
  rw [hset.2, hvalue.2]
  refine ⟨by simp [hpsize], by simp [hvsize], ?_, ?_⟩
  · intro g hg
    change (positions.val.set ord.val next)[g]?.map (UScalar.val (ty := .Usize)) = _
    by_cases eq : ord.val = g
    · subst g
      rw [List.getElem?_set, if_pos rfl, if_pos hi, hnewLen]
      exact congrArg some (by omega)
    · rw [List.getElem?_set_ne eq, bucketValues_added classify seen row ord payload hclass,
        if_neg eq, List.append_nil]
      exact hpos g hg
  · intro g hg i hi'
    change (values.val.set p.val payload)[base g + i]? = _
    by_cases eq : ord.val = g
    · subst g
      rw [hnewLen] at hi'
      rw [bucketValues_added classify seen row ord payload hclass, if_pos rfl]
      by_cases hbefore : i < (bucketValues classify seen ord.val).length
      · rw [List.getElem?_set_ne (by omega), List.getElem?_append_left hbefore]
        exact hvalues _ ho _ hbefore
      · have hu : i = (bucketValues classify seen ord.val).length := by omega
        rw [List.getElem?_set, if_pos (by omega), if_pos hb,
          List.getElem?_append_right (by omega), hu, Nat.sub_self]
        rfl
    · rw [bucketValues_added classify seen row ord payload hclass, if_neg eq, List.append_nil] at hi' ⊢
      have hsep : p.val ≠ base g + i := by
        rcases Nat.lt_or_gt_of_ne eq with hof | hgo
        · have hd := hlayout.ordered ord.val ho g hg hof
          have hl := hfull ord.val
          omega
        · have hd := hlayout.ordered g hg ord.val ho hgo
          have hl := hseen g
          omega
      rw [List.getElem?_set_ne hsep]
      exact hvalues g hg i hi'


def ScatterCode (payload : I32) (selected : Option (Usize × I32)) (code : Usize) : Prop :=
  match selected with
  | none => code = 0#usize
  | some (ordinal, value) => code.val = ordinal.val + 1 ∧ value = payload

def scatterStep {α : Type} (rows : alloc.vec.Vec α) (codeFor : α → Result Usize)
    (payload : α → I32) (skip : Bool) (i : Usize)
    (s : alloc.vec.Vec Usize × alloc.vec.Vec I32) : Result (alloc.vec.Vec Usize × alloc.vec.Vec I32) := do
  let row ← alloc.vec.Vec.index_usize rows i
  let code ← codeFor row
  if skip && code == 0#usize then ok s
  else
    let g ← code - 1#usize
    scatterWrite s.1 s.2 g (payload row)

theorem scatterStep_spec (rows : alloc.vec.Vec α) (classify : α → Option (Usize × I32))
    (codeFor : α → Result Usize) (payload : α → I32) (skip : Bool)
    (groups : Nat) (base : Nat → Nat) (size : Nat) (i : Usize)
    (s : alloc.vec.Vec Usize × alloc.vec.Vec I32) (hi : i.val < rows.val.length)
    (hlayout : ScatterLayout classify rows.val groups base size)
    (hcodes : ∀ row ∈ rows.val, codeFor row ⦃ code => ScatterCode (payload row) (classify row) code ⦄)
    (hbound : ∀ row ∈ rows.val, ∀ g v, classify row = some (g, v) → g.val < groups)
    (hskip : skip = false → ∀ row ∈ rows.val, classify row ≠ none)
    (hst : ScatterAt classify (rows.val.take i.val) groups base size s.1 s.2) :
    scatterStep rows codeFor payload skip i s ⦃ state =>
      ScatterAt classify (rows.val.take (i.val + 1)) groups base size state.1 state.2 ⦄ := by
  unfold scatterStep
  apply spec_bind (alloc.vec.Vec.index_usize_spec rows i hi)
  intro row hrow
  have hm : row ∈ rows.val := hrow ▸ List.getElem_mem hi
  have hstep : rows.val.take (i.val + 1) = rows.val.take i.val ++ [row] := by
    rw [List.take_succ_eq_append_getElem hi, ← hrow]
  have he : (rows.val.take i.val ++ [row]) ++ rows.val.drop (i.val + 1) = rows.val := by
    rw [← hstep, List.take_append_drop]
  apply spec_bind (hcodes row hm)
  intro code hcode
  unfold ScatterCode at hcode
  cases hc : classify row with
  | none =>
    have hz : code = 0#usize := by simpa only [hc] using hcode
    have hs : skip = true := Bool.eq_true_of_not_eq_false (fun hn => hskip hn row hm hc)
    rw [hs, hz]
    simp only [Bool.true_and, beq_self_eq_true, if_true]
    apply (spec_ok _).mpr
    have hv (g : Nat) : bucketValues classify (rows.val.take (i.val + 1)) g =
        bucketValues classify (rows.val.take i.val) g := by
      rw [hstep, bucketValues_append]
      simp [bucketValues, hc]
    exact ⟨hst.positions_length, hst.values_length,
      fun g hg => by rw [hv]; exact hst.position_eq g hg,
      fun g hg j hj => by
        rw [hv] at hj ⊢
        exact hst.values_eq g hg j hj⟩
  | some pair =>
    obtain ⟨g, value⟩ := pair
    have hh : code.val = g.val + 1 ∧ value = payload row := by simpa only [hc] using hcode
    have hzero : code ≠ 0#usize := by
      intro hz
      have he : code.val = 0 := by rw [hz]; rfl
      omega
    simp only [beq_eq_false_iff_ne.mpr hzero, Bool.and_false, Bool.false_eq_true, if_false]
    have ho : (1#usize).val ≤ code.val := by change 1 ≤ code.val; omega
    apply spec_bind (UScalar.sub_spec ho)
    intro ord hord
    have hEq : ord = g := UScalar.eq_of_val_eq (by
      have hc' := hord.1
      change ord.val = code.val - 1 at hc'
      omega)
    rw [hEq, ← hh.2]
    have hl : ScatterLayout classify ((rows.val.take i.val ++ [row]) ++ rows.val.drop (i.val + 1))
        groups base size := by rw [he]; exact hlayout
    rw [hstep]
    exact scatterWrite_spec classify _ _ row g value groups base size s.1 s.2 hst hl (hbound row hm g value hc) hc


/-- Every final slice contains the corresponding classified payload list. -/
def Scattered (classify : α → Option (Usize × I32)) (rows : List α)
    (groups : Nat) (base : Nat → Nat) (size : Nat) (values : alloc.vec.Vec I32) : Prop :=
  values.val.length = size ∧ ∀ g < groups, ∀ i < (bucketValues classify rows g).length,
    values.val[base g + i]? = (bucketValues classify rows g)[i]?

theorem scatterLoop_spec (rows : alloc.vec.Vec α) (classify : α → Option (Usize × I32))
    (codeFor : α → Result Usize) (payload : α → I32) (skip : Bool)
    (groups : Nat) (base : Nat → Nat) (size : Nat)
    (positions : alloc.vec.Vec Usize) (values : alloc.vec.Vec I32)
    (hlayout : ScatterLayout classify rows.val groups base size)
    (hcodes : ∀ row ∈ rows.val, codeFor row ⦃ code => ScatterCode (payload row) (classify row) code ⦄)
    (hbound : ∀ row ∈ rows.val, ∀ g v, classify row = some (g, v) → g.val < groups)
    (hskip : skip = false → ∀ row ∈ rows.val, classify row ≠ none)
    (hinit : ScatterAt classify [] groups base size positions values) :
    loop (fun (it, s) => do
      let (o, next) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
      match o with
      | none => ok (.done s.2)
      | some i =>
        let s' ← scatterStep rows codeFor payload skip i s
        ok (.cont (next, s')))
      ((⟨0#usize, alloc.vec.Vec.len rows⟩ : core.ops.range.Range Usize), positions, values)
    ⦃ out => Scattered classify rows.val groups base size out ⦄ := by
  refine rangeFold_spec (scatterStep rows codeFor payload skip) Prod.snd
    ⟨0#usize, alloc.vec.Vec.len rows⟩ (positions, values)
    (fun k s => ScatterAt classify (rows.val.take k) groups base size s.1 s.2)
    (Scattered classify rows.val groups base size)
    (Nat.zero_le _) hinit
    (fun i s hi hs => scatterStep_spec rows classify codeFor payload skip groups base size i s hi
      hlayout hcodes hbound hskip hs) ?_
  intro ⟨ps, vs⟩ h
  change ScatterAt classify (rows.val.take rows.val.length) groups base size ps vs at h
  rw [List.take_length] at h
  exact ⟨h.values_length, h.values_eq⟩

open joblight_optimized_compact_q46 optimized.q46 optimized.join

def indexedCode (ids : alloc.vec.Vec Usize) (row : Usize × I32) : Result Usize :=
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) ids row.1

private theorem scatterMatched_body (rows : alloc.vec.Vec (Usize × I32)) (ids : alloc.vec.Vec Usize)
    (it : core.ops.range.Range Usize) (p : alloc.vec.Vec Usize) (v : alloc.vec.Vec I32) :
    group_matched_loop3.body rows ids it p v = (do
      let (o, next) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
      match o with
      | none => ok (.done v)
      | some i =>
        let s ← scatterStep rows (indexedCode ids) Prod.snd true i (p, v)
        ok (.cont (next, s))) := by
  unfold group_matched_loop3.body
  apply congrArg (Bind.bind (core.iter.range.IteratorRange.next core.iter.range.StepUsize it))
  funext x
  rcases x with ⟨_ | i, next⟩
  · rfl
  · simp only [scatterStep, indexedCode, alloc.vec.Vec.index_slice_index, Aeneas.Std.bind_assoc_eq]
    apply congrArg (Bind.bind (alloc.vec.Vec.index_usize rows i))
    funext row
    rcases row with ⟨ord, payload⟩
    dsimp only
    apply congrArg (Bind.bind (alloc.vec.Vec.index_usize ids ord))
    funext code
    by_cases h : code = 0#usize
    · simp [h]
    · simp only [bne_iff_ne, if_pos h, Bool.true_and, beq_eq_false_iff_ne.mpr h,
        Bool.false_eq_true, if_false, Aeneas.Std.bind_assoc_eq, scatterWrite_bind]

theorem scatter_matched_spec (rows : alloc.vec.Vec (Usize × I32)) (ids : alloc.vec.Vec Usize)
    (classify : (Usize × I32) → Option (Usize × I32)) (groups : Nat) (base : Nat → Nat) (size : Nat)
    (positions : alloc.vec.Vec Usize) (values : alloc.vec.Vec I32)
    (hlayout : ScatterLayout classify rows.val groups base size)
    (hcodes : ∀ row ∈ rows.val, indexedCode ids row ⦃ code => ScatterCode row.2 (classify row) code ⦄)
    (hbound : ∀ row ∈ rows.val, ∀ g v, classify row = some (g, v) → g.val < groups)
    (hinit : ScatterAt classify [] groups base size positions values) :
    group_matched_loop3 ⟨0#usize, alloc.vec.Vec.len rows⟩ rows ids positions values
      ⦃ out => Scattered classify rows.val groups base size out ⦄ := by
  unfold group_matched_loop3
  simp only [scatterMatched_body]
  exact scatterLoop_spec rows classify (indexedCode ids) Prod.snd true groups base size
    positions values hlayout hcodes hbound (by simp) hinit

private theorem scatterCast_body (rows : alloc.vec.Vec (Usize × I32)) (ids : alloc.vec.Vec Usize)
    (it : core.ops.range.Range Usize) (p : alloc.vec.Vec Usize) (v : alloc.vec.Vec I32) :
    group_cast_loop3.body rows ids it p v = (do
      let (o, next) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
      match o with
      | none => ok (.done v)
      | some i =>
        let s ← scatterStep rows (indexedCode ids) Prod.snd false i (p, v)
        ok (.cont (next, s))) := by
  unfold group_cast_loop3.body
  apply congrArg (Bind.bind (core.iter.range.IteratorRange.next core.iter.range.StepUsize it))
  funext x
  rcases x with ⟨_ | i, next⟩
  · rfl
  · simp only [scatterStep, indexedCode, Bool.false_and, Bool.false_eq_true, if_false,
      alloc.vec.Vec.index_slice_index, Aeneas.Std.bind_assoc_eq, scatterWrite_bind]
    apply congrArg (Bind.bind (alloc.vec.Vec.index_usize rows i))
    funext row
    rcases row with ⟨ord, payload⟩
    rfl

theorem scatter_cast_spec (rows : alloc.vec.Vec (Usize × I32)) (ids : alloc.vec.Vec Usize)
    (classify : (Usize × I32) → Option (Usize × I32)) (groups : Nat) (base : Nat → Nat) (size : Nat)
    (positions : alloc.vec.Vec Usize) (values : alloc.vec.Vec I32)
    (hlayout : ScatterLayout classify rows.val groups base size)
    (hcodes : ∀ row ∈ rows.val, indexedCode ids row ⦃ code => ScatterCode row.2 (classify row) code ⦄)
    (hbound : ∀ row ∈ rows.val, ∀ g v, classify row = some (g, v) → g.val < groups)
    (hactive : ∀ row ∈ rows.val, classify row ≠ none)
    (hinit : ScatterAt classify [] groups base size positions values) :
    group_cast_loop3 ⟨0#usize, alloc.vec.Vec.len rows⟩ rows ids positions values
      ⦃ out => Scattered classify rows.val groups base size out ⦄ := by
  unfold group_cast_loop3
  simp only [scatterCast_body]
  exact scatterLoop_spec rows classify (indexedCode ids) Prod.snd false groups base size
    positions values hlayout hcodes hbound (fun _ => hactive) hinit

end JoblightCompactRowQ46_optimized
