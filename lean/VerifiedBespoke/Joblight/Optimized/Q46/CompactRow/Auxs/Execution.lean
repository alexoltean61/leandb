import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Iteration

open Aeneas Aeneas.Std WP Result ControlFlow
open joblight_optimized_compact_q46 optimized.join optimized.q46

namespace JoblightCompactRowQ46_optimized

private def read (v : alloc.vec.Vec α) (i : Usize) :=
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i

private theorem read_spec (v : alloc.vec.Vec α) (i : Usize) (x : α)
    (h : v.val[i.val]? = some x) : read v i ⦃ y => y = x ⦄ := by
  have hi : i.val < v.val.length := List.getElem?_eq_some_iff.mp h |>.choose
  have hx : v.val[i.val] = x := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h)
  simpa [read, hx] using alloc.vec.Vec.index_usize_spec v i hi

private def offset (c : GroupColumn) (g : Nat) : Usize :=
  c.offsets.val[g]?.getD 0#usize

private def payload (c : GroupColumn) (i : Nat) : I32 :=
  c.values.val[i]?.getD 0#i32

private theorem offset_get (c : GroupColumn) {g : Nat} (hg : g < c.offsets.val.length) :
    c.offsets.val[g]? = some (offset c g) := by
  simp [offset, List.getElem?_eq_getElem hg]

private theorem payload_get (c : GroupColumn) {i : Nat} (hi : i < c.values.val.length) :
    c.values.val[i]? = some (payload c i) := by
  simp [payload, List.getElem?_eq_getElem hi]

/-- Each active group has four readable columns and a valid range in each. -/
def ValidPlan (plan : JoinPlan) (columns : Nat → GroupColumn) : Prop :=
  ∀ g < plan.groups.val, ∀ j < 4,
    plan.columns.val[j]? = some (columns j) ∧
    g + 1 < (columns j).offsets.val.length ∧
    (offset (columns j) (g + 1)).val ≤ (columns j).values.val.length

private def groupRows (c : GroupColumn) (g : Nat) (rows : I32 → List α) : List α :=
  intervalRows (fun i => rows (payload c i)) (offset c g).val (offset c (g + 1)).val

private def step3 (c : Nat → GroupColumn) (g : Nat) (a b d : I32) : List schema.RowTMiMiIdxCi :=
  groupRows (c 3) g fun e => [⟨a, b, d, e⟩]

private def step2 (c : Nat → GroupColumn) (g : Nat) (a b : I32) : List schema.RowTMiMiIdxCi :=
  groupRows (c 2) g (step3 c g a b)

private def step1 (c : Nat → GroupColumn) (g : Nat) (a : I32) : List schema.RowTMiMiIdxCi :=
  groupRows (c 1) g (step2 c g a)

def groupOutput (c : Nat → GroupColumn) (g : Nat) : List schema.RowTMiMiIdxCi :=
  groupRows (c 0) g (step1 c g)

/-- The group traversal used by the extracted executor, retaining multiplicity. -/
def planOutput (plan : JoinPlan) (c : Nat → GroupColumn) : List schema.RowTMiMiIdxCi :=
  intervalRows (groupOutput c) 0 plan.groups.val

private theorem groupRows_spec
    (plan : JoinPlan) (c : GroupColumn) (j g : Usize) (rows : I32 → List α)
    (hc : plan.columns.val[j.val]? = some c)
    (hoff : g.val + 1 < c.offsets.val.length)
    (hend : (offset c (g.val + 1)).val ≤ c.values.val.length)
    (append : I32 → alloc.vec.Vec α → Result (alloc.vec.Vec α))
    (happend : ∀ x v, (v.val ++ rows x).length ≤ Usize.max →
      append x v ⦃ out => out.val = v.val ++ rows x ⦄)
    (v : alloc.vec.Vec α) (hcap : (v.val ++ groupRows c g.val rows).length ≤ Usize.max) :
    (do
      let col ← read plan.columns j
      let lo ← read col.offsets g
      let g' ← g + 1#usize
      let hi ← read col.offsets g'
      loop (fun (it, acc) => do
        let (o, next) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
        match o with
        | none => ok (done acc)
        | some i =>
          let col ← read plan.columns j
          let x ← read col.values i
          let out ← append x acc
          ok (cont (next, out))) (⟨lo, hi⟩, v))
    ⦃ out => out.val = v.val ++ groupRows c g.val rows ⦄ := by
  apply spec_bind (read_spec _ _ _ hc)
  intro result hresult
  simp only [hresult]
  apply spec_bind (read_spec _ _ _ (offset_get c (by omega)))
  intro result hresult
  simp only [hresult]
  have hlen := c.offsets.property
  have hg : g.val + (1#usize).val ≤ Usize.max := by
    change g.val + 1 ≤ Usize.max
    omega
  apply spec_bind (UScalar.add_spec (x := g) (y := 1#usize) (by rw [UScalar.max_USize_eq]; exact hg))
  intro g' hg'
  change g'.val = g.val + 1 at hg'
  apply spec_bind (read_spec _ g' (offset c (g.val + 1)) (by rw [hg']; exact offset_get c hoff))
  intro result hresult
  simp only [hresult]
  unfold groupRows
  let appendAt := fun i acc => do
    let col ← read plan.columns j
    let x ← read col.values i
    append x acc
  have hloop := appendRange_spec (fun i => rows (payload c i)) appendAt
    ⟨offset c g.val, offset c (g.val + 1)⟩ v hcap
    (by
      intro i acc _ hi hroom
      apply spec_bind (read_spec _ _ _ hc)
      intro result hresult
      simp only [hresult]
      apply spec_bind (read_spec _ _ _ (payload_get c (by exact Nat.lt_of_lt_of_le hi hend)))
      intro result hresult
      simp only [hresult]
      exact happend _ _ hroom)
  simp only [appendAt, Aeneas.Std.bind_assoc_eq] at hloop
  exact hloop

private theorem emit_3_spec (plan : JoinPlan) (c : Nat → GroupColumn) (hp : ValidPlan plan c)
    (g : Usize) (hg : g.val < plan.groups.val) (a b d : I32) (v : alloc.vec.Vec schema.RowTMiMiIdxCi)
    (hcap : (v.val ++ step3 c g.val a b d).length ≤ Usize.max) :
    emit_3 plan g a b d v ⦃ out => out.val = v.val ++ step3 c g.val a b d ⦄ := by
  obtain ⟨hc, hoff, hend⟩ := hp _ hg 3 (by decide)
  have hs := groupRows_spec plan (c 3) 3#usize g (fun e => [(⟨a, b, d, e⟩ : schema.RowTMiMiIdxCi)]) hc hoff hend
    (fun e acc => alloc.vec.Vec.push acc ⟨a, b, d, e⟩)
    (by
      intro e acc h
      apply alloc.vec.Vec.push_spec
      simpa using h) v hcap
  exact hs


private theorem emit_2_spec (plan : JoinPlan) (c : Nat → GroupColumn) (hp : ValidPlan plan c)
    (g : Usize) (hg : g.val < plan.groups.val) (a b : I32) (v : alloc.vec.Vec schema.RowTMiMiIdxCi)
    (hcap : (v.val ++ step2 c g.val a b).length ≤ Usize.max) :
    emit_2 plan g a b v ⦃ out => out.val = v.val ++ step2 c g.val a b ⦄ := by
  obtain ⟨hc, hoff, hend⟩ := hp _ hg 2 (by decide)
  exact groupRows_spec plan (c 2) 2#usize g (step3 c g.val a b) hc hoff hend
    (emit_3 plan g a b) (fun d acc h => emit_3_spec plan c hp g hg a b d acc h) v hcap

private theorem emit_1_spec (plan : JoinPlan) (c : Nat → GroupColumn) (hp : ValidPlan plan c)
    (g : Usize) (hg : g.val < plan.groups.val) (a : I32) (v : alloc.vec.Vec schema.RowTMiMiIdxCi)
    (hcap : (v.val ++ step1 c g.val a).length ≤ Usize.max) :
    emit_1 plan g a v ⦃ out => out.val = v.val ++ step1 c g.val a ⦄ := by
  obtain ⟨hc, hoff, hend⟩ := hp _ hg 1 (by decide)
  exact groupRows_spec plan (c 1) 1#usize g (step2 c g.val a) hc hoff hend
    (emit_2 plan g a) (fun b acc h => emit_2_spec plan c hp g hg a b acc h) v hcap

private theorem emit_0_spec (plan : JoinPlan) (c : Nat → GroupColumn) (hp : ValidPlan plan c)
    (g : Usize) (hg : g.val < plan.groups.val) (v : alloc.vec.Vec schema.RowTMiMiIdxCi)
    (hcap : (v.val ++ groupOutput c g.val).length ≤ Usize.max) :
    emit_0 plan g v ⦃ out => out.val = v.val ++ groupOutput c g.val ⦄ := by
  obtain ⟨hc, hoff, hend⟩ := hp _ hg 0 (by decide)
  exact groupRows_spec plan (c 0) 0#usize g (step1 c g.val) hc hoff hend
    (emit_1 plan g) (fun a acc h => emit_1_spec plan c hp g hg a acc h) v hcap

/-- Execution returns the Cartesian products of the four slices of every
group, in traversal order. The length bound covers all checked pushes. -/
theorem execute_spec (plan : JoinPlan) (c : Nat → GroupColumn) (hp : ValidPlan plan c)
    (hcap : (planOutput plan c).length ≤ Usize.max) :
    execute plan ⦃ out => out.val = planOutput plan c ⦄ := by
  exact appendRange_spec (groupOutput c) (emit_0 plan)
    ⟨0#usize, plan.groups⟩ (alloc.vec.Vec.new schema.RowTMiMiIdxCi) hcap
    (fun g v _ hg h => emit_0_spec plan c hp g hg v h)


/-- The payload list for one group of one column. -/
def groupValues (c : GroupColumn) (g : Nat) : List I32 :=
  (List.range' (offset c g).val ((offset c (g + 1)).val - (offset c g).val)).map (payload c)

private theorem groupRows_eq (c : GroupColumn) (g : Nat) (rows : I32 → List α) :
    groupRows c g rows = (groupValues c g).flatMap rows := by
  simp only [groupRows, intervalRows, groupValues, List.flatMap_map]

/-- A row occurs in the traversal exactly when all four of its fields occur
in the corresponding slices of a common active group. -/
theorem mem_planOutput_iff (plan : JoinPlan) (c : Nat → GroupColumn) (row : schema.RowTMiMiIdxCi) :
    row ∈ planOutput plan c ↔ ∃ g < plan.groups.val,
      row.t_id ∈ groupValues (c 0) g ∧ row.mi_id ∈ groupValues (c 1) g ∧
      row.mi_idx_id ∈ groupValues (c 2) g ∧ row.ci_id ∈ groupValues (c 3) g := by
  have hrange (g : Nat) : g ∈ List.range' 0 plan.groups.val ↔ g < plan.groups.val := by
    simp [List.mem_range']
  simp only [planOutput, intervalRows, Nat.sub_zero, List.mem_flatMap, hrange,
    groupOutput, step1, step2, step3, groupRows_eq]
  constructor
  · rintro ⟨g, hg, a, ha, b, hb, d, hd, e, he, hr⟩
    rw [List.mem_singleton] at hr
    subst row
    exact ⟨g, hg, ha, hb, hd, he⟩
  · rintro ⟨g, hg, ha, hb, hd, he⟩
    exact ⟨g, hg, row.t_id, ha, row.mi_id, hb, row.mi_idx_id, hd, row.ci_id, he, by cases row; simp⟩

private theorem length_flatMap_uniform (xs : List α) (f : α → List β) (n : Nat)
    (h : ∀ x, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  simp only [List.length_flatMap, h, List.map_const', List.sum_replicate, smul_eq_mul]

/-- The exact number of checked pushes made by the traversal is the sum of the
products of the four group lengths. -/
theorem length_planOutput (plan : JoinPlan) (c : Nat → GroupColumn) :
    (planOutput plan c).length =
      ((List.range' 0 plan.groups.val).map fun g =>
        (groupValues (c 0) g).length * (groupValues (c 1) g).length *
          (groupValues (c 2) g).length * (groupValues (c 3) g).length).sum := by
  unfold planOutput intervalRows
  simp only [Nat.sub_zero, List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro g _
  have h3 (a b d : I32) : (step3 c g a b d).length = (groupValues (c 3) g).length := by
    unfold step3
    rw [groupRows_eq, ← List.map_eq_flatMap, List.length_map]
  have h2 (a b : I32) : (step2 c g a b).length =
      (groupValues (c 2) g).length * (groupValues (c 3) g).length := by
    unfold step2
    rw [groupRows_eq]
    exact length_flatMap_uniform _ _ _ (h3 a b)
  have h1 (a : I32) : (step1 c g a).length =
      (groupValues (c 1) g).length * ((groupValues (c 2) g).length * (groupValues (c 3) g).length) := by
    unfold step1
    rw [groupRows_eq]
    exact length_flatMap_uniform _ _ _ (h2 a)
  unfold groupOutput
  rw [groupRows_eq, length_flatMap_uniform _ _ _ h1]
  simp only [Nat.mul_assoc]

end JoblightCompactRowQ46_optimized
