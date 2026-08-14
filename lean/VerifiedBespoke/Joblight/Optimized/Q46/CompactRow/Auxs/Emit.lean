import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Groups
import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Range

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_optimized_compact_q46.optimized joblight_optimized_compact_q46.schema

namespace JoblightCompactRowQ46_optimized

set_option maxHeartbeats 1200000

abbrev Output := Vec RowTMiMiIdxCi

def readAt {α : Type} (v : Vec α) (i : Usize) : Result α :=
  Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i

theorem readAt_spec {α : Type} (v : Vec α) (i : Usize) (x : α)
    (h : v.val[i.val]? = some x) :
    readAt v i ⦃ result => result = x ⦄ := by
  unfold readAt
  have hb := (List.getElem?_eq_some_iff.mp h).1
  step as ⟨value, hv⟩
  grind

theorem readAt_default_spec {α : Type} [Inhabited α] (v : Vec α) (i : Usize)
    (h : i.val < v.val.length) :
    readAt v i ⦃ result => result = v.val[i.val]! ⦄ :=
  readAt_spec v i _ (by
    rw [List.getElem?_eq_getElem h, getElem!_pos v.val i.val h])

theorem bind_eq_spec {α β : Type} {r : Result α} {k : α → Result β} {x : α}
    {post : β → Prop} (hr : r ⦃ y => y = x ⦄) (hk : k x ⦃ post ⦄) :
    (r >>= k) ⦃ post ⦄ := by
  apply WP.spec_bind hr
  intro y hy
  cases hy
  exact hk

structure SliceRep (column : join.GroupColumn) (group : Nat) (xs : List I32) : Prop where
  bounds : ∃ lo hi : Usize,
    column.offsets.val[group]? = some lo ∧ column.offsets.val[group + 1]? = some hi ∧
    lo.val ≤ hi.val ∧ hi.val ≤ column.values.val.length ∧
    (column.values.val.drop lo.val).take (hi.val - lo.val) = xs

theorem column_slice {column : join.GroupColumn} {keys : List I32} {rows : List KeyRow}
    (h : ColumnRep column keys rows) {group : Nat} {key : I32}
    (hk : keys[group]? = some key) :
    SliceRep column group (payloads rows key) :=
  ⟨h.2.2 group key hk⟩

def withSlice {β : Type} (column : join.GroupColumn) (group : Usize)
    (next : Usize → Usize → Result β) : Result β := do
  let lo ← readAt column.offsets group
  let upper ← group + 1#usize
  let hi ← readAt column.offsets upper
  next lo hi

theorem withSlice_spec {β : Type} {column : join.GroupColumn} {group : Usize} {xs : List I32}
    (h : SliceRep column group.val xs) (next : Usize → Usize → Result β)
    (post : β → Prop)
    (hnext : ∀ lo hi, lo.val ≤ hi.val → hi.val ≤ column.values.val.length →
      (column.values.val.drop lo.val).take (hi.val - lo.val) = xs → next lo hi ⦃ post ⦄) :
    withSlice column group next ⦃ post ⦄ := by
  obtain ⟨lo, hi, hlo, hhi, hord, hbound, hxs⟩ := h.bounds
  unfold withSlice
  apply bind_eq_spec (readAt_spec _ _ _ hlo)
  have hplus : group.val + 1 ≤ Usize.max := by
    have hh := (List.getElem?_eq_some_iff.mp hhi).1
    have hlen := column.offsets.property
    omega
  step as ⟨upper, hupper⟩
  apply bind_eq_spec (readAt_spec _ _ hi (by simpa only [hupper] using hhi))
  exact hnext lo hi hord hbound hxs


/-- Exact slices for one group, in the planner's column order. -/
structure PayloadColumns where
  titles : List I32
  info : List I32
  indices : List I32
  cast : List I32

def GroupSlices (plan : join.JoinPlan) (group : Nat) (p : PayloadColumns) : Prop :=
  ∃ ct cm cx cc,
    plan.columns.val[0]? = some ct ∧ plan.columns.val[1]? = some cm ∧
    plan.columns.val[2]? = some cx ∧ plan.columns.val[3]? = some cc ∧
    SliceRep ct group p.titles ∧ SliceRep cm group p.info ∧
    SliceRep cx group p.indices ∧ SliceRep cc group p.cast

def rows3 (p : PayloadColumns) (t mi idx : I32) : List RowTMiMiIdxCi :=
  p.cast.flatMap (fun ci => [⟨t, mi, idx, ci⟩])

private theorem emit3_spec (plan : join.JoinPlan) (group : Usize)
    (p : PayloadColumns) (t mi idx : I32) (out : Output)
    (hs : GroupSlices plan group.val p)
    (hcap : out.val.length + (rows3 p t mi idx).length ≤ Usize.max) :
    q46.emit_3 plan group t mi idx out
      ⦃ result => result.val = out.val ++ rows3 p t mi idx ⦄ := by
  obtain ⟨ct, cm, cx, cc, ht, hm, hx, hc, hst, hsm, hsx, hsc⟩ := hs
  have hcol := hc
  have hslice := hsc
  let column := cc
  unfold q46.emit_3
  apply bind_eq_spec (readAt_spec _ 3#usize column hcol)
  change withSlice column group _ ⦃ _ ⦄
  apply withSlice_spec hslice
  intro lo hi hlo hhi hvals
  unfold q46.emit_3_loop
  let f : I32 → List RowTMiMiIdxCi := fun ci => [⟨t, mi, idx, ci⟩]
  have he := rangeOutputs_values column.values.val f hlo hhi
  rw [hvals] at he
  apply WP.spec_mono (rangeAppend_spec lo hi out (fun i => f column.values.val[i]!)
    (q46.emit_3_loop.body plan.columns t mi idx) id _
    (by intros; rfl) hlo (by simpa only [he, rows3, f] using hcap) ?_)
  · rintro _ ⟨res, rfl, hr⟩
    simpa only [id_eq, he, rows3, f] using hr
  · intro iter i res _ hib hsize
    apply bind_eq_spec (readAt_spec _ 3#usize column hcol)
    apply bind_eq_spec (readAt_default_spec column.values i (lt_of_lt_of_le hib hhi))
    have hlen : res.val.length < Usize.max := by
      change res.val.length + 1 ≤ Usize.max at hsize
      omega
    step as ⟨out', hout'⟩
    exact ⟨out', rfl, hout'⟩

def rows2 (p : PayloadColumns) (t mi : I32) : List RowTMiMiIdxCi :=
  p.indices.flatMap (fun idx => rows3 p t mi idx)

private theorem emit2_spec (plan : join.JoinPlan) (group : Usize)
    (p : PayloadColumns) (t mi : I32) (out : Output)
    (hs : GroupSlices plan group.val p)
    (hcap : out.val.length + (rows2 p t mi).length ≤ Usize.max) :
    q46.emit_2 plan group t mi out
      ⦃ result => result.val = out.val ++ rows2 p t mi ⦄ := by
  obtain ⟨ct, cm, cx, cc, ht, hm, hx, hc, hst, hsm, hsx, hsc⟩ := hs
  have hs' : GroupSlices plan group.val p :=
    ⟨ct, cm, cx, cc, ht, hm, hx, hc, hst, hsm, hsx, hsc⟩
  have hcol := hx
  have hslice := hsx
  let column := cx
  unfold q46.emit_2
  apply bind_eq_spec (readAt_spec _ 2#usize column hcol)
  change withSlice column group _ ⦃ _ ⦄
  apply withSlice_spec hslice
  intro lo hi hlo hhi hvals
  unfold q46.emit_2_loop
  let f : I32 → List RowTMiMiIdxCi := fun idx => rows3 p t mi idx
  have he := rangeOutputs_values column.values.val f hlo hhi
  rw [hvals] at he
  apply WP.spec_mono (rangeAppend_spec lo hi out (fun i => f column.values.val[i]!)
    (q46.emit_2_loop.body plan.columns plan.groups plan.seed_relation
      plan.dense_lookup plan.distinct_keys plan.reduction_order plan.surviving_keys group t mi) id _
    (by intros; rfl) hlo (by simpa only [he, rows2, f] using hcap) ?_)
  · rintro _ ⟨res, rfl, hr⟩
    simpa only [id_eq, he, rows2, f] using hr
  · intro iter i res _ hib hsize
    apply bind_eq_spec (readAt_spec _ 2#usize column hcol)
    apply bind_eq_spec (readAt_default_spec column.values i (lt_of_lt_of_le hib hhi))
    apply WP.spec_bind (emit3_spec plan group p t mi column.values.val[i.val]! res hs' hsize)
    intro out' hout'
    exact ⟨out', rfl, hout'⟩

def rows1 (p : PayloadColumns) (t : I32) : List RowTMiMiIdxCi :=
  p.info.flatMap (fun mi => rows2 p t mi)

private theorem emit1_spec (plan : join.JoinPlan) (group : Usize)
    (p : PayloadColumns) (t : I32) (out : Output)
    (hs : GroupSlices plan group.val p)
    (hcap : out.val.length + (rows1 p t).length ≤ Usize.max) :
    q46.emit_1 plan group t out
      ⦃ result => result.val = out.val ++ rows1 p t ⦄ := by
  obtain ⟨ct, cm, cx, cc, ht, hm, hx, hc, hst, hsm, hsx, hsc⟩ := hs
  have hs' : GroupSlices plan group.val p :=
    ⟨ct, cm, cx, cc, ht, hm, hx, hc, hst, hsm, hsx, hsc⟩
  have hcol := hm
  have hslice := hsm
  let column := cm
  unfold q46.emit_1
  apply bind_eq_spec (readAt_spec _ 1#usize column hcol)
  change withSlice column group _ ⦃ _ ⦄
  apply withSlice_spec hslice
  intro lo hi hlo hhi hvals
  unfold q46.emit_1_loop
  let f : I32 → List RowTMiMiIdxCi := fun mi => rows2 p t mi
  have he := rangeOutputs_values column.values.val f hlo hhi
  rw [hvals] at he
  apply WP.spec_mono (rangeAppend_spec lo hi out (fun i => f column.values.val[i]!)
    (q46.emit_1_loop.body plan.columns plan.groups plan.seed_relation
      plan.dense_lookup plan.distinct_keys plan.reduction_order plan.surviving_keys group t) id _
    (by intros; rfl) hlo (by simpa only [he, rows1, f] using hcap) ?_)
  · rintro _ ⟨res, rfl, hr⟩
    simpa only [id_eq, he, rows1, f] using hr
  · intro iter i res _ hib hsize
    apply bind_eq_spec (readAt_spec _ 1#usize column hcol)
    apply bind_eq_spec (readAt_default_spec column.values i (lt_of_lt_of_le hib hhi))
    apply WP.spec_bind (emit2_spec plan group p t column.values.val[i.val]! res hs' hsize)
    intro out' hout'
    exact ⟨out', rfl, hout'⟩

def rows0 (p : PayloadColumns) : List RowTMiMiIdxCi :=
  p.titles.flatMap (fun t => rows1 p t)

private theorem emit0_spec (plan : join.JoinPlan) (group : Usize)
    (p : PayloadColumns) (out : Output)
    (hs : GroupSlices plan group.val p)
    (hcap : out.val.length + (rows0 p).length ≤ Usize.max) :
    q46.emit_0 plan group out
      ⦃ result => result.val = out.val ++ rows0 p ⦄ := by
  obtain ⟨ct, cm, cx, cc, ht, hm, hx, hc, hst, hsm, hsx, hsc⟩ := hs
  have hs' : GroupSlices plan group.val p :=
    ⟨ct, cm, cx, cc, ht, hm, hx, hc, hst, hsm, hsx, hsc⟩
  have hcol := ht
  have hslice := hst
  let column := ct
  unfold q46.emit_0
  apply bind_eq_spec (readAt_spec _ 0#usize column hcol)
  change withSlice column group _ ⦃ _ ⦄
  apply withSlice_spec hslice
  intro lo hi hlo hhi hvals
  unfold q46.emit_0_loop
  let f : I32 → List RowTMiMiIdxCi := fun t => rows1 p t
  have he := rangeOutputs_values column.values.val f hlo hhi
  rw [hvals] at he
  apply WP.spec_mono (rangeAppend_spec lo hi out (fun i => f column.values.val[i]!)
    (q46.emit_0_loop.body plan.columns plan.groups plan.seed_relation
      plan.dense_lookup plan.distinct_keys plan.reduction_order plan.surviving_keys group) id _
    (by intros; rfl) hlo (by simpa only [he, rows0, f] using hcap) ?_)
  · rintro _ ⟨res, rfl, hr⟩
    simpa only [id_eq, he, rows0, f] using hr
  · intro iter i res _ hib hsize
    apply bind_eq_spec (readAt_spec _ 0#usize column hcol)
    apply bind_eq_spec (readAt_default_spec column.values i (lt_of_lt_of_le hib hhi))
    apply WP.spec_bind (emit1_spec plan group p column.values.val[i.val]! res hs' hsize)
    intro out' hout'
    exact ⟨out', rfl, hout'⟩


def allRows (groups : Nat) (data : Nat → PayloadColumns) : List RowTMiMiIdxCi :=
  rangeOutputs (fun i => rows0 (data i)) 0 groups

theorem execute_spec (plan : join.JoinPlan) (data : Nat → PayloadColumns)
    (hs : ∀ group < plan.groups.val, GroupSlices plan group (data group))
    (hcap : (allRows plan.groups.val data).length ≤ Usize.max) :
    q46.execute plan ⦃ out => out.val = allRows plan.groups.val data ⦄ := by
  cases plan with
  | mk cols groups seed dense distinct order surviving =>
    unfold q46.execute q46.execute_loop
    apply WP.spec_mono (rangeAppend_spec 0#usize groups (Vec.new RowTMiMiIdxCi)
      (fun i => rows0 (data i)) (q46.execute_loop.body cols groups seed dense distinct order surviving)
      id _ (by intros; rfl) (by scalar_tac) (by simpa [allRows] using hcap) ?_)
    · rintro _ ⟨out, rfl, hout⟩
      simpa [allRows] using hout
    · intro iter i out _ hib hsize
      apply WP.spec_bind (emit0_spec _ i (data i.val) out (hs _ hib) hsize)
      intro out' hout'
      exact ⟨out', rfl, hout'⟩

end JoblightCompactRowQ46_optimized
