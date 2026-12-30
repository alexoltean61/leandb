import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Iteration

open Aeneas Aeneas.Std WP Result
open joblight_optimized_compact_q46 optimized.q46

namespace JoblightCompactRowQ46_optimized

/-- Each ordinal is in range, its counter records the number of retained
rows with that ordinal, and a zero key count means the scan found no rows. -/
structure MatchedAt (n : Nat) (m : MatchedRows) : Prop where
  counts_length : m.counts.val.length = n
  ordinal_bound : ∀ p ∈ m.rows.val, p.1.val < n
  count_eq : ∀ i < n, m.counts.val[i]?.map (UScalar.val (ty := .Usize)) =
    some (m.rows.val.countP fun p => decide (p.1.val = i))
  keys_bound : m.keys.val ≤ m.rows.val.length
  keys_zero : m.keys.val = 0 ↔ m.rows.val = []

theorem matched_new_spec (n : Usize) :
    MatchedRows.new n ⦃ m => MatchedAt n.val m ∧ m.rows.val = [] ⦄ := by
  unfold MatchedRows.new
  apply spec_bind (filled_spec n 0#usize)
  intro counts hcounts
  apply (spec_ok _).mpr
  refine ⟨⟨by simp [hcounts], ?_, ?_, Nat.le_refl _, by change (0 : Nat) = 0 ↔ ([] : List (Usize × I32)) = []; simp⟩, rfl⟩
  · intro p hp
    cases hp
  · intro i hi
    change counts.val[i]?.map (UScalar.val (ty := .Usize)) = some 0
    simp [hcounts, hi]

private theorem count_bound (rows : List (Usize × I32)) (i : Nat) :
    rows.countP (fun p => decide (p.1.val = i)) ≤ rows.length :=
  List.countP_le_length

theorem matched_push_spec (m : MatchedRows) (n : Nat) (ord : Usize) (payload : I32)
    (hm : MatchedAt n m) (ho : ord.val < n) (hcap : m.rows.val.length < Usize.max) :
    m.push ord payload ⦃ out =>
      MatchedAt n out ∧ out.rows.val = m.rows.val ++ [(ord, payload)] ⦄ := by
  obtain ⟨hlen, hords, hcount, hkeys, hzero⟩ := hm
  have hi : ord.val < m.counts.val.length := hlen ▸ ho
  unfold MatchedRows.push
  simp only [alloc.vec.Vec.index_slice_index]
  apply spec_bind (alloc.vec.Vec.index_usize_spec m.counts ord hi)
  intro previous hp
  have hp' : previous.val = m.rows.val.countP (fun p => decide (p.1.val = ord.val)) := by
    have h := hcount ord.val ho
    rw [List.getElem?_eq_getElem hi, ← hp] at h
    exact Option.some.inj h
  have hprev : previous.val ≤ m.rows.val.length := hp' ▸ count_bound m.rows.val ord.val
  have hkBound : m.keys.val + (1#usize).val ≤ UScalar.max .Usize := by
    rw [UScalar.max_USize_eq]
    change m.keys.val + 1 ≤ Usize.max
    omega
  have hcBound : previous.val + (1#usize).val ≤ UScalar.max .Usize := by
    rw [UScalar.max_USize_eq]
    change previous.val + 1 ≤ Usize.max
    omega
  have hkeyStep : (if previous = 0#usize then m.keys + 1#usize else ok m.keys) ⦃ keys =>
      keys.val = if previous = 0#usize then m.keys.val + 1 else m.keys.val ⦄ := by
    split
    · exact UScalar.add_spec hkBound
    · exact (spec_ok _).mpr rfl
  apply spec_bind hkeyStep
  intro keys hk
  apply spec_bind (UScalar.add_spec hcBound)
  intro count hc
  change count.val = previous.val + 1 at hc
  simp only [alloc.vec.Vec.index_mut_slice_index]
  apply spec_bind (alloc.vec.Vec.index_mut_usize_spec m.counts ord hi)
  rintro ⟨old, setCount⟩ hs
  change old = _ ∧ setCount = _ at hs
  apply spec_bind (alloc.vec.Vec.push_spec _ _ hcap)
  intro rows hrows
  apply (spec_ok _).mpr
  rw [hs.2]
  refine ⟨⟨by simp [hlen], ?_, ?_, ?_, ?_⟩, hrows⟩
  · intro p hp
    change p ∈ rows.val at hp
    rw [hrows, List.mem_append, List.mem_singleton] at hp
    exact hp.elim (hords p) (fun h => h ▸ ho)
  · intro i hi'
    have hsrc := hcount i hi'
    change (m.counts.val.set ord.val count)[i]?.map (UScalar.val (ty := .Usize)) =
      some (rows.val.countP (fun p => decide (p.1.val = i)))
    rw [List.getElem?_set, hrows, List.countP_append]
    by_cases he : ord.val = i
    · subst i
      simp [hi, hc, hp']
    · simp [he, hsrc]
  · change keys.val ≤ rows.val.length
    rw [hrows, List.length_append, List.length_singleton, hk]
    split <;> omega
  · change keys.val = 0 ↔ rows.val = []
    rw [hrows, hk]
    constructor
    · split
      · omega
      · next hp0 =>
        intro hn
        have hnil := hzero.mp hn
        have hpval : previous.val = (0#usize).val := by simp [hp', hnil]
        exact (hp0 (UScalar.eq_of_val_eq hpval)).elim
    · simp


/-- A count vector for retained rows, indexed by seed ordinal. -/
structure RowCounts (n : Nat) (rows : List (Usize × I32)) (counts : alloc.vec.Vec Usize) : Prop where
  length_eq : counts.val.length = n
  ordinal_bound : ∀ p ∈ rows, p.1.val < n
  count_eq : ∀ i < n, counts.val[i]?.map (UScalar.val (ty := .Usize)) =
    some (rows.countP fun p => decide (p.1.val = i))

theorem RowCounts.empty (n : Usize) (counts : alloc.vec.Vec Usize)
    (h : counts.val = List.replicate n.val 0#usize) : RowCounts n.val [] counts := by
  refine ⟨by simp [h], by simp, ?_⟩
  intro i hi
  simp [h, hi]

def bump (counts : alloc.vec.Vec Usize) (ord : Usize) : Result (alloc.vec.Vec Usize) := do
  let old ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) counts ord
  let new ← old + 1#usize
  let (_, setCount) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) counts ord
  ok (setCount new)

theorem bump_bind (counts : alloc.vec.Vec Usize) (ord : Usize)
    (f : alloc.vec.Vec Usize → Result β) :
    (do let cs ← bump counts ord; f cs) =
    (do
      let old ← alloc.vec.Vec.index_usize counts ord
      let new ← old + 1#usize
      let (_, setCount) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) counts ord
      f (setCount new)) := by
  simp only [bump, alloc.vec.Vec.index_slice_index, Aeneas.Std.bind_assoc_eq]
  congr 1

theorem bump_spec (n : Nat) (rows : List (Usize × I32))
    (counts : alloc.vec.Vec Usize) (ord : Usize) (payload : I32)
    (hr : RowCounts n rows counts) (hi : ord.val < n) (hcap : rows.length < Usize.max) :
    bump counts ord ⦃ counts' => RowCounts n (rows ++ [(ord, payload)]) counts' ⦄ := by
  obtain ⟨hlen, hords, hcount⟩ := hr
  have hind : ord.val < counts.val.length := hlen ▸ hi
  unfold bump
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
  apply spec_bind (alloc.vec.Vec.index_usize_spec counts ord hind)
  intro old hold
  have hval : old.val = rows.countP (fun p => decide (p.1.val = ord.val)) := by
    have hh := hcount ord.val hi
    rw [List.getElem?_eq_getElem hind, ← hold] at hh
    exact Option.some.inj hh
  have hadd : old.val + (1#usize).val ≤ UScalar.max .Usize := by
    rw [UScalar.max_USize_eq, hval]
    have hb := count_bound rows ord.val
    change rows.countP (fun p => decide (p.1.val = ord.val)) + 1 ≤ Usize.max
    omega
  apply spec_bind (UScalar.add_spec hadd)
  intro new hnew
  change new.val = old.val + 1 at hnew
  apply spec_bind (alloc.vec.Vec.index_mut_usize_spec counts ord hind)
  rintro ⟨_, setCount⟩ h
  change _ ∧ setCount = counts.set ord at h
  apply (spec_ok _).mpr
  rw [h.2]
  refine ⟨by simp [hlen], ?_, ?_⟩
  · intro p hp
    rw [List.mem_append, List.mem_singleton] at hp
    exact hp.elim (hords p) (fun e => e ▸ hi)
  · intro i hi'
    have hs := hcount i hi'
    change (counts.val.set ord.val new)[i]?.map (UScalar.val (ty := .Usize)) = _
    rw [List.getElem?_set, List.countP_append]
    by_cases he : ord.val = i
    · subst i
      simp [hind, hnew, hval]
    · simp [he, hs]


private theorem sum_countP_ordinals (n : Nat) (rows : List (Usize × I32))
    (h : ∀ row ∈ rows, row.1.val < n) :
    ((List.range n).map fun i => rows.countP (fun p => decide (p.1.val = i))).sum = rows.length := by
  induction rows with
  | nil => simp [List.map_const']
  | cons x xs ih =>
    have hx : x.1.val ∈ List.range n := List.mem_range.mpr (h x (List.mem_cons_self))
    have hs : ((List.range n).map fun i => if x.1.val = i then 1 else 0).sum = 1 := by
      have he : ((List.range n).map fun i => if x.1.val = i then 1 else 0).sum =
          (List.range n).count x.1.val := by
        generalize List.range n = indices
        induction indices with
        | nil => rfl
        | cons i is ih' =>
          by_cases hEq : x.1.val = i
          · subst i
            simp [ih']
            omega
          · have hEq' : i ≠ x.1.val := Ne.symm hEq
            simp [hEq, hEq', ih']
      rw [he, List.count_eq_one_of_mem List.nodup_range hx]
    simp only [List.countP_cons, decide_eq_true_eq, List.sum_map_add, List.length_cons, hs]
    rw [ih (fun row hr => h row (List.mem_cons_of_mem _ hr))]

theorem RowCounts.sum_eq {n : Nat} {rows : List (Usize × I32)} {counts : alloc.vec.Vec Usize}
    (h : RowCounts n rows counts) : (counts.val.map (UScalar.val (ty := .Usize))).sum = rows.length := by
  have he : counts.val.map (UScalar.val (ty := .Usize)) =
      (List.range n).map (fun i => rows.countP (fun p => decide (p.1.val = i))) := by
    apply List.ext_getElem
    · simp [h.length_eq]
    · intro i hi hj
      have hi' : i < counts.val.length := by simpa only [List.length_map] using hi
      have hn : i < n := by simpa only [h.length_eq] using hi'
      have hc := h.count_eq i hn
      rw [List.getElem?_eq_getElem hi'] at hc
      rw [List.getElem_map, List.getElem_map, List.getElem_range]
      exact Option.some.inj hc
  rw [he, sum_countP_ordinals n rows h.ordinal_bound]

end JoblightCompactRowQ46_optimized
