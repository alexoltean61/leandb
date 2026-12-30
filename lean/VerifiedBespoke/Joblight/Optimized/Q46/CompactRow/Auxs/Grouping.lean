import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Offsets

open Aeneas Aeneas.Std WP Result ControlFlow
open joblight_optimized_compact_q46 optimized.q46

namespace JoblightCompactRowQ46_optimized

def positiveCounts (counts : List Usize) : List Usize :=
  counts.filter fun count => decide (count ≠ 0#usize)

def groupCode (counts : List Usize) (ordinal : Nat) : Nat :=
  if counts[ordinal]?.getD 0#usize = 0#usize then 0
  else (positiveCounts (counts.take ordinal)).length + 1

/-- Compaction assigns consecutive one-based group codes to the surviving
ordinals, reserving zero for ordinals with no matching cast rows. -/
theorem group_codes_spec (counts groupIds : alloc.vec.Vec Usize)
    (hlen : groupIds.val.length = counts.val.length) :
    group_cast_loop0 ⟨0#usize, alloc.vec.Vec.len groupIds⟩ counts groupIds (alloc.vec.Vec.new Usize)
      ⦃ ids positive => ids.val.length = counts.val.length ∧ positive.val = positiveCounts counts.val ∧
        ∀ i < counts.val.length, ids.val[i]?.map (UScalar.val (ty := .Usize)) =
          some (groupCode counts.val i) ⦄ := by
  unfold group_cast_loop0
  apply loop.spec_decr_nat
    (measure := fun (it, _, _) => it.end.val - it.start.val)
    (inv := fun (it, ids, groups) => it.end.val = counts.val.length ∧ it.start.val ≤ it.end.val ∧
      ids.val.length = counts.val.length ∧ groups.val = positiveCounts (counts.val.take it.start.val) ∧
      ∀ i < it.start.val, ids.val[i]?.map (UScalar.val (ty := .Usize)) =
        some (groupCode counts.val i))
  · rintro ⟨it, ids, groups⟩ ⟨hend, hstart, hids, hgroups, hinv⟩
    unfold group_cast_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
      rintro ⟨opt, next⟩ h
      change opt = some it.start ∧ next.start.val = it.start.val + 1 ∧ next.end = it.end at h
      rcases h with ⟨hopt, hnext, he⟩
      simp only [hopt, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
      have hi : it.start.val < counts.val.length := hend ▸ hlt
      have hi' : it.start.val < ids.val.length := hids ▸ hi
      apply spec_bind (alloc.vec.Vec.index_usize_spec counts it.start hi)
      intro count hc
      have hstep : counts.val.take next.start.val = counts.val.take it.start.val ++ [count] := by
        rw [hnext, List.take_succ_eq_append_getElem hi, ← hc]
      have hnextLen : next.end.val = counts.val.length := he ▸ hend
      have hnextLe : next.start.val ≤ next.end.val := by rw [he, hnext]; omega
      have hdec : next.end.val - next.start.val < it.end.val - it.start.val := by rw [he, hnext]; omega
      have hd (code : Usize) (hcode : code.val = groupCode counts.val it.start.val) :
          ∀ i < next.start.val, ((ids.set it.start code).val[i]?).map (UScalar.val (ty := .Usize)) =
            some (groupCode counts.val i) := by
        intro i hi''
        change (ids.val.set it.start.val code)[i]?.map (UScalar.val (ty := .Usize)) = _
        by_cases hie : i = it.start.val
        · subst i
          rw [List.getElem?_set, if_pos rfl, if_pos hi']
          exact congrArg some hcode
        · rw [List.getElem?_set_ne (Ne.symm hie)]
          exact hinv i (by omega)
      split
      · next hnonzero =>
        have hn : count ≠ 0#usize := fun h => by rw [h] at hnonzero; exact (lt_irrefl _) hnonzero
        have hcap : groups.val.length < Usize.max := by
          have hle : groups.val.length ≤ it.start.val := by
            rw [hgroups]
            exact Nat.le_trans (List.length_filter_le _ _) (by simp)
          have := counts.property
          omega
        apply spec_bind (alloc.vec.Vec.push_spec groups count hcap)
        intro groups' hg
        apply spec_bind (alloc.vec.Vec.index_mut_usize_spec ids it.start hi')
        rintro ⟨old, back⟩ hback
        change old = _ ∧ back = _ at hback
        apply (spec_ok _).mpr
        rw [hback.2]
        refine ⟨⟨hnextLen, hnextLe, by simp [hids], ?_, ?_⟩, hdec⟩
        · rw [hg, hgroups, hstep]
          have hn' : count.val ≠ 0 := fun h => hn (UScalar.eq_of_val_eq h)
          simp [positiveCounts, List.filter_append, hn']
        · apply hd
          change groups'.val.length = _
          rw [hg, List.length_append, List.length_singleton, hgroups]
          unfold groupCode
          rw [List.getElem?_eq_getElem hi, ← hc]
          simp [hn]
      · next hzero =>
        have hz : count = 0#usize := by
          apply UScalar.eq_of_val_eq
          change count.val = 0
          change ¬ 0 < count.val at hzero
          omega
        apply spec_bind (alloc.vec.Vec.index_mut_usize_spec ids it.start hi')
        rintro ⟨old, back⟩ hback
        change old = _ ∧ back = _ at hback
        apply (spec_ok _).mpr
        rw [hback.2]
        refine ⟨⟨hnextLen, hnextLe, by simp [hids], ?_, ?_⟩, hdec⟩
        · rw [hstep, hgroups]
          simp [positiveCounts, List.filter_append, hz]
        · apply hd
          unfold groupCode
          rw [List.getElem?_eq_getElem hi, ← hc]
          simp [hz]
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
      rintro ⟨opt, next⟩ h
      change opt = none ∧ next = it at h
      simp only [h.1]
      apply (spec_ok _).mpr
      have he : it.start.val = counts.val.length := by omega
      rw [he, List.take_length] at hgroups
      rw [he] at hinv
      exact ⟨hids, hgroups, hinv⟩
  · exact ⟨hlen, Nat.zero_le _, hlen, rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩


/-- The initial write positions are the starting offsets of each group. -/
theorem initial_positions_spec (offsets : alloc.vec.Vec Usize) (size : Usize)
    (hsize : size.val ≤ offsets.val.length) :
    group_cast_loop1 ⟨0#usize, size⟩ offsets (alloc.vec.Vec.new Usize)
      ⦃ positions => positions.val = offsets.val.take size.val ⦄ := by
  let update := fun i (positions : alloc.vec.Vec Usize) => do
    let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) offsets i
    alloc.vec.Vec.push positions x
  have hs := rangeFold_spec update id ⟨0#usize, size⟩ (alloc.vec.Vec.new Usize)
    (fun i positions => positions.val = offsets.val.take i)
    (fun positions => positions.val = offsets.val.take size.val) (Nat.zero_le _) rfl
    (by
      intro i positions hi hpos
      have hi' := Nat.lt_of_lt_of_le hi hsize
      have hcap : positions.val.length < Usize.max := by
        have hmax := offsets.property
        rw [hpos, List.length_take]
        omega
      unfold update
      simp only [alloc.vec.Vec.index_slice_index]
      apply spec_bind (alloc.vec.Vec.index_usize_spec offsets i hi')
      intro x hx
      apply spec_mono (alloc.vec.Vec.push_spec positions x hcap)
      intro p hp
      rw [hp, hpos, hx, List.take_succ_eq_append_getElem hi'])
    (fun _ h => h)
  simp only [update, Aeneas.Std.bind_assoc_eq] at hs
  exact hs

/-- The scatter destination initially contains one zero for each payload to be
written. -/
theorem initial_values_spec (size : Usize) :
    group_cast_loop2 ⟨0#usize, size⟩ (alloc.vec.Vec.new I32)
      ⦃ values => values.val = List.replicate size.val 0#i32 ⦄ := by
  have hcap : size.val ≤ Usize.max := by scalar_tac
  have hs := appendRange_spec (fun _ => [0#i32]) (fun _ v => alloc.vec.Vec.push v 0#i32)
    ⟨0#usize, size⟩ (alloc.vec.Vec.new I32)
    (by simpa [intervalRows, ← List.map_eq_flatMap, List.map_const'] using hcap)
    (by
      intro i v _ _ hv
      apply alloc.vec.Vec.push_spec
      have hh : v.val.length + 1 ≤ Usize.max := by simpa using hv
      omega)
  have hrows : intervalRows (fun _ => [0#i32]) 0 size.val = List.replicate size.val 0#i32 := by
    simp [intervalRows, ← List.map_eq_flatMap, List.map_const']
  change (_ ⦃ (r : alloc.vec.Vec I32) => r.val = [] ++ intervalRows (fun _ => [0#i32]) 0 size.val ⦄) at hs
  rw [hrows, List.nil_append] at hs
  exact hs


/-- Surviving seed ordinals paired with their cast counts, in ordinal order. -/
def groupEntries : List Usize → List (Nat × Usize)
  | [] => []
  | count :: tail =>
    let shifted := (groupEntries tail).map fun (i, c) => (i + 1, c)
    if count = 0#usize then shifted else (0, count) :: shifted

theorem groupEntries_counts (counts : List Usize) :
    (groupEntries counts).map Prod.snd = positiveCounts counts := by
  induction counts with
  | nil => rfl
  | cons count tail ih =>
    have hmap : (List.map (fun (i, c) => (i + 1, c)) (groupEntries tail)).map Prod.snd =
        (groupEntries tail).map Prod.snd := by rw [List.map_map]; rfl
    unfold groupEntries
    by_cases h : count = 0#usize
    · rw [if_pos h, hmap, ih]
      simp only [positiveCounts, List.filter_cons, h, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, if_false]
    · rw [if_neg h, List.map_cons, hmap, ih]
      simp only [positiveCounts, List.filter_cons, decide_not,
        decide_eq_false_iff_not.mpr h, Bool.not_false, if_true]

private theorem groupCode_step (count : Usize) (counts : List Usize) (i : Nat) :
    groupCode (count :: counts) (i + 1) =
      if counts[i]?.getD 0#usize = 0#usize then 0
      else groupCode counts i + if count = 0#usize then 0 else 1 := by
  unfold groupCode
  simp only [List.getElem?_cons_succ, List.take_succ_cons]
  by_cases hc : counts[i]?.getD 0#usize = 0#usize
  · simp only [if_pos hc]
  · by_cases h : count = 0#usize
    · simp only [if_neg hc, if_pos h, Nat.add_zero]
      unfold positiveCounts
      simp only [List.filter_cons, h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
    · simp only [if_neg hc, if_neg h]
      unfold positiveCounts
      simp only [List.filter_cons, decide_not, decide_eq_false_iff_not.mpr h, Bool.not_false,
        if_true, List.length_cons]

/-- Reading a group entry recovers exactly an ordinal with that one-based
group code and its nonzero count. -/
theorem groupEntries_get (counts : List Usize) (g i : Nat) (c : Usize) :
    (groupEntries counts)[g]? = some (i, c) ↔
      counts[i]? = some c ∧ c ≠ 0#usize ∧ groupCode counts i = g + 1 := by
  induction counts generalizing g i with
  | nil => simp [groupEntries]
  | cons head tail ih =>
    cases i with
    | zero =>
      by_cases h : head = 0#usize
      · simp only [groupEntries, if_pos h, List.getElem?_map, List.getElem?_cons_zero]
        constructor
        · intro hm
          obtain ⟨⟨ord, count⟩, _, he⟩ := Option.map_eq_some_iff.mp hm
          have := congrArg Prod.fst he
          change ord + 1 = 0 at this
          omega
        · rintro ⟨hc, hz, _⟩
          exact (hz ((Option.some.inj hc).symm.trans h)).elim
      · cases g with
        | zero =>
          simp only [groupEntries, if_neg h, List.getElem?_cons_zero, Option.some.injEq,
            Prod.ext_iff, true_and]
          constructor
          · rintro rfl
            exact ⟨rfl, h, by simp [groupCode, h, positiveCounts]⟩
          · exact fun hh => hh.1
        | succ g =>
          simp only [groupEntries, if_neg h, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_cons_zero]
          constructor
          · intro hm
            obtain ⟨⟨ord, count⟩, _, he⟩ := Option.map_eq_some_iff.mp hm
            have := congrArg Prod.fst he
            change ord + 1 = 0 at this
            omega
          · rintro ⟨hc, _, he⟩
            simp only [groupCode, List.getElem?_cons_zero, Option.getD_some, if_neg h,
              List.take_zero, positiveCounts, List.filter_nil, List.length_nil] at he
            omega
    | succ i =>
      by_cases h : head = 0#usize
      · simp only [groupEntries, if_pos h, List.getElem?_map, List.getElem?_cons_succ, groupCode_step]
        have he :
            (Option.map (fun (ord, count) => (ord + 1, count)) (groupEntries tail)[g]?) = some (i + 1, c) ↔
              (groupEntries tail)[g]? = some (i, c) := by
          constructor
          · intro hh
            obtain ⟨⟨j, d⟩, hget, he⟩ := Option.map_eq_some_iff.mp hh
            have hj : j = i := Nat.succ.inj (congrArg Prod.fst he)
            have hd : d = c := congrArg Prod.snd he
            rwa [hj, hd] at hget
          · intro he
            rw [he]
            rfl
        rw [he, ih]
        constructor <;> rintro ⟨hc, hz, he⟩
        · exact ⟨hc, hz, by rw [hc]; simp only [Option.getD_some, if_neg hz, Nat.add_zero, he]⟩
        · exact ⟨hc, hz, by rw [hc] at he; simpa only [Option.getD_some, if_neg hz, if_pos h, Nat.add_zero] using he⟩
      · cases g with
        | zero =>
          simp only [groupEntries, if_neg h, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, groupCode_step]
          constructor
          · intro he
            have := congrArg Prod.fst he
            change 0 = i + 1 at this
            omega
          · rintro ⟨hc, hz, he⟩
            rw [hc] at he
            simp only [Option.getD_some, if_neg hz] at he
            have hcd : groupCode tail i ≠ 0 := by
              unfold groupCode
              rw [hc]
              simp [hz]
            omega
        | succ g =>
          simp only [groupEntries, if_neg h, List.getElem?_map, List.getElem?_cons_succ, groupCode_step]
          have he :
              (Option.map (fun (ord, count) => (ord + 1, count)) (groupEntries tail)[g]?) = some (i + 1, c) ↔
                (groupEntries tail)[g]? = some (i, c) := by
            constructor
            · intro hh
              obtain ⟨⟨j, d⟩, hget, he⟩ := Option.map_eq_some_iff.mp hh
              have hj : j = i := Nat.succ.inj (congrArg Prod.fst he)
              have hd : d = c := congrArg Prod.snd he
              rwa [hj, hd] at hget
            · intro he
              rw [he]
              rfl
          rw [he, ih]
          constructor <;> rintro ⟨hc, hz, he⟩
          · exact ⟨hc, hz, by rw [hc]; simp only [Option.getD_some, if_neg hz, he]⟩
          · refine ⟨hc, hz, ?_⟩
            rw [hc] at he
            simp only [Option.getD_some, if_neg hz] at he
            omega


theorem groupEntries_append_one (counts : List Usize) (count : Usize) :
    groupEntries (counts ++ [count]) = groupEntries counts ++
      (if count = 0#usize then [] else [(counts.length, count)]) := by
  induction counts with
  | nil => simp [groupEntries]
  | cons x xs ih =>
    simp only [List.cons_append, groupEntries, ih, List.map_append, List.length_cons]
    by_cases hx : x = 0#usize <;> by_cases hc : count = 0#usize <;>
      simp [hx, hc, Nat.add_comm]

end JoblightCompactRowQ46_optimized
