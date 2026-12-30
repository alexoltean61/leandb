import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Scatter
import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Matched
import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Execution

open Aeneas Aeneas.Std WP Result
open joblight_optimized_compact_q46 optimized.q46 optimized.join

namespace JoblightCompactRowQ46_optimized

def GroupIdsFor (counts : alloc.vec.Vec Usize) (ids : alloc.vec.Vec Usize) : Prop :=
  ids.val.length = counts.val.length ∧
  ∀ i < counts.val.length, ids.val[i]?.map (UScalar.val (ty := .Usize)) = some (groupCode counts.val i)

private theorem groupCode_bound (counts : List Usize) (i : Nat) :
    groupCode counts i ≤ counts.length := by
  by_cases hi : i < counts.length
  · unfold groupCode
    split
    · exact Nat.zero_le _
    · have h : (positiveCounts (counts.take i)).length ≤ i :=
        Nat.le_trans (List.length_filter_le _ _) (by simp)
      omega
  · rw [groupCode, List.getElem?_eq_none (by omega)]
    exact Nat.zero_le _

private def groupOrdinalOf (counts : alloc.vec.Vec Usize) (ord : Usize) : Option Usize :=
  if groupCode counts.val ord.val = 0 then none
  else some (UScalar.ofNatCore (groupCode counts.val ord.val - 1) (by
    have h := groupCode_bound counts.val ord.val
    have hb : counts.val.length ≤ (2 : Nat)^UScalarTy.numBits .Usize - 1 := by
      have hmax : Usize.max = (2 : Nat)^UScalarTy.numBits .Usize - 1 := by
        rw [← UScalar.max_USize_eq, UScalar.max]
      exact Nat.le_trans counts.property (le_of_eq hmax)
    have hp : 0 < (2 : Nat)^UScalarTy.numBits .Usize := Nat.pow_pos (by decide)
    omega))

def groupClass (counts : alloc.vec.Vec Usize) (row : Usize × I32) : Option (Usize × I32) :=
  (groupOrdinalOf counts row.1).map fun g => (g, row.2)

theorem indexedCode_spec (counts ids : alloc.vec.Vec Usize) (hids : GroupIdsFor counts ids)
    (row : Usize × I32) (hrow : row.1.val < counts.val.length) :
    indexedCode ids row ⦃ code => ScatterCode row.2 (groupClass counts row) code ⦄ := by
  have hi : row.1.val < ids.val.length := hids.1 ▸ hrow
  unfold indexedCode
  rw [alloc.vec.Vec.index_slice_index]
  apply spec_mono (alloc.vec.Vec.index_usize_spec ids row.1 hi)
  intro code hc
  have hcv := hids.2 row.1.val hrow
  rw [List.getElem?_eq_getElem hi, ← hc] at hcv
  have he := Option.some.inj hcv
  unfold groupClass groupOrdinalOf
  split
  · apply UScalar.eq_of_val_eq
    exact he.trans ‹groupCode counts.val row.1.val = 0›
  · next hne =>
    change code.val = (UScalar.ofNatCore _ _ : Usize).val + 1 ∧ row.2 = row.2
    rw [UScalar.ofNatCore_val_eq, he]
    exact ⟨by omega, rfl⟩

theorem groupClass_some (counts : alloc.vec.Vec Usize) (row : Usize × I32)
    (g : Usize) (value : I32) (h : groupClass counts row = some (g, value)) :
    groupCode counts.val row.1.val = g.val + 1 ∧ value = row.2 := by
  unfold groupClass groupOrdinalOf at h
  split at h
  · cases h
  · next hn =>
    have hh : ((UScalar.ofNatCore _ _ : Usize), row.2) = (g, value) := Option.some.inj h
    have hg := congrArg (fun p : Usize × I32 => p.1.val) hh
    change (UScalar.ofNatCore _ _ : Usize).val = g.val at hg
    rw [UScalar.ofNatCore_val_eq] at hg
    exact ⟨by omega, (congrArg Prod.snd hh).symm⟩

theorem groupClass_at (counts : alloc.vec.Vec Usize) (row : Usize × I32)
    (g : Nat) (h : groupCode counts.val row.1.val = g + 1) :
    ∃ ord : Usize, ord.val = g ∧ groupClass counts row = some (ord, row.2) := by
  unfold groupClass groupOrdinalOf
  split
  · omega
  · refine ⟨_, ?_, rfl⟩
    rw [UScalar.ofNatCore_val_eq, h]
    omega

theorem groupClass_bound (counts : alloc.vec.Vec Usize) (row : Usize × I32)
    (hi : row.1.val < counts.val.length) (g : Usize) (value : I32)
    (h : groupClass counts row = some (g, value)) :
    g.val < (groupEntries counts.val).length := by
  obtain ⟨hcode, _⟩ := groupClass_some counts row g value h
  have hc : counts.val[row.1.val] ≠ 0#usize := by
    intro hz
    unfold groupCode at hcode
    rw [List.getElem?_eq_getElem hi, hz] at hcode
    have he : (0 : Nat) = g.val + 1 := hcode
    omega
  have hget := (groupEntries_get counts.val g.val row.1.val counts.val[row.1.val]).mpr
    ⟨List.getElem?_eq_getElem hi, hc, hcode⟩
  exact (List.getElem?_eq_some_iff.mp hget).choose

/-- A group slice uses the rows with its associated seed ordinal, preserving
their input order and every duplicate payload. -/
theorem bucketValues_of_entry (counts : alloc.vec.Vec Usize) (rows : List (Usize × I32))
    (hords : ∀ row ∈ rows, row.1.val < counts.val.length)
    (g ord : Nat) (count : Usize) (hentry : (groupEntries counts.val)[g]? = some (ord, count)) :
    bucketValues (groupClass counts) rows g =
      rows.filterMap (fun row => if row.1.val = ord then some row.2 else none) := by
  unfold bucketValues
  apply List.filterMap_congr
  intro row hr
  obtain ⟨hget, hn, hcode⟩ := (groupEntries_get counts.val g ord count).mp hentry
  by_cases he : row.1.val = ord
  · obtain ⟨group, hgv, hg⟩ := groupClass_at counts row g (he.symm ▸ hcode)
    simp [he, hg, hgv]
  · rw [if_neg he]
    cases hk : groupClass counts row with
    | none => rfl
    | some p =>
      obtain ⟨group, value⟩ := p
      obtain ⟨hcode', _⟩ := groupClass_some counts row group value hk
      change (if group.val = g then some value else none) = none
      have hh : group.val ≠ g := by
        intro hg
        rw [hg] at hcode'
        have hi := hords row hr
        have hnonzero : counts.val[row.1.val] ≠ 0#usize := by
          intro hz
          unfold groupCode at hcode'
          rw [List.getElem?_eq_getElem hi, hz] at hcode'
          have he' : (0 : Nat) = g + 1 := hcode'
          omega
        have hother := (groupEntries_get counts.val g row.1.val counts.val[row.1.val]).mpr
          ⟨List.getElem?_eq_getElem hi, hnonzero, hcode'⟩
        exact he (congrArg Prod.fst (Option.some.inj (hother.symm.trans hentry)))
      rw [if_neg hh]


def OffsetsFor (lengths : List Usize) (offsets : alloc.vec.Vec Usize) : Prop :=
  offsets.val.length = lengths.length + 1 ∧
  ∀ i ≤ lengths.length, offsets.val[i]?.map (UScalar.val (ty := .Usize)) = some (prefixSum lengths i)

def ColumnFor (n : Nat) (group : Nat → List I32) (col : GroupColumn) : Prop :=
  col.offsets.val.length = n + 1 ∧ ∀ g < n,
    (col.offsets.val[g + 1]?.getD 0#usize).val ≤ col.values.val.length ∧ groupValues col g = group g

private theorem offset_value (lengths : List Usize) (offsets : alloc.vec.Vec Usize)
    (ho : OffsetsFor lengths offsets) (i : Nat) (hi : i ≤ lengths.length) :
    (offsets.val[i]?.getD 0#usize).val = prefixSum lengths i := by
  have h := ho.2 i hi
  cases he : offsets.val[i]? with
  | none => rw [he] at h; cases h
  | some x => rw [he] at h; exact Option.some.inj h

theorem scatterLayout_of_counts (classify : α → Option (Usize × I32)) (rows : List α)
    (lengths : List Usize) (size : Nat)
    (hcounts : ∀ g (hg : g < lengths.length),
      lengths[g].val = (bucketValues classify rows g).length)
    (hsize : (lengths.map (UScalar.val (ty := .Usize))).sum ≤ size) :
    ScatterLayout classify rows lengths.length (prefixSum lengths) size := by
  constructor
  · intro g hg
    rw [← hcounts g hg, ← prefixSum_succ lengths g hg]
    exact Nat.le_trans (prefixSum_le lengths (g + 1)) hsize
  · intro g hg h hh hgh
    rw [← hcounts g hg, ← prefixSum_succ lengths g hg]
    exact prefixSum_mono lengths hgh

theorem initialScatterAt (classify : α → Option (Usize × I32))
    (lengths : List Usize) (offsets positions : alloc.vec.Vec Usize)
    (values : alloc.vec.Vec I32) (size : Nat)
    (ho : OffsetsFor lengths offsets) (hp : positions.val = offsets.val.take lengths.length)
    (hv : values.val.length = size) :
    ScatterAt classify [] lengths.length (prefixSum lengths) size positions values := by
  refine ⟨by rw [hp, List.length_take, ho.1, Nat.min_eq_left (by omega)], hv, ?_, ?_⟩
  · intro g hg
    rw [hp, List.getElem?_take, if_pos hg]
    exact ho.2 g (Nat.le_of_lt hg)
  · intro g hg i hi
    cases hi

theorem column_for_scattered (classify : α → Option (Usize × I32)) (rows : List α)
    (lengths : List Usize) (offsets : alloc.vec.Vec Usize) (values : alloc.vec.Vec I32)
    (ho : OffsetsFor lengths offsets)
    (hcounts : ∀ g (hg : g < lengths.length),
      lengths[g].val = (bucketValues classify rows g).length)
    (hsize : (lengths.map (UScalar.val (ty := .Usize))).sum ≤ values.val.length)
    (hscatter : Scattered classify rows lengths.length (prefixSum lengths) values.val.length values) :
    ColumnFor lengths.length (bucketValues classify rows) ⟨offsets, values⟩ := by
  refine ⟨ho.1, ?_⟩
  intro g hg
  have hlo := offset_value lengths offsets ho g (by omega)
  have hhi := offset_value lengths offsets ho (g + 1) hg
  have hdiff : (offsets.val[g + 1]?.getD 0#usize).val - (offsets.val[g]?.getD 0#usize).val =
      (bucketValues classify rows g).length := by
    rw [hhi, hlo, prefixSum_succ lengths g hg, hcounts g hg]
    omega
  refine ⟨by rw [hhi]; exact Nat.le_trans (prefixSum_le lengths _) hsize, ?_⟩
  change ((List.range' (offsets.val[g]?.getD 0#usize).val
    ((offsets.val[g + 1]?.getD 0#usize).val - (offsets.val[g]?.getD 0#usize).val)).map
      (fun i => values.val[i]?.getD 0#i32)) = _
  rw [hlo, hhi] at hdiff
  rw [hlo, hhi, hdiff]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_map, List.getElem_range', Nat.one_mul, hscatter.2 g hg i hj,
      List.getElem?_eq_getElem hj]
    rfl

private theorem positiveCounts_sum (counts : List Usize) :
    ((positiveCounts counts).map (UScalar.val (ty := .Usize))).sum =
      (counts.map (UScalar.val (ty := .Usize))).sum := by
  induction counts with
  | nil => rfl
  | cons count tail ih =>
    unfold positiveCounts at ih ⊢
    by_cases h : count = 0#usize
    · have hn : ¬ (decide (count ≠ 0#usize) = true) := fun he => (of_decide_eq_true he) h
      rw [List.filter_cons, if_neg hn, List.map_cons, List.sum_cons, ih, h]
      exact (Nat.zero_add _).symm
    · have he : decide (count ≠ 0#usize) = true := decide_eq_true h
      rw [List.filter_cons, if_pos he, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]

private theorem filterMap_count (rows : List (Usize × I32)) (ord : Nat) :
    (rows.filterMap (fun row => if row.1.val = ord then some row.2 else none)).length =
      rows.countP (fun row => decide (row.1.val = ord)) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    by_cases he : row.1.val = ord
    · simp [he, ih, Nat.add_comm]
    · simp [he, ih]

theorem cast_bucket_length (counts : alloc.vec.Vec Usize) (rows : List (Usize × I32))
    (h : RowCounts counts.val.length rows counts) :
    ∀ g (hg : g < (positiveCounts counts.val).length),
      (positiveCounts counts.val)[g].val = (bucketValues (groupClass counts) rows g).length := by
  intro g hg
  have he := groupEntries_counts counts.val
  have hlen : (groupEntries counts.val).length = (positiveCounts counts.val).length := by
    simpa only [List.length_map] using congrArg List.length he
  have hh : g < (groupEntries counts.val).length := by omega
  let entry := (groupEntries counts.val)[g]
  have hentry : (groupEntries counts.val)[g]? = some entry := List.getElem?_eq_getElem hh
  have hm := (groupEntries_get counts.val g entry.1 entry.2).mp hentry
  have hb := (List.getElem?_eq_some_iff.mp hm.1).choose
  have hval : (positiveCounts counts.val)[g] = entry.2 := by
    have hz := congrArg (fun xs : List Usize => xs[g]?) he
    rw [List.getElem?_map, hentry, List.getElem?_eq_getElem hg] at hz
    exact (Option.some.inj hz).symm
  rw [hval, bucketValues_of_entry counts rows h.ordinal_bound g entry.1 entry.2 hentry, filterMap_count]
  have hc := h.count_eq entry.1 hb
  rw [hm.1] at hc
  exact Option.some.inj hc

/-- Cast grouping compacts the surviving ordinals, then scatters the cast
payloads into the corresponding slices. -/
theorem group_cast_spec (rows : alloc.vec.Vec (Usize × I32)) (counts ids : alloc.vec.Vec Usize)
    (hids : ids.val.length = counts.val.length) (hlen : counts.val.length < Usize.max)
    (hcounts : RowCounts counts.val.length rows.val counts) :
    group_cast rows counts ids ⦃ col ids' =>
      GroupIdsFor counts ids' ∧
      ColumnFor (groupEntries counts.val).length (bucketValues (groupClass counts) rows.val) col ⦄ := by
  unfold group_cast
  apply spec_bind (group_codes_spec counts ids hids)
  rintro ⟨ids', lengths⟩ h
  change ids'.val.length = counts.val.length ∧ lengths.val = positiveCounts counts.val ∧ _ at h
  obtain ⟨hid, hlen', hcodes⟩ := h
  have hids' : GroupIdsFor counts ids' := ⟨hid, hcodes⟩
  have hgroups : lengths.val.length = (groupEntries counts.val).length := by
    rw [hlen', ← groupEntries_counts, List.length_map]
  have hl : lengths.val.length < Usize.max := by
    rw [hlen']
    exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) hlen
  have hs : (lengths.val.map (UScalar.val (ty := .Usize))).sum = rows.val.length := by
    rw [hlen', positiveCounts_sum, hcounts.sum_eq]
  apply spec_bind (prefix_offsets_spec lengths hl (hs ▸ rows.property))
  intro offsets ho
  have hoff : OffsetsFor lengths.val offsets := ho
  have hpos : lengths.val.length ≤ offsets.val.length := by rw [hoff.1]; omega
  apply spec_bind (initial_positions_spec offsets (alloc.vec.Vec.len lengths) hpos)
  intro positions hp
  apply spec_bind (initial_values_spec (alloc.vec.Vec.len rows))
  intro values hv
  have hv' : values.val.length = rows.val.length := by simp [hv]
  have hinit := initialScatterAt (groupClass counts) lengths.val offsets positions values rows.val.length hoff hp hv'
  have hcountLength : ∀ g (hg : g < lengths.val.length),
      lengths.val[g].val = (bucketValues (groupClass counts) rows.val g).length := by
    intro g hg
    have hh : g < (positiveCounts counts.val).length := hlen' ▸ hg
    have he : lengths.val[g] = (positiveCounts counts.val)[g] := List.getElem_of_eq hlen' hg
    rw [he]
    exact cast_bucket_length counts rows.val hcounts g hh
  have hlayout := scatterLayout_of_counts (groupClass counts) rows.val lengths.val rows.val.length hcountLength (Nat.le_of_eq hs)
  apply spec_bind (scatter_cast_spec rows ids' (groupClass counts) lengths.val.length
    (prefixSum lengths.val) rows.val.length positions values hlayout
    (fun row hr => indexedCode_spec counts ids' hids' row (hcounts.ordinal_bound row hr))
    (fun row hr g value he => hgroups ▸ groupClass_bound counts row (hcounts.ordinal_bound row hr) g value he)
    (by
      intro row hr hnone
      have hb := hcounts.ordinal_bound row hr
      have hp : 0 < rows.val.countP (fun p => decide (p.1.val = row.1.val)) :=
        List.countP_pos_iff.mpr ⟨row, hr, by simp⟩
      have hh := hcounts.count_eq row.1.val hb
      rw [List.getElem?_eq_getElem hb] at hh
      have hz : counts.val[row.1.val] ≠ 0#usize := by
        intro he
        rw [he] at hh
        have hh' : 0 = rows.val.countP (fun p => decide (p.1.val = row.1.val)) := Option.some.inj hh
        omega
      unfold groupClass groupOrdinalOf at hnone
      split at hnone
      · next he =>
        unfold groupCode at he
        rw [List.getElem?_eq_getElem hb] at he
        simp [hz] at he
      · cases hnone)
    hinit)
  intro out hout
  apply (spec_ok _).mpr
  change GroupIdsFor counts ids' ∧ ColumnFor (groupEntries counts.val).length
    (bucketValues (groupClass counts) rows.val) ⟨offsets, out⟩
  refine ⟨hids', ?_⟩
  rw [← hgroups]
  have hs' : (lengths.val.map (UScalar.val (ty := .Usize))).sum ≤ out.val.length :=
    Nat.le_of_eq (hs.trans hout.1.symm)
  exact column_for_scattered _ _ _ _ _ hoff hcountLength hs' (hout.1 ▸ hout)


private def projectedCounts (castCounts : List Usize) (counts : List Usize) : List Usize :=
  (groupEntries castCounts).map fun entry => counts[entry.1]?.getD 0#usize

private theorem projectedCounts_sum_le (castCounts counts : List Usize) :
    ((projectedCounts castCounts counts).map (UScalar.val (ty := .Usize))).sum ≤
      (counts.map (UScalar.val (ty := .Usize))).sum := by
  induction castCounts generalizing counts with
  | nil => exact Nat.zero_le _
  | cons c tail ih =>
    cases counts with
    | nil =>
      unfold projectedCounts
      simp [List.map_const']
    | cons x xs =>
      have hm :
          (List.map (fun (i, c) => (i + 1, c)) (groupEntries tail)).map
            (fun entry => (x :: xs)[entry.1]?.getD 0#usize) = projectedCounts tail xs := by
        rw [List.map_map]
        rfl
      unfold projectedCounts
      unfold groupEntries
      by_cases hc : c = 0#usize
      · rw [if_pos hc, hm]
        have h := ih xs
        simp only [List.map_cons, List.sum_cons]
        omega
      · rw [if_neg hc, List.map_cons, hm]
        exact Nat.add_le_add_left (ih xs) x.val

private theorem matched_counts_spec (matched : MatchedRows) (castCounts ids : alloc.vec.Vec Usize)
    (hids : GroupIdsFor castCounts ids) (hm : MatchedAt castCounts.val.length matched) :
    group_matched_loop0 ⟨0#usize, alloc.vec.Vec.len ids⟩ matched ids (alloc.vec.Vec.new Usize)
      ⦃ matched' counts => matched' = matched ∧
        counts.val = projectedCounts castCounts.val matched.counts.val ⦄ := by
  unfold group_matched_loop0
  apply loop.spec_decr_nat
    (measure := fun (it, _) => it.end.val - it.start.val)
    (inv := fun (it, counts) => it.end.val = castCounts.val.length ∧ it.start.val ≤ it.end.val ∧
      counts.val = projectedCounts (castCounts.val.take it.start.val) matched.counts.val)
  · rintro ⟨it, counts⟩ ⟨he, hstart, hs⟩
    unfold group_matched_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
      rintro ⟨opt, next⟩ h
      change opt = some it.start ∧ next.start.val = it.start.val + 1 ∧ next.end = it.end at h
      rcases h with ⟨hopt, hnext, hnextEnd⟩
      simp only [hopt, alloc.vec.Vec.index_slice_index]
      have hi : it.start.val < castCounts.val.length := he ▸ hlt
      have hi' : it.start.val < ids.val.length := hids.1 ▸ hi
      have him : it.start.val < matched.counts.val.length := hm.counts_length ▸ hi
      apply spec_bind (alloc.vec.Vec.index_usize_spec ids it.start hi')
      intro code hc
      have hh := hids.2 it.start.val hi
      rw [List.getElem?_eq_getElem hi', ← hc] at hh
      have hcv := Option.some.inj hh
      have hstep : castCounts.val.take next.start.val =
          castCounts.val.take it.start.val ++ [castCounts.val[it.start.val]] := by
        rw [hnext, List.take_succ_eq_append_getElem hi]
      have hlen : (castCounts.val.take it.start.val).length = it.start.val := by
        rw [List.length_take, Nat.min_eq_left (by omega)]
      have hnextLe : next.start.val ≤ next.end.val := by rw [hnextEnd, hnext]; omega
      have hdec : next.end.val - next.start.val < it.end.val - it.start.val := by rw [hnextEnd, hnext]; omega
      have hnextLen := hnextEnd ▸ he
      simp only [bne_iff_ne]
      split
      · next hn =>
        have hcn : castCounts.val[it.start.val] ≠ 0#usize := by
          intro hz
          apply hn
          apply UScalar.eq_of_val_eq
          rw [hcv, groupCode, List.getElem?_eq_getElem hi, hz]
          rfl
        apply spec_bind (alloc.vec.Vec.index_usize_spec matched.counts it.start him)
        intro count hcount
        have hcap : counts.val.length < Usize.max := by
          have hle : counts.val.length ≤ it.start.val := by
            rw [hs, projectedCounts, List.length_map, ← List.length_map (f := Prod.snd), groupEntries_counts]
            exact Nat.le_trans (List.length_filter_le _ _) (by simp)
          have := castCounts.property
          omega
        apply spec_bind (alloc.vec.Vec.push_spec counts count hcap)
        intro counts' hc'
        apply (spec_ok _).mpr
        refine ⟨⟨hnextLen, hnextLe, ?_⟩, hdec⟩
        rw [hstep, projectedCounts, groupEntries_append_one, if_neg hcn, List.map_append,
          List.map_cons, List.map_nil, hlen, List.getElem?_eq_getElem him, hc', ← hcount, hs]
        rfl
      · next hn =>
        have hz : castCounts.val[it.start.val] = 0#usize := by
          by_contra h
          apply hn
          unfold groupCode at hcv
          rw [List.getElem?_eq_getElem hi] at hcv
          change code.val = (if castCounts.val[it.start.val] = 0#usize then _ else _) at hcv
          rw [if_neg h] at hcv
          intro hz
          have hzero : code.val = 0 := by rw [hz]; rfl
          omega
        apply (spec_ok _).mpr
        refine ⟨⟨hnextLen, hnextLe, ?_⟩, hdec⟩
        rw [hstep, projectedCounts, groupEntries_append_one, if_pos hz, List.append_nil, hs]
        rfl
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
      rintro ⟨opt, next⟩ h
      change opt = none ∧ next = it at h
      simp only [h.1]
      apply (spec_ok _).mpr
      have hn : it.start.val = castCounts.val.length := by omega
      rw [hn, List.take_length] at hs
      exact ⟨rfl, hs⟩
  · exact ⟨hids.1, Nat.zero_le _, rfl⟩

/-- Title and movie-info grouping retains exactly the payloads assigned to
the surviving cast groups. -/
theorem group_matched_spec (matched : MatchedRows) (castCounts ids : alloc.vec.Vec Usize)
    (hids : GroupIdsFor castCounts ids) (hm : MatchedAt castCounts.val.length matched)
    (hlen : castCounts.val.length < Usize.max) :
    group_matched matched ids ⦃ col =>
      ColumnFor (groupEntries castCounts.val).length
        (bucketValues (groupClass castCounts) matched.rows.val) col ⦄ := by
  unfold group_matched
  apply spec_bind (matched_counts_spec matched castCounts ids hids hm)
  rintro ⟨orig, lengths⟩ h
  change orig = matched ∧ lengths.val = projectedCounts castCounts.val matched.counts.val at h
  obtain ⟨hOrig, hl⟩ := h
  have hgroups : lengths.val.length = (groupEntries castCounts.val).length := by
    simp only [hl, projectedCounts, List.length_map]
  have hlen' : lengths.val.length < Usize.max := by
    rw [hgroups, ← List.length_map (f := Prod.snd), groupEntries_counts]
    exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) hlen
  have hr : RowCounts castCounts.val.length matched.rows.val matched.counts :=
    ⟨hm.counts_length, hm.ordinal_bound, hm.count_eq⟩
  have hsum : (lengths.val.map (UScalar.val (ty := .Usize))).sum ≤ Usize.max := by
    rw [hl]
    exact Nat.le_trans (projectedCounts_sum_le _ _) (hr.sum_eq ▸ matched.rows.property)
  have hcountLength : ∀ g (hg : g < lengths.val.length),
      lengths.val[g].val = (bucketValues (groupClass castCounts) matched.rows.val g).length := by
    intro g hg
    have he : g < (groupEntries castCounts.val).length := by omega
    let entry := (groupEntries castCounts.val)[g]
    have hh : (groupEntries castCounts.val)[g]? = some entry := List.getElem?_eq_getElem he
    have hc := (groupEntries_get castCounts.val g entry.1 entry.2).mp hh
    have hb := (List.getElem?_eq_some_iff.mp hc.1).choose
    have hb' : entry.1 < matched.counts.val.length := by rw [hm.counts_length]; exact hb
    have hcount := hm.count_eq entry.1 hb
    have hproj : lengths.val[g]? = some (matched.counts.val[entry.1]?.getD 0#usize) := by
      rw [hl, projectedCounts, List.getElem?_map, hh]
      rfl
    rw [List.getElem?_eq_getElem hg, List.getElem?_eq_getElem hb'] at hproj
    rw [List.getElem?_eq_getElem hb'] at hcount
    rw [Option.some.inj hproj,
      bucketValues_of_entry castCounts matched.rows.val hm.ordinal_bound g entry.1 entry.2 hh, filterMap_count]
    exact Option.some.inj hcount
  apply spec_bind (prefix_offsets_spec lengths hlen' hsum)
  intro offsets hoff
  have ho : OffsetsFor lengths.val offsets := hoff
  have hpos : lengths.val.length ≤ offsets.val.length := by rw [ho.1]; omega
  have hpositions := initial_positions_spec offsets (alloc.vec.Vec.len lengths) hpos
  apply spec_bind hpositions
  intro positions hp
  simp only [alloc.vec.Vec.index_slice_index]
  have hidx : lengths.val.length < offsets.val.length := by rw [ho.1]; omega
  apply spec_bind (alloc.vec.Vec.index_usize_spec offsets (alloc.vec.Vec.len lengths) hidx)
  intro size hsize
  have hvsize : size.val = (lengths.val.map (UScalar.val (ty := .Usize))).sum := by
    change size = offsets.val[lengths.val.length] at hsize
    have hh := ho.2 lengths.val.length (Nat.le_refl _)
    rw [List.getElem?_eq_getElem hidx, ← hsize, prefixSum_final] at hh
    exact Option.some.inj hh
  apply spec_bind (initial_values_spec size)
  intro values hvals
  have hvals' : values.val.length = size.val := by simp [hvals]
  rw [hOrig]
  have hinit := initialScatterAt (groupClass castCounts) lengths.val offsets positions values size.val ho hp hvals'
  have hlayout := scatterLayout_of_counts (groupClass castCounts) matched.rows.val lengths.val size.val
    hcountLength (Nat.le_of_eq hvsize.symm)
  apply spec_bind (scatter_matched_spec matched.rows ids (groupClass castCounts) lengths.val.length
    (prefixSum lengths.val) size.val positions values hlayout
    (fun row herr => indexedCode_spec castCounts ids hids row (hm.ordinal_bound row herr))
    (fun row herr g v h => hgroups ▸ groupClass_bound castCounts row (hm.ordinal_bound row herr) g v h)
    hinit)
  intro out hout
  apply (spec_ok _).mpr
  rw [← hgroups]
  exact column_for_scattered _ _ _ _ _ ho hcountLength
    (Nat.le_of_eq (hvsize.symm.trans hout.1.symm)) (hout.1 ▸ hout)

end JoblightCompactRowQ46_optimized
