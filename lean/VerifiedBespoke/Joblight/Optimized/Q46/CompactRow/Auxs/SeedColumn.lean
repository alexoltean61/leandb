import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Columns
import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Scans

open Aeneas Aeneas.Std WP Result ControlFlow
open joblight_optimized_compact_q46 optimized.index optimized.join

namespace JoblightCompactRowQ46_optimized

def seedClass (index : KeyIndex) (castCounts : alloc.vec.Vec Usize) (row : I32 × I32) :
    Option (Usize × I32) :=
  (keyOrdinal index row.1).bind fun ord => groupClass castCounts (ord, row.2)

private theorem seed_code_spec (index : KeyIndex) (castCounts ids : alloc.vec.Vec Usize)
    (hrep : ValidIndex index) (hnodup : index.keys.val.Nodup)
    (hlen : castCounts.val.length = index.keys.val.length)
    (hids : GroupIdsFor castCounts ids) (row : I32 × I32) :
    group_code index ids row.1 ⦃ code => ScatterCode row.2 (seedClass index castCounts row) code ⦄ := by
  unfold group_code
  apply spec_bind (lookup_full index row.1 hrep hnodup)
  intro o ho
  cases o with
  | none =>
    exact (spec_ok _).mpr (by simp [seedClass, ← ho.1, ScatterCode])
  | some i =>
    have hi := (List.getElem?_eq_some_iff.mp (ho.2 i rfl)).choose
    simpa only [seedClass, ← ho.1, Option.bind_some, indexedCode] using
      indexedCode_spec castCounts ids hids (i, row.2) (hlen ▸ hi)

private theorem seedClass_bound (index : KeyIndex) (castCounts : alloc.vec.Vec Usize)
    (hlen : castCounts.val.length = index.keys.val.length) (row : I32 × I32)
    (g : Usize) (v : I32) (h : seedClass index castCounts row = some (g, v)) :
    g.val < (groupEntries castCounts.val).length := by
  unfold seedClass at h
  cases ho : keyOrdinal index row.1 with
  | none => simp [ho] at h
  | some i =>
    have hh : groupClass castCounts (i, row.2) = some (g, v) := by simpa only [ho, Option.bind_some] using h
    have hi : i.val < castCounts.val.length := by
      rw [hlen]
      unfold keyOrdinal at ho
      split at ho
      · next hm =>
        have hv := congrArg (UScalar.val (ty := .Usize)) (Option.some.inj ho)
        rw [UScalar.ofNatCore_val_eq] at hv
        rw [← hv]
        exact List.idxOf_lt_length_iff.mpr hm
      · cases ho
    exact groupClass_bound castCounts (i, row.2) hi g v hh

private theorem bump_mut (counts : alloc.vec.Vec Usize) (i : Usize) :
    bump counts i = (do
      let (old, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) counts i
      let new ← old + 1#usize
      ok (back new)) := by
  unfold bump
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index,
    alloc.vec.Vec.index_mut_usize]
  cases alloc.vec.Vec.index_usize counts i <;> simp

private theorem bump_mut_bind (counts : alloc.vec.Vec Usize) (i : Usize)
    (f : alloc.vec.Vec Usize → Result β) :
    (do let cs ← bump counts i; f cs) = (do
      let (old, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) counts i
      let new ← old + 1#usize
      f (back new)) := by
  rw [bump_mut, Aeneas.Std.bind_assoc_eq]
  apply congrArg (Bind.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) counts i))
  funext x
  rcases x with ⟨old, back⟩
  change (do let cs ← (do let new ← old + 1#usize; ok (back new)); f cs) =
    (do let new ← old + 1#usize; f (back new))
  simp only [Aeneas.Std.bind_assoc_eq, bind_tc_ok]

private theorem seed_counts_loop_spec (rows : alloc.vec.Vec (I32 × I32)) (index : KeyIndex)
    (castCounts ids : alloc.vec.Vec Usize) (groups : Usize) (counts : alloc.vec.Vec Usize)
    (hrep : ValidIndex index) (hnodup : index.keys.val.Nodup)
    (hlen : castCounts.val.length = index.keys.val.length)
    (hids : GroupIdsFor castCounts ids) (hg : groups.val = (groupEntries castCounts.val).length)
    (hinit : RowCounts groups.val [] counts) :
    count_rows_loop ⟨0#usize, alloc.vec.Vec.len rows⟩ rows index ids counts ⦃ counts' =>
      RowCounts groups.val (rows.val.filterMap (seedClass index castCounts)) counts' ⦄ := by
  unfold count_rows_loop
  apply loop.spec_decr_nat
    (measure := fun (it, _) => it.end.val - it.start.val)
    (inv := fun (it, counts) => it.end.val = rows.val.length ∧ it.start.val ≤ it.end.val ∧
      RowCounts groups.val ((rows.val.take it.start.val).filterMap (seedClass index castCounts)) counts)
  · rintro ⟨it, cs⟩ ⟨he, hstart, hcs⟩
    unfold count_rows_loop.body
    by_cases hlt : it.start.val < it.end.val
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
      rintro ⟨opt, next⟩ h
      change opt = some it.start ∧ next.start.val = it.start.val + 1 ∧ next.end = it.end at h
      rcases h with ⟨hopt, hnext, hnextEnd⟩
      simp only [hopt, alloc.vec.Vec.index_slice_index]
      have hi : it.start.val < rows.val.length := he ▸ hlt
      apply spec_bind (alloc.vec.Vec.index_usize_spec rows it.start hi)
      rintro ⟨key, payload⟩ hrow
      have hstep : rows.val.take next.start.val = rows.val.take it.start.val ++ [(key, payload)] := by
        rw [hnext, List.take_succ_eq_append_getElem hi, ← hrow]
      have hnextLen : next.end.val = rows.val.length := hnextEnd ▸ he
      have hnextLe : next.start.val ≤ next.end.val := by rw [hnextEnd, hnext]; omega
      have hdec : next.end.val - next.start.val < it.end.val - it.start.val := by rw [hnextEnd, hnext]; omega
      apply spec_bind (seed_code_spec index castCounts ids hrep hnodup hlen hids (key, payload))
      intro code hcode
      cases hx : seedClass index castCounts (key, payload) with
      | none =>
        have hz : code = 0#usize := by simpa only [hx, ScatterCode] using hcode
        simp only [hz, bne_self_eq_false, Bool.false_eq_true, if_false]
        apply (spec_ok _).mpr
        refine ⟨⟨hnextLen, hnextLe, ?_⟩, hdec⟩
        rw [hstep, List.filterMap_append, List.filterMap_cons_none hx, List.filterMap_nil, List.append_nil]
        exact hcs
      | some p =>
        obtain ⟨ord, value⟩ := p
        have hh : code.val = ord.val + 1 ∧ value = payload := by simpa only [hx, ScatterCode] using hcode
        have hn : code ≠ 0#usize := by
          intro hz
          have hcv : code.val = 0 := by rw [hz]; rfl
          omega
        simp only [bne_iff_ne, if_pos hn]
        have hsub : (1#usize).val ≤ code.val := by change 1 ≤ code.val; omega
        apply spec_bind (UScalar.sub_spec hsub)
        intro g hgv
        have hgv' : g = ord := UScalar.eq_of_val_eq (by
          have hv := hgv.1
          change g.val = code.val - 1 at hv
          omega)
        have hb : g.val < groups.val := by
          rw [hgv', hg]
          exact seedClass_bound index castCounts hlen (key, payload) ord value hx
        have hcap : ((rows.val.take it.start.val).filterMap (seedClass index castCounts)).length < Usize.max := by
          have hle := List.length_filterMap_le (seedClass index castCounts) (rows.val.take it.start.val)
          have ht := List.length_take (l := rows.val) (i := it.start.val)
          have := rows.property
          omega
        rw [← bump_mut_bind cs g (fun cs' => ok (cont (next, cs')))]
        apply spec_bind (bump_spec groups.val _ cs g value hcs hb hcap)
        intro cs' hc'
        apply (spec_ok _).mpr
        refine ⟨⟨hnextLen, hnextLe, ?_⟩, hdec⟩
        rw [hstep, List.filterMap_append, List.filterMap_cons_some hx, List.filterMap_nil, ← hgv']
        exact hc'
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
      rintro ⟨opt, next⟩ h
      change opt = none ∧ next = it at h
      simp only [h.1]
      apply (spec_ok _).mpr
      have he' : it.start.val = rows.val.length := by omega
      rw [he', List.take_length] at hcs
      exact hcs
  · exact ⟨rfl, Nat.zero_le _, hinit⟩

theorem seed_counts_spec (rows : alloc.vec.Vec (I32 × I32)) (index : KeyIndex)
    (castCounts ids : alloc.vec.Vec Usize) (groups : Usize)
    (hrep : ValidIndex index) (hnodup : index.keys.val.Nodup)
    (hlen : castCounts.val.length = index.keys.val.length)
    (hids : GroupIdsFor castCounts ids) (hg : groups.val = (groupEntries castCounts.val).length) :
    count_rows rows index ids groups ⦃ counts =>
      RowCounts groups.val (rows.val.filterMap (seedClass index castCounts)) counts ⦄ := by
  unfold count_rows
  apply spec_bind (filled_spec groups 0#usize)
  intro counts hc
  exact seed_counts_loop_spec rows index castCounts ids groups counts hrep hnodup hlen hids hg
    (RowCounts.empty _ _ hc)


private def seedScatterUpdate (rows : alloc.vec.Vec (I32 × I32)) (index : KeyIndex) (ids : alloc.vec.Vec Usize)
    (i : Usize) (s : alloc.vec.Vec I32 × alloc.vec.Vec Usize) :
    Result (alloc.vec.Vec I32 × alloc.vec.Vec Usize) := do
  let r ← scatterStep rows (fun row => group_code index ids row.1) Prod.snd true i (s.2, s.1)
  ok (r.2, r.1)

private theorem scatter_seed_body (rows : alloc.vec.Vec (I32 × I32)) (index : KeyIndex)
    (ids : alloc.vec.Vec Usize) (it : core.ops.range.Range Usize)
    (values : alloc.vec.Vec I32) (positions : alloc.vec.Vec Usize) :
    scatter_loop2.body rows index ids it values positions = (do
      let (opt, next) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
      match opt with
      | none => ok (.done values)
      | some i =>
        let r ← seedScatterUpdate rows index ids i (values, positions)
        ok (.cont (next, r))) := by
  unfold scatter_loop2.body
  apply congrArg (Bind.bind (core.iter.range.IteratorRange.next core.iter.range.StepUsize it))
  funext x
  rcases x with ⟨_ | i, next⟩
  · rfl
  · simp only [seedScatterUpdate, scatterStep, alloc.vec.Vec.index_slice_index, Aeneas.Std.bind_assoc_eq, bind_tc_ok]
    apply congrArg (Bind.bind (alloc.vec.Vec.index_usize rows i))
    funext row
    rcases row with ⟨key, payload⟩
    dsimp only
    apply congrArg (Bind.bind (group_code index ids key))
    funext code
    by_cases h : code = 0#usize
    · simp [h]
    · simp only [bne_iff_ne, if_pos h, Bool.true_and, beq_eq_false_iff_ne.mpr h,
        Bool.false_eq_true, if_false, Aeneas.Std.bind_assoc_eq, scatterWrite_bind]

private theorem scatter_seed_spec (rows : alloc.vec.Vec (I32 × I32)) (index : KeyIndex)
    (castCounts ids : alloc.vec.Vec Usize) (groups : Usize) (base : Nat → Nat) (size : Nat)
    (positions : alloc.vec.Vec Usize) (values : alloc.vec.Vec I32)
    (hrep : ValidIndex index) (hnodup : index.keys.val.Nodup)
    (hlen : castCounts.val.length = index.keys.val.length)
    (hids : GroupIdsFor castCounts ids) (hg : groups.val = (groupEntries castCounts.val).length)
    (hlayout : ScatterLayout (seedClass index castCounts) rows.val groups.val base size)
    (hinit : ScatterAt (seedClass index castCounts) [] groups.val base size positions values) :
    scatter_loop2 ⟨0#usize, alloc.vec.Vec.len rows⟩ rows index ids values positions
      ⦃ out => Scattered (seedClass index castCounts) rows.val groups.val base size out ⦄ := by
  unfold scatter_loop2
  simp only [scatter_seed_body]
  refine rangeFold_spec (seedScatterUpdate rows index ids) Prod.fst
    ⟨0#usize, alloc.vec.Vec.len rows⟩ (values, positions)
    (fun k s => ScatterAt (seedClass index castCounts) (rows.val.take k) groups.val base size s.2 s.1)
    (Scattered (seedClass index castCounts) rows.val groups.val base size)
    (Nat.zero_le _) hinit ?_ ?_
  · rintro i ⟨vs, ps⟩ hi hs
    unfold seedScatterUpdate
    apply spec_bind (scatterStep_spec rows (seedClass index castCounts)
      (fun row => group_code index ids row.1) Prod.snd true groups.val base size i (ps, vs)
      hi hlayout (fun row _ => seed_code_spec index castCounts ids hrep hnodup hlen hids row)
      (fun row _ g v he => hg ▸ seedClass_bound index castCounts hlen row g v he) (by simp) hs)
    intro st hst
    exact (spec_ok _).mpr hst
  · intro ⟨vs, ps⟩ h
    change ScatterAt (seedClass index castCounts) (rows.val.take rows.val.length) groups.val base size ps vs at h
    rw [List.take_length] at h
    exact ⟨h.values_length, h.values_eq⟩

private theorem bucket_length (classify : α → Option (Usize × I32)) (rows : List α) (g : Nat) :
    (bucketValues classify rows g).length =
      (rows.filterMap classify).countP (fun p => decide (p.1.val = g)) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    cases h : classify row with
    | none => simpa [bucketValues, h] using ih
    | some p =>
      obtain ⟨ord, payload⟩ := p
      by_cases he : ord.val = g <;> simp [bucketValues, h, he, Nat.add_comm] at ih ⊢ <;> exact ih

/-- Grouping the seed relation preserves the selected seed payloads in
each surviving cast group. -/
theorem group_seed_spec (rows : alloc.vec.Vec (I32 × I32)) (index : KeyIndex)
    (castCounts ids : alloc.vec.Vec Usize) (groups : Usize)
    (hrep : ValidIndex index) (hnodup : index.keys.val.Nodup)
    (hlen : castCounts.val.length = index.keys.val.length)
    (hids : GroupIdsFor castCounts ids) (hg : groups.val = (groupEntries castCounts.val).length)
    (hcap : castCounts.val.length < Usize.max) :
    group_column rows index ids groups ⦃ col =>
      ColumnFor groups.val (bucketValues (seedClass index castCounts) rows.val) col ⦄ := by
  unfold group_column
  apply spec_bind (seed_counts_spec rows index castCounts ids groups hrep hnodup hlen hids hg)
  intro lengths hlengths
  have hl : lengths.val.length < Usize.max := by
    rw [hlengths.length_eq, hg, ← List.length_map (f := Prod.snd), groupEntries_counts]
    exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) hcap
  have hs : (lengths.val.map (UScalar.val (ty := .Usize))).sum ≤ Usize.max := by
    rw [hlengths.sum_eq]
    exact Nat.le_trans (List.length_filterMap_le _ _) rows.property
  apply spec_bind (prefix_offsets_spec lengths hl hs)
  intro offsets ho
  have hoff : OffsetsFor lengths.val offsets := ho
  unfold scatter
  simp only [alloc.vec.Vec.index_slice_index, Aeneas.Std.bind_assoc_eq]
  have hidx : groups.val < offsets.val.length := by rw [hoff.1, hlengths.length_eq]; omega
  apply spec_bind (alloc.vec.Vec.index_usize_spec offsets groups hidx)
  intro size hsize
  have hvsize : size.val = (lengths.val.map (UScalar.val (ty := .Usize))).sum := by
    have hg' : groups.val = lengths.val.length := hlengths.length_eq.symm
    have hh := hoff.2 groups.val (Nat.le_of_eq hg')
    rw [List.getElem?_eq_getElem hidx, ← hsize] at hh
    rw [hg', prefixSum_final] at hh
    exact Option.some.inj hh
  apply spec_bind (initial_values_spec size)
  intro values hv
  have hp' : groups.val ≤ offsets.val.length := Nat.le_of_lt hidx
  apply spec_bind (initial_positions_spec offsets groups hp')
  intro positions hp
  have hv' : values.val.length = size.val := by simp [hv]
  have hp'' : positions.val = offsets.val.take lengths.val.length := by rw [hlengths.length_eq]; exact hp
  have hinit := initialScatterAt (seedClass index castCounts) lengths.val offsets positions values size.val hoff hp'' hv'
  have hcounts : ∀ g (hg : g < lengths.val.length),
      lengths.val[g].val = (bucketValues (seedClass index castCounts) rows.val g).length := by
    intro g hg'
    have hh := hlengths.count_eq g (hlengths.length_eq ▸ hg')
    rw [List.getElem?_eq_getElem hg'] at hh
    rw [bucket_length]
    exact Option.some.inj hh
  have hlayout := scatterLayout_of_counts (seedClass index castCounts) rows.val lengths.val size.val hcounts
    (Nat.le_of_eq hvsize.symm)
  apply spec_bind (scatter_seed_spec rows index castCounts ids groups (prefixSum lengths.val) size.val
    positions values hrep hnodup hlen hids hg (hlengths.length_eq ▸ hlayout) (hlengths.length_eq ▸ hinit))
  intro out hout
  apply (spec_ok _).mpr
  rw [← hlengths.length_eq]
  have hh : Scattered (seedClass index castCounts) rows.val lengths.val.length (prefixSum lengths.val)
      out.val.length out := hlengths.length_eq.symm ▸ (hout.1 ▸ hout)
  exact column_for_scattered _ _ _ _ _ hoff hcounts (Nat.le_of_eq (hvsize.symm.trans hout.1.symm)) hh

end JoblightCompactRowQ46_optimized
