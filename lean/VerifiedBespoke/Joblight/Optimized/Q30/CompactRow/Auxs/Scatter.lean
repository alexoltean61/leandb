import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Fallback
import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Offsets

open Aeneas Aeneas.Std
open joblight_optimized_compact_q30

namespace JoblightCompactRowQ30_optimized

theorem copy_offsets (offsets : alloc.vec.Vec Usize) (groups : Usize)
    (hgroups : groups.val ≤ offsets.val.length) :
    optimized.join.scatter_loop1 ⟨0#usize, groups⟩ offsets (alloc.vec.Vec.new Usize) ⦃ out =>
      out.val = offsets.val.take groups.val ⦄ := by
  have hmap : ∀ l : List Usize, l.flatMap (fun x => [x]) = l := by
    intro l
    induction l <;> simp_all
  have hcap : (alloc.vec.Vec.new Usize).val.length +
      ((rangeRows offsets (0#usize).val groups.val).flatMap (fun x => [x])).length ≤ Usize.max := by
    simp only [hmap, rangeRows_length offsets hgroups]
    scalar_tac
  have h := appendRange_spec (optimized.join.scatter_loop1.body offsets) offsets (fun x => [x])
    ⟨0#usize, groups⟩ (alloc.vec.Vec.new Usize) (by simp) hgroups hcap
    (by
      intro r out hr
      unfold optimized.join.scatter_loop1.body
      obtain ⟨⟨o, r'⟩, heq, ho, _⟩ :=
        WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec r hr)
      simp [heq, ho])
    (by
      intro r out hi hr hfit
      unfold optimized.join.scatter_loop1.body
      simp only [alloc.vec.Vec.index_slice_index]
      step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, hs, he⟩
      simp only [ho]
      step as ⟨x, hx⟩
      step as ⟨out', hout⟩
      exact ⟨r', out', rfl, hs, he, by simpa only [hx] using hout⟩)
  simpa [optimized.join.scatter_loop1, hmap, rangeRows, alloc.vec.Vec.new] using h

theorem offset_at (counts offsets : alloc.vec.Vec Usize) (h : GroupOffsets counts offsets)
    (i : Nat) (hi : i ≤ counts.val.length) :
    ∃ x : Usize, offsets.val[i]? = some x ∧ x.val = countPrefix counts i := by
  have hm := h.2 i hi
  cases ho : offsets.val[i]? with
  | none => simp [ho] at hm
  | some x => exact ⟨x, rfl, by simpa [ho] using hm⟩

theorem group_column_of_scatter {indexed : List (I32 × I32)}
    (rows : alloc.vec.Vec (I32 × I32)) (index : optimized.index.KeyIndex)
    (hindex : KeyMatches indexed index) (hcap : index.keys.val.length < Usize.max)
    (ids : alloc.vec.Vec Usize) (hids : GroupIds index.keys.val.length ids)
    (hscatter : ∀ counts offsets : alloc.vec.Vec Usize,
      ColumnCounts index.keys.val rows.val counts → GroupOffsets counts offsets →
      optimized.join.scatter rows index ids offsets index.keys.len ⦃ values =>
        GroupedCompanies index.keys.val rows.val ⟨offsets, values⟩ ⦄) :
    optimized.join.group_column rows index ids index.keys.len ⦃ col =>
      GroupedCompanies index.keys.val rows.val col ⦄ := by
  unfold optimized.join.group_column optimized.join.count_rows
  step with fallback_filled as ⟨zeros, hzeros⟩
  step with count_companies rows index hindex ids hids zeros hzeros as ⟨counts, hcounts⟩
  have hc : counts.val.length < Usize.max := hcounts.1 ▸ hcap
  have hsum : countPrefix counts counts.val.length ≤ Usize.max := by
    rw [columnCounts_prefix hcounts, hcounts.1, List.take_length]
    exact (grouped_length_le _ _ hindex.2.1).trans rows.len_ineq
  step with prefix_offsets_spec counts hc hsum as ⟨offsets, hoffsets⟩
  step with hscatter counts offsets hcounts hoffsets as ⟨values, hvalues⟩
  exact hvalues

private def payloads (key : I32) (rows : List (I32 × I32)) : List I32 :=
  (matchesKey key rows).map Prod.snd

private theorem payloads_append (key : I32) (rows : List (I32 × I32)) (row : I32 × I32) :
    payloads key (rows ++ [row]) = payloads key rows ++ (if row.1 = key then [row.2] else []) := by
  by_cases he : row.1 = key <;> simp [payloads, matchesKey, he]

private theorem payloads_length_le (key : I32) (rows : List (I32 × I32)) (n : Nat) :
    (payloads key (rows.take n)).length ≤ (payloads key rows).length := by
  have h := congrArg (fun rs => (payloads key rs).length) (List.take_append_drop n rows)
  simp only [payloads, matchesKey, List.filter_append, List.map_append, List.length_append] at h
  exact Nat.le.intro h

private def WrittenSegments (keys : List I32) (counts : alloc.vec.Vec Usize)
    (seen : List (I32 × I32)) (values : alloc.vec.Vec I32) : Prop :=
  values.val.length = countPrefix counts keys.length ∧
    ∀ (i : Nat) key, keys[i]? = some key → ∀ (j : Nat) value,
      (payloads key seen)[j]? = some value → values.val[countPrefix counts i + j]? = some value

private def ScatterState (keys : List I32) (counts : alloc.vec.Vec Usize)
    (seen : List (I32 × I32)) (values : alloc.vec.Vec I32) (positions : alloc.vec.Vec Usize) : Prop :=
  WrittenSegments keys counts seen values ∧ positions.val.length = keys.length ∧
    ∀ (i : Nat) key, keys[i]? = some key →
      (positions.val[i]?).map UScalar.val = some (countPrefix counts i + (payloads key seen).length)

private theorem endOf_group {keys : List I32} {counts : alloc.vec.Vec Usize}
    {rows : List (I32 × I32)} (hc : ColumnCounts keys rows counts)
    {i : Nat} {key : I32} (hk : keys[i]? = some key) :
    countPrefix counts (i + 1) = countPrefix counts i + (payloads key rows).length := by
  obtain ⟨n, hn, hnval⟩ := hc.2 i key hk
  obtain ⟨hi, hne⟩ := List.getElem?_eq_some_iff.mp hn
  rw [countPrefix_succ counts i hi, hne, hnval]
  simp [payloads]

private theorem scatter_skip {keys : List I32} {counts : alloc.vec.Vec Usize}
    {seen : List (I32 × I32)} {values : alloc.vec.Vec I32} {positions : alloc.vec.Vec Usize}
    {row : I32 × I32} (h : ScatterState keys counts seen values positions) (hm : row.1 ∉ keys) :
    ScatterState keys counts (seen ++ [row]) values positions := by
  have hskip : ∀ (i : Nat) key, keys[i]? = some key →
      payloads key (seen ++ [row]) = payloads key seen := by
    intro i k hk
    have hne : row.1 ≠ k := by
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hk
      intro heq
      exact hm (heq.symm ▸ he ▸ List.getElem_mem hi)
    simp [payloads_append, hne]
  refine ⟨⟨h.1.1, ?_⟩, h.2.1, ?_⟩
  · intro i k hk j value hv
    rw [hskip i k hk] at hv
    exact h.1.2 i k hk j value hv
  · intro i k hk
    rw [hskip i k hk]
    exact h.2.2 i k hk

private theorem scatter_write {keys : List I32} {counts : alloc.vec.Vec Usize}
    {seen rows : List (I32 × I32)} {values : alloc.vec.Vec I32} {positions : alloc.vec.Vec Usize}
    {row : I32 × I32} (g pos next : Usize) (hc : ColumnCounts keys rows counts)
    (hn : keys.Nodup) (h : ScatterState keys counts seen values positions)
    (hk : keys[g.val]? = some row.1) (hpos : pos.val = countPrefix counts g.val + (payloads row.1 seen).length)
    (hnext : next.val = pos.val + 1) (hfit : pos.val < values.val.length)
    (hroom : (payloads row.1 seen).length < (payloads row.1 rows).length)
    (hbound : ∀ key, (payloads key seen).length ≤ (payloads key rows).length) :
    ScatterState keys counts (seen ++ [row]) (values.set pos row.2) (positions.set g next) := by
  have hg := (List.getElem?_eq_some_iff.mp hk).1
  have hposfit : g.val < positions.val.length := h.2.1.symm ▸ hg
  have hself : payloads row.1 (seen ++ [row]) = payloads row.1 seen ++ [row.2] := by
    simp [payloads_append]
  have hother : ∀ (i : Nat) key, i ≠ g.val → keys[i]? = some key →
      payloads key (seen ++ [row]) = payloads key seen := by
    intro i key hi hkey
    have hne : row.1 ≠ key := by
      intro he
      have heq := (List.getElem?_eq_some_iff.mp hkey).2.trans
        (he.symm.trans (List.getElem?_eq_some_iff.mp hk).2.symm)
      exact hi ((hn.getElem_inj_iff).mp heq)
    simp [payloads_append, hne]
  refine ⟨⟨by simpa using h.1.1, ?_⟩, by simpa using h.2.1, ?_⟩
  · intro i key hkey j value hv
    simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set]
    by_cases he : i = g.val
    · subst i
      have heq : key = row.1 := Option.some.inj (hkey.symm.trans hk)
      subst key
      rw [hself] at hv
      by_cases hj : j < (payloads row.1 seen).length
      · have hneq : pos.val ≠ countPrefix counts g.val + j := by omega
        simp only [if_neg hneq]
        exact h.1.2 _ _ hk j value (by simpa only [List.getElem?_append_left hj] using hv)
      · have hlt := (List.getElem?_eq_some_iff.mp hv).1
        have hj' : j = (payloads row.1 seen).length := by
          rw [List.length_append, List.length_singleton] at hlt
          omega
        have hh : pos.val = countPrefix counts g.val + j := by omega
        simp only [if_pos hh, if_pos hfit]
        rwa [hj', List.getElem?_append_right (by rfl), Nat.sub_self] at hv
    · rw [hother i key he hkey] at hv
      have hlocal := (List.getElem?_eq_some_iff.mp hv).1
      have hnei : pos.val ≠ countPrefix counts i + j := by
        rcases Nat.lt_or_gt_of_ne he with hi | hi
        · have hm := countPrefix_le counts (show i + 1 ≤ g.val by omega)
          rw [endOf_group hc hkey] at hm
          have hb := hbound key
          omega
        · have hm := countPrefix_le counts (show g.val + 1 ≤ i by omega)
          rw [endOf_group hc hk] at hm
          omega
      simpa only [if_neg hnei] using h.1.2 i key hkey j value hv
  · intro i key hkey
    simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set]
    by_cases he : i = g.val
    · subst i
      have heq : key = row.1 := Option.some.inj (hkey.symm.trans hk)
      subst key
      simp [hposfit, hself, hnext, hpos, Nat.add_assoc]
    · rw [if_neg (Ne.symm he), hother i key he hkey]
      exact h.2.2 i key hkey

private theorem scatter_loop {indexed : List (I32 × I32)}
    (rows : alloc.vec.Vec (I32 × I32)) (index : optimized.index.KeyIndex)
    (hindex : KeyMatches indexed index) (ids : alloc.vec.Vec Usize)
    (hids : GroupIds index.keys.val.length ids)
    (counts : alloc.vec.Vec Usize) (hc : ColumnCounts index.keys.val rows.val counts)
    (values : alloc.vec.Vec I32) (positions : alloc.vec.Vec Usize)
    (hinit : ScatterState index.keys.val counts [] values positions) :
    optimized.join.scatter_loop2 ⟨0#usize, rows.len⟩ rows index ids values positions ⦃ res =>
      WrittenSegments index.keys.val counts rows.val res ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun (r, values, positions) => r.end.val = rows.val.length ∧ r.start.val ≤ r.end.val ∧
      ScatterState index.keys.val counts (rows.val.take r.start.val) values positions)
    (measure := fun (r, _, _) => r.end.val - r.start.val)
  · rintro ⟨r, values, positions⟩ ⟨he, hs, hstate⟩
    unfold optimized.join.scatter_loop2.body
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨next, r', hn, hrend⟩
    by_cases h : r.start.val < r.end.val
    · simp only [if_pos h] at hn
      obtain ⟨ho, hstep⟩ := hn
      simp only [ho]
      have hi : r.start.val < rows.val.length := by omega
      step as ⟨key, value, hrow⟩
      have hend' : r'.end.val = rows.val.length := by simpa only [hrend] using he
      have hstart' : r'.start.val ≤ r'.end.val := by rw [hrend, hstep]; omega
      have hdecr : r'.end.val - r'.start.val < r.end.val - r.start.val := by rw [hrend, hstep]; omega
      have htake : rows.val.take r'.start.val = rows.val.take r.start.val ++ [(key, value)] := by
        rw [hstep, List.take_succ_eq_append_getElem hi, ← hrow]
      step with group_code_eq index hindex ids hids key as ⟨found, code, hlookup, hcode⟩
      have hf := (hindex.2.2 key).1
      rw [hlookup] at hf
      cases found with
      | none =>
        have hz : code = 0#usize := hcode
        have hmiss : key ∉ index.keys.val := fun hm => hf ((hindex.2.2 key).2.mp hm)
        simp only [hz, bne_self_eq_false, Bool.false_eq_true, if_false, WP.spec_ok]
        exact ⟨hend', hstart', htake.symm ▸ scatter_skip hstate hmiss, hdecr⟩
      | some ordinal =>
        have hv : code.val = ordinal.val + 1 := hcode
        have hkey : index.keys.val[ordinal.val]? = some key := hf
        have hordinal := (List.getElem?_eq_some_iff.mp hkey).1
        have hne : code ≠ 0#usize := by scalar_tac
        simp only [bne_iff_ne, if_pos hne]
        step as ⟨group, hg⟩
        have hge : group = ordinal := by scalar_tac
        subst group
        have hgpos : ordinal.val < positions.val.length := hstate.2.1.symm ▸ hordinal
        step as ⟨pos, hp⟩
        have hpval : pos.val = countPrefix counts ordinal.val +
            (payloads key (rows.val.take r.start.val)).length := by
          simpa only [List.getElem?_eq_getElem hgpos, Option.map_some, Option.some.injEq, ← hp] using
            hstate.2.2 _ _ hkey
        have hroom : (payloads key (rows.val.take r.start.val)).length < (payloads key rows.val).length := by
          have hpref := payloads_length_le key rows.val r'.start.val
          rw [htake, payloads_append, if_pos rfl, List.length_append, List.length_singleton] at hpref
          omega
        have hpfit : pos.val < values.val.length := by
          have hle := countPrefix_le counts (show ordinal.val + 1 ≤ index.keys.val.length by omega)
          rw [endOf_group hc hkey, ← hstate.1.1] at hle
          omega
        have hmax := values.len_ineq
        step as ⟨_, writeValue, _, hwval⟩
        step as ⟨pos', hp'⟩
        step as ⟨_, writePos, _, hwpos⟩
        refine ⟨hend', hstart', ?_, hdecr⟩
        rw [htake, hwval, hwpos]
        exact scatter_write ordinal pos pos' hc hindex.2.1 hstate hkey hpval hp' hpfit hroom
          (fun k => payloads_length_le k rows.val r.start.val)
    · simp only [if_neg h] at hn
      obtain ⟨ho, _⟩ := hn
      simp only [ho, WP.spec_ok]
      have hfull : rows.val.take r.start.val = rows.val := List.take_of_length_le (by omega)
      simpa only [hfull] using hstate.1
  · exact ⟨by simp, by simp, hinit⟩

theorem fallback_scatter {indexed : List (I32 × I32)}
    (rows : alloc.vec.Vec (I32 × I32)) (index : optimized.index.KeyIndex)
    (hindex : KeyMatches indexed index) (ids : alloc.vec.Vec Usize)
    (hids : GroupIds index.keys.val.length ids)
    (counts offsets : alloc.vec.Vec Usize) (hc : ColumnCounts index.keys.val rows.val counts)
    (ho : GroupOffsets counts offsets) :
    optimized.join.scatter rows index ids offsets index.keys.len ⦃ values =>
      GroupedCompanies index.keys.val rows.val ⟨offsets, values⟩ ⦄ := by
  unfold optimized.join.scatter
  have hgroups : index.keys.val.length ≤ offsets.val.length := by rw [ho.1, hc.1]; omega
  have hindexable : index.keys.val.length < offsets.val.length := by rw [ho.1, hc.1]; omega
  obtain ⟨total, htotal, htotalVal⟩ := offset_at counts offsets ho index.keys.val.length (by rw [hc.1])
  step as ⟨size, hsize⟩
  have heq : size = total := hsize.trans (List.getElem?_eq_some_iff.mp htotal).2
  step with fallback_zero_payloads as ⟨values, hv⟩
  step with copy_offsets offsets index.keys.len hgroups as ⟨positions, hp⟩
  have hplen : positions.val.length = index.keys.val.length := by simp [hp, Nat.min_eq_left hgroups]
  have hinit : ScatterState index.keys.val counts [] values positions := by
    refine ⟨⟨by simp [hv, heq, htotalVal], by simp [payloads, matchesKey]⟩, hplen, ?_⟩
    intro i key hkey
    have hi : i < index.keys.val.length := (List.getElem?_eq_some_iff.mp hkey).1
    rw [hp, List.getElem?_take_of_lt (by simpa using hi)]
    simpa [payloads, matchesKey] using ho.2 i (by rw [hc.1]; omega)
  step with scatter_loop rows index hindex ids hids counts hc values positions hinit as ⟨res, hres⟩
  intro i key hk
  have hi := (List.getElem?_eq_some_iff.mp hk).1
  obtain ⟨first, hf, hfv⟩ := offset_at counts offsets ho i (by rw [hc.1]; omega)
  obtain ⟨last, hl, hlv⟩ := offset_at counts offsets ho (i + 1) (by rw [hc.1]; omega)
  have hlen := endOf_group hc hk
  have hbound := countPrefix_le counts (show i + 1 ≤ index.keys.val.length by omega)
  have hlast : last.val ≤ res.val.length := by rw [hlv, hres.1]; exact hbound
  refine ⟨first, last, hf, hl, by omega, hlast, ?_⟩
  change rangeRows res first.val last.val = payloads key rows.val
  apply List.ext_getElem
  · rw [rangeRows_length res hlast]
    omega
  · intro j hj hkj
    have hget := hres.2 i key hk j (payloads key rows.val)[j] (List.getElem?_eq_getElem hkj)
    obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.mp hget
    simpa only [rangeRows, List.getElem_take, List.getElem_drop, hfv] using hget

end JoblightCompactRowQ30_optimized
