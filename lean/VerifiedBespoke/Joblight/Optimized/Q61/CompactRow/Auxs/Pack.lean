import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Auxs.Groups

open Aeneas Aeneas.Std Result
open joblight_optimized_compact_q61

namespace JoblightCompactRowQ61_optimized

open optimized.index optimized.q61 optimized.join
open alloc.vec (Vec)

def valuesFor (rows : List PairRow) (key : I32) : List I32 :=
  (rows.filter fun row => decide (row.1 = key)).map Prod.snd

theorem mem_valuesFor (rows : List PairRow) (key id : I32) :
    id ∈ valuesFor rows key ↔ (key, id) ∈ rows := by
  simp only [valuesFor, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨k, i⟩, ⟨hm, rfl⟩, rfl⟩
    exact hm
  · exact fun h => ⟨(key, id), ⟨h, rfl⟩, rfl⟩

theorem valuesFor_append (xs ys : List PairRow) (key : I32) :
    valuesFor (xs ++ ys) key = valuesFor xs key ++ valuesFor ys key := by
  simp [valuesFor]

theorem valuesFor_singleton (key id k : I32) :
    valuesFor [(key, id)] k = if key = k then [id] else [] := by
  by_cases h : key = k <;> simp [valuesFor, h]

def packedValues (keys : List I32) (rows : List PairRow) : List I32 :=
  keys.flatMap (valuesFor rows)

theorem filter_partition_length (p : α → Bool) (rows : List α) :
    (rows.filter p).length + (rows.filter fun row => !(p row)).length = rows.length := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    cases h : p row <;> simp [h] <;> omega

theorem packed_length_le (keys : List I32) (rows : List PairRow) (hn : keys.Nodup) :
    (packedValues keys rows).length ≤ rows.length := by
  induction keys generalizing rows with
  | nil => simp [packedValues]
  | cons k keys ih =>
    obtain ⟨hk, hn⟩ := List.nodup_cons.mp hn
    let other := rows.filter fun row => !(decide (row.1 = k))
    have hsame : packedValues keys rows = packedValues keys other := by
      unfold packedValues
      apply List.flatMap_congr
      intro key hkey
      have hne : key ≠ k := fun he => hk (he ▸ hkey)
      simp only [valuesFor, other, List.filter_filter]
      congr 2
      funext row
      by_cases h : row.1 = key <;> simp [h, hne]
    have hpart := filter_partition_length (fun row : PairRow => decide (row.1 = k)) rows
    change (valuesFor rows k ++ packedValues keys rows).length ≤ rows.length
    rw [List.length_append, hsame]
    have hle := ih other hn
    simp only [valuesFor, List.length_map]
    change (rows.filter fun row => decide (row.1 = k)).length +
      (packedValues keys other).length ≤ rows.length
    change (rows.filter fun row => decide (row.1 = k)).length + other.length = _ at hpart
    omega

def packStart (keys : List I32) (rows : List PairRow) (g : Nat) : Nat :=
  (packedValues (keys.take g) rows).length

theorem packStart_le (keys : List I32) (rows : List PairRow) (hn : keys.Nodup) (g : Nat) :
    packStart keys rows g ≤ rows.length :=
  packed_length_le _ _ ((List.take_sublist g keys).nodup hn)

theorem packStart_succ (keys : List I32) (rows : List PairRow) {g : Nat} (hg : g < keys.length) :
    packStart keys rows (g + 1) = packStart keys rows g + (valuesFor rows keys[g]).length := by
  unfold packStart packedValues
  rw [List.take_succ_eq_append_getElem hg, List.flatMap_append, List.length_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem packStart_mono (keys : List I32) (rows : List PairRow) {g h : Nat}
    (hle : g ≤ h) (hh : h ≤ keys.length) :
    packStart keys rows g ≤ packStart keys rows h := by
  induction h, hle using Nat.le_induction with
  | base => rfl
  | succ n hgn ih =>
    rw [packStart_succ keys rows (by omega)]
    have := ih (by omega)
    omega

def Counted (counts : Vec Usize) (keys : List I32) (rows : List PairRow) : Prop :=
  counts.val.length = keys.length ∧
    ∀ g (_ : g < keys.length),
      (counts.val[g]?.getD 0#usize).val = (valuesFor rows keys[g]).length

theorem count_rows_spec (rows : Vec PairRow) (index : KeyIndex) (ids : Vec Usize)
    (groups : Usize) (keys : List I32) (hlen : keys.length = groups.val) (hn : keys.Nodup)
    (hi : ValidIndex index) (hm : GroupMap index ids keys) :
    count_rows rows index ids groups ⦃ counts => Counted counts keys rows.val ⦄ := by
  unfold count_rows
  step with filled_spec
  unfold count_rows_loop
  apply loop.spec_decr_nat
    (measure := fun (it, _) => it.end.val - it.start.val)
    (inv := fun (it, acc) => it.end.val = rows.val.length ∧ it.start.val ≤ it.end.val ∧
      Counted acc keys (rows.val.take it.start.val))
  · intro ⟨it, acc⟩ ⟨hend, hle, hcount⟩
    unfold count_rows_loop.body
    by_cases h : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec
      simp only [r_post1]
      have hb : it.start.val < rows.val.length := by omega
      have hnext := congrArg UScalar.val r_post3
      step
      rename_i rowId
      let row := rows.val[it.start.val]'hb
      have hrow := i1_post
      change (i1, _) = row at hrow
      have hkey : i1 = row.1 := congrArg Prod.fst hrow
      have htake := List.take_succ_eq_append_getElem hb
      change rows.val.take (it.start.val + 1) = rows.val.take it.start.val ++ [row] at htake
      step with group_code_spec index ids keys hi hm i1
      by_cases hzero : code = 0#usize
      · have he : code.val = 0 := by simp [hzero]
        have hnot : i1 ∉ keys := fun hm => by
          have := code_post.positive_iff.mpr hm
          omega
        simp only [hzero, bne_self_eq_false, Bool.false_eq_true, if_false, WP.spec_ok]
        refine ⟨by omega, by omega, ⟨hcount.1, ?_⟩, by omega⟩
        intro g hg
        have hneq : row.1 ≠ keys[g] := fun he => hnot (hkey ▸ he ▸ List.getElem_mem _)
        rw [r_post2, htake, valuesFor_append, valuesFor_singleton, if_neg hneq, List.append_nil]
        exact hcount.2 _ hg
      · have hpos : 0 < code.val := by scalar_tac
        have hkpos : keys[code.val - 1]? = some i1 := by
          rcases code_post with hc | hc
          · omega
          · exact hc.2
        have hg := (List.getElem?_eq_some_iff.mp hkpos).1
        have ht : (code != 0#usize) = true := bne_iff_ne.mpr hzero
        simp only [ht, if_true]
        step
        have hgroup : i2.val = code.val - 1 := by scalar_tac
        have hgb : i2.val < acc.val.length := by rw [hcount.1, hgroup]; exact hg
        step
        have hcv := hcount.2 i2.val (by omega)
        rw [List.getElem?_eq_getElem hgb, Option.getD_some] at hcv
        have hmax : i3.val < Usize.max := by
          have hle' := List.length_filter_le
            (fun row : PairRow => decide (row.1 = keys[i2.val])) (rows.val.take it.start.val)
          have hlen' : (valuesFor (rows.val.take it.start.val) keys[i2.val]).length ≤ it.start.val := by
            simpa [valuesFor, List.length_take, Nat.min_eq_left (by omega : it.start.val ≤ rows.val.length)] using hle'
          have hv := congrArg UScalar.val i3_post1
          have := rows.property
          omega
        step
        have hback : index_mut_back = acc.set i2 := by assumption
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [r_post2, htake, hback]
        refine ⟨by simp [hcount.1], ?_⟩
        intro g hg'
        rw [valuesFor_append, valuesFor_singleton]
        by_cases he : i2.val = g
        · subst g
          have hget : keys[i2.val]? = some i1 := by simpa only [hgroup] using hkpos
          have heq := (List.getElem?_eq_some_iff.mp hget).2
          rw [heq] at hcv
          rw [← hkey, heq, if_pos rfl, Vec.set_val_eq, List.getElem?_set_self hgb]
          simp only [Option.getD_some, List.length_append, List.length_singleton]
          have hv := congrArg UScalar.val i3_post1
          omega
        · have hneq : row.1 ≠ keys[g] := by
            intro e
            have hget : keys[i2.val]? = some i1 := by simpa only [hgroup] using hkpos
            have hget' : keys[g]? = some i1 := by rw [List.getElem?_eq_getElem hg', ← e, hkey]
            obtain ⟨ha, ea⟩ := List.getElem?_eq_some_iff.mp hget
            obtain ⟨hb, eb⟩ := List.getElem?_eq_some_iff.mp hget'
            exact he ((hn.getElem_inj_iff (hi := ha) (hj := hb)).mp (ea.trans eb.symm))
          rw [if_neg hneq, List.append_nil, Vec.set_val_eq, List.getElem?_set_ne he]
          exact hcount.2 _ hg'
    · step with core.iter.range.IteratorRange.next_Usize_none_spec
      simp only [r_post1, WP.spec_ok]
      have he : it.start.val = rows.val.length := by omega
      simpa [he] using hcount
  · refine ⟨by simp, by simp, ?_⟩
    refine ⟨by simp [counts_post, hlen], ?_⟩
    intro g hg
    simp [counts_post, ← hlen, hg, valuesFor]

structure PackedOffsets (offsets : Vec Usize) (keys : List I32) (rows : List PairRow) : Prop where
  length : offsets.val.length = keys.length + 1
  cell : ∀ g ≤ keys.length, (offsets.val[g]?.getD 0#usize).val = packStart keys rows g

theorem prefix_offsets_spec (counts : Vec Usize) (keys : List I32) (rows : Vec PairRow)
    (hc : Counted counts keys rows.val) (hn : keys.Nodup) (hcap : keys.length < Usize.max) :
    prefix_offsets counts ⦃ offsets => PackedOffsets offsets keys rows.val ⦄ := by
  unfold prefix_offsets
  step
  unfold prefix_offsets_loop
  apply loop.spec_decr_nat
    (measure := fun (it, _, _) => it.end.val - it.start.val)
    (inv := fun (it, acc, sum) => it.end.val = keys.length ∧ it.start.val ≤ it.end.val ∧
      acc.val.length = it.start.val + 1 ∧ sum.val = packStart keys rows.val it.start.val ∧
      ∀ g ≤ it.start.val, (acc.val[g]?.getD 0#usize).val = packStart keys rows.val g)
  · intro ⟨it, acc, sum⟩ ⟨hend, hle, hlen, hsum, hall⟩
    unfold prefix_offsets_loop.body
    by_cases h : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec
      simp only [r_post1]
      have hb : it.start.val < keys.length := by omega
      have hbCount : it.start.val < counts.val.length := hc.1.symm ▸ hb
      have hne := congrArg UScalar.val r_post3
      have hcount := hc.2 it.start.val hb
      rw [List.getElem?_eq_getElem hbCount, Option.getD_some] at hcount
      have hsucc := packStart_succ keys rows.val hb
      have hmax := packStart_le keys rows.val hn (it.start.val + 1)
      have hrows := rows.property
      step
      have hval := congrArg UScalar.val i_post
      step
      step
      refine ⟨by omega, by omega, ?_, by rw [r_post2]; omega, ?_, by omega⟩
      · simp [offsets1_post, hlen, r_post2]
      · intro g hg
        rw [offsets1_post, r_post2] at *
        by_cases he : g = it.start.val + 1
        · subst g
          rw [← hlen, List.getElem?_append_right le_rfl, Nat.sub_self]
          simp only [List.getElem?_cons_zero, Option.getD_some]
          rw [hlen]
          omega
        · rw [List.getElem?_append_left (by omega)]
          exact hall _ (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec
      simp only [r_post1, WP.spec_ok]
      have he : it.start.val = keys.length := by omega
      exact ⟨by omega, by simpa [he] using hall⟩
  · refine ⟨by simp [hc.1], by simp, by simp [offsets_post], by simp [packStart, packedValues], ?_⟩
    intro g hg
    have he : g = 0 := by simpa using hg
    subst g
    simp [offsets_post, packStart, packedValues]

theorem scatter_initial_values (size : Usize) :
    scatter_loop0 ⟨0#usize, size⟩ (Vec.new I32) ⦃ values => values.val.length = size.val ⦄ := by
  unfold scatter_loop0
  apply loop.spec_decr_nat
    (measure := fun (it, _) => it.end.val - it.start.val)
    (inv := fun (it, acc) => it.end = size ∧ it.start.val ≤ size.val ∧
      acc.val.length = it.start.val)
  · intro ⟨it, acc⟩ ⟨hend, hle, hlen⟩
    unfold scatter_loop0.body
    by_cases h : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec
      simp only [r_post1]
      have hcap : acc.val.length < Usize.max := by scalar_tac
      step
      refine ⟨r_post3.trans hend, ?_, ?_, ?_⟩
      · rw [r_post2, ← hend]; omega
      · simp [*]
      · rw [r_post2, r_post3]; omega
    · step with core.iter.range.IteratorRange.next_Usize_none_spec
      simp only [r_post1, WP.spec_ok]
      rw [hend] at h
      omega
  · simp

theorem scatter_initial_positions (offsets : Vec Usize) (groups : Usize)
    (h : groups.val ≤ offsets.val.length) :
    scatter_loop1 ⟨0#usize, groups⟩ offsets (Vec.new Usize) ⦃ positions =>
      positions.val = offsets.val.take groups.val ⦄ := by
  unfold scatter_loop1
  apply loop.spec_decr_nat
    (measure := fun (it, _) => it.end.val - it.start.val)
    (inv := fun (it, acc) => it.end = groups ∧ it.start.val ≤ groups.val ∧
      acc.val = offsets.val.take it.start.val)
  · intro ⟨it, acc⟩ ⟨hend, hle, hacc⟩
    unfold scatter_loop1.body
    by_cases hh : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec
      simp only [r_post1]
      have hh' : it.start.val < groups.val := hend ▸ hh
      have hb : it.start.val < offsets.val.length := by omega
      have hmax : acc.val.length < Usize.max := by
        have hmax := offsets.property
        rw [hacc, List.length_take, Nat.min_eq_left (by omega)]
        omega
      step
      step
      refine ⟨r_post3.trans hend, ?_, ?_, ?_⟩
      · rw [r_post2, ← hend]; omega
      · rw [r_post2, List.take_succ_eq_append_getElem hb]
        simp only [positions1_post, hacc, i_post]
      · rw [r_post2, r_post3]; omega
    · step with core.iter.range.IteratorRange.next_Usize_none_spec
      simp only [r_post1, WP.spec_ok]
      rw [hend] at hh
      have he : it.start.val = groups.val := by omega
      simpa [he] using hacc
  · simp

private theorem valuesFor_take_le (xs : List PairRow) (i : Nat) (k : I32) :
    (valuesFor (xs.take i) k).length ≤ (valuesFor xs k).length := by
  have h := congrArg (fun l => (valuesFor l k).length) (List.take_append_drop i xs)
  simp only [valuesFor_append, List.length_append] at h
  omega

private theorem pack_windows_disjoint (keys : List I32) (rows : List PairRow)
    {g h i j : Nat} (hg : g < keys.length) (hh : h < keys.length)
    (hne : g ≠ h) (hi : i < (valuesFor rows keys[g]).length)
    (hj : j < (valuesFor rows keys[h]).length) :
    packStart keys rows g + i ≠ packStart keys rows h + j := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h := packStart_mono keys rows (h := h) (g := g + 1) (by omega) (by omega)
    rw [packStart_succ keys rows hg] at h
    omega
  · have h := packStart_mono keys rows (h := g) (g := h + 1) (by omega) (by omega)
    rw [packStart_succ keys rows hh] at h
    omega

/-- The committed prefix in each group contains exactly the values encountered so far. -/
private structure ScatterState (keys : List I32) (full scanned : List PairRow)
    (values : Vec I32) (positions : Vec Usize) : Prop where
  valuesLength : values.val.length = packStart keys full keys.length
  positionsLength : positions.val.length = keys.length
  position : ∀ g (_ : g < keys.length),
    (positions.val[g]?.getD 0#usize).val = packStart keys full g + (valuesFor scanned keys[g]).length
  valuesAt : ∀ g (hg : g < keys.length) j, j < (valuesFor scanned keys[g]).length →
    values.val[packStart keys full g + j]? = (valuesFor scanned keys[g])[j]?

private theorem scatter_step (keys : List I32) (rows : List PairRow) (cursor : Nat)
    (hcur : cursor < rows.length) (hn : keys.Nodup)
    (values : Vec I32) (positions : Vec Usize) (g pos pos' : Usize)
    (hg : g.val < keys.length) (hkey : keys[g.val] = rows[cursor].1)
    (hs : ScatterState keys rows (rows.take cursor) values positions)
    (hpos : pos.val = packStart keys rows g.val + (valuesFor (rows.take cursor) keys[g.val]).length)
    (hpos' : pos'.val = pos.val + 1) :
    ScatterState keys rows (rows.take (cursor + 1)) (values.set pos rows[cursor].2)
      (positions.set g pos') := by
  rw [List.take_succ_eq_append_getElem hcur]
  have htarget : (valuesFor (rows.take cursor ++ [rows[cursor]]) keys[g.val]) =
      valuesFor (rows.take cursor) keys[g.val] ++ [rows[cursor].2] := by
    rw [valuesFor_append, valuesFor_singleton, if_pos hkey.symm]
  have hroom : (valuesFor (rows.take cursor) keys[g.val]).length <
      (valuesFor rows keys[g.val]).length := by
    have h := valuesFor_take_le rows (cursor + 1) keys[g.val]
    rw [List.take_succ_eq_append_getElem hcur, htarget, List.length_append] at h
    simpa using h
  have hposB : pos.val < values.val.length := by
    have hle := packStart_mono keys rows (g := g.val + 1) (h := keys.length) (by omega) le_rfl
    rw [packStart_succ keys rows hg] at hle
    rw [hs.valuesLength]
    omega
  refine ⟨by simp [hs.valuesLength], by simp [hs.positionsLength], ?_, ?_⟩
  · intro i hi
    by_cases he : i = g.val
    · subst i
      rw [Vec.set_val_eq, List.getElem?_set_self (by simpa [hs.positionsLength] using hg),
        Option.getD_some, hpos', hpos, htarget, List.length_append]
      rfl
    · have hneq : rows[cursor].1 ≠ keys[i] := by
        intro heq
        exact he ((hn.getElem_inj_iff (hi := hi) (hj := hg)).mp (heq.symm.trans hkey.symm))
      rw [Vec.set_val_eq, List.getElem?_set_ne (Ne.symm he), hs.position i hi,
        valuesFor_append, valuesFor_singleton, if_neg hneq, List.append_nil]
  · intro i hi j hj
    by_cases he : i = g.val
    · subst i
      rw [htarget] at hj ⊢
      simp only [List.length_append, List.length_singleton] at hj
      by_cases hj' : j < (valuesFor (rows.take cursor) keys[g.val]).length
      · have hne : pos.val ≠ packStart keys rows g.val + j := by omega
        rw [Vec.set_val_eq, List.getElem?_set_ne hne, List.getElem?_append_left hj']
        exact hs.valuesAt _ hg j hj'
      · have he : j = (valuesFor (rows.take cursor) keys[g.val]).length := by omega
        rw [he, ← hpos, Vec.set_val_eq, List.getElem?_set_self hposB,
          List.getElem?_append_right le_rfl, Nat.sub_self]
        rfl
    · have hneq : rows[cursor].1 ≠ keys[i] := by
        intro heq
        exact he ((hn.getElem_inj_iff (hi := hi) (hj := hg)).mp (heq.symm.trans hkey.symm))
      rw [valuesFor_append, valuesFor_singleton, if_neg hneq, List.append_nil] at hj ⊢
      have hjfull := Nat.lt_of_lt_of_le hj (valuesFor_take_le rows cursor keys[i])
      have hne := pack_windows_disjoint keys rows hg hi (Ne.symm he) hroom hjfull
      rw [Vec.set_val_eq, List.getElem?_set_ne (hpos.symm ▸ hne)]
      exact hs.valuesAt _ hi j hj

def Packed (col : GroupColumn) (keys : List I32) (rows : List PairRow) : Prop :=
  ValidColumn col keys.length ∧ ∀ g (hg : g < keys.length), groupValues col g = valuesFor rows keys[g]

private theorem rangeRows_read (start stop : Nat) (read : Nat → α) (xs : List α)
    (hlen : xs.length = stop - start)
    (hread : ∀ j (hj : j < xs.length), read (start + j) = xs[j]) :
    rangeRows start stop (fun i => [read i]) = xs := by
  induction xs generalizing start with
  | nil => exact rangeRows_done _ _ _ (by simp only [List.length_nil] at hlen; omega)
  | cons x xs ih =>
    have hlt : start < stop := by simp only [List.length_cons] at hlen; omega
    rw [rangeRows_next _ _ _ hlt]
    have hx := hread 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hx
    rw [hx]
    simp only [List.singleton_append]
    congr 1
    apply ih
    · simp only [List.length_cons] at hlen
      omega
    · intro j hj
      have hm := hread (j + 1) (by simp; omega)
      simpa only [Nat.add_assoc, Nat.add_comm 1 j, List.getElem_cons_succ] using hm

private theorem packed_of_scatter (keys : List I32) (rows : List PairRow)
    (offsets : Vec Usize) (values : Vec I32)
    (ho : PackedOffsets offsets keys rows)
    (hvalues : values.val.length = packStart keys rows keys.length)
    (hv : ∀ g (hg : g < keys.length) j, j < (valuesFor rows keys[g]).length →
      values.val[packStart keys rows g + j]? = (valuesFor rows keys[g])[j]?) :
    Packed ⟨offsets, values⟩ keys rows := by
  have hr (g : Nat) (hg : g < keys.length) :
      (groupRange ⟨offsets, values⟩ g).start.val = packStart keys rows g ∧
      (groupRange ⟨offsets, values⟩ g).end.val = packStart keys rows (g + 1) :=
    ⟨ho.cell g (by omega), ho.cell (g + 1) (by omega)⟩
  refine ⟨⟨by simp [ho.length], ?_⟩, ?_⟩
  · intro g hg
    obtain ⟨hs, he⟩ := hr g hg
    rw [hs, he, hvalues]
    exact ⟨packStart_mono keys rows (by omega) (by omega), packStart_mono keys rows (by omega) le_rfl⟩
  · intro g hg
    obtain ⟨hs, he⟩ := hr g hg
    unfold groupValues
    dsimp only
    rw [hs, he]
    apply rangeRows_read
    · rw [packStart_succ keys rows hg, Nat.add_sub_cancel_left]
    · intro j hj
      rw [hv g hg j hj, List.getElem?_eq_getElem hj, Option.getD_some]

private theorem scatter_loop_spec (rows : Vec PairRow) (index : KeyIndex) (ids : Vec Usize)
    (keys : List I32) (values : Vec I32) (positions : Vec Usize)
    (hi : ValidIndex index) (hm : GroupMap index ids keys) (hn : keys.Nodup)
    (hinit : ScatterState keys rows.val [] values positions) :
    scatter_loop2 ⟨0#usize, rows.len⟩ rows index ids values positions ⦃ result =>
      result.val.length = packStart keys rows.val keys.length ∧
      ∀ g (hg : g < keys.length) j, j < (valuesFor rows.val keys[g]).length →
        result.val[packStart keys rows.val g + j]? = (valuesFor rows.val keys[g])[j]? ⦄ := by
  unfold scatter_loop2
  apply loop.spec_decr_nat
    (measure := fun (it, _, _) => it.end.val - it.start.val)
    (inv := fun (it, values, pos) => it.end.val = rows.val.length ∧
      it.start.val ≤ it.end.val ∧ ScatterState keys rows.val (rows.val.take it.start.val) values pos)
  · intro ⟨it, vals, loc⟩ ⟨hend, hle, hs⟩
    unfold scatter_loop2.body
    by_cases h : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec
      simp only [r_post1]
      have hb : it.start.val < rows.val.length := by omega
      have hnext := congrArg UScalar.val r_post3
      step
      let row := rows.val[it.start.val]'hb
      have hkey : i1 = row.1 := congrArg Prod.fst i1_post
      have hid : i2 = row.2 := congrArg Prod.snd i1_post
      step with group_code_spec index ids keys hi hm i1
      by_cases hzero : code = 0#usize
      · have he : code.val = 0 := by simp [hzero]
        have hnot : row.1 ∉ keys := fun hr => by
          have := code_post.positive_iff.mpr (hkey.symm ▸ hr)
          omega
        simp only [hzero, bne_self_eq_false, Bool.false_eq_true, if_false, WP.spec_ok]
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [r_post2]
        have hsame (j : Nat) (hj : j < keys.length) :
            valuesFor (rows.val.take (it.start.val + 1)) keys[j] =
              valuesFor (rows.val.take it.start.val) keys[j] := by
          have hneq : row.1 ≠ keys[j] := fun he => hnot (he ▸ List.getElem_mem _)
          rw [List.take_succ_eq_append_getElem hb, valuesFor_append, valuesFor_singleton]
          change _ ++ (if row.1 = keys[j] then [row.2] else []) = _
          simp [hneq]
        exact ⟨hs.valuesLength, hs.positionsLength, fun j hj => by rw [hsame j hj]; exact hs.position j hj,
          fun j hj l hl => by rw [hsame j hj] at hl ⊢; exact hs.valuesAt j hj l hl⟩
      · have hkpos : keys[code.val - 1]? = some i1 := by
          rcases code_post with hzero | hp
          · scalar_tac
          · exact hp.2
        have hg0 := (List.getElem?_eq_some_iff.mp hkpos).1
        have ht : (code != 0#usize) = true := bne_iff_ne.mpr hzero
        simp only [ht, if_true]
        step
        have hgroup : group.val = code.val - 1 := by scalar_tac
        have hg : group.val < keys.length := by omega
        have hgb : group.val < loc.val.length := by rw [hs.positionsLength]; exact hg
        have hki : keys[group.val] = row.1 := by
          have hget : keys[group.val]? = some i1 := by rwa [hgroup]
          exact (List.getElem?_eq_some_iff.mp hget).2.trans hkey
        step
        have hp := hs.position group.val hg
        rw [List.getElem?_eq_getElem hgb, Option.getD_some, ← position_post] at hp
        have hroom : (valuesFor (rows.val.take it.start.val) keys[group.val]).length <
            (valuesFor rows.val keys[group.val]).length := by
          have h := valuesFor_take_le rows.val (it.start.val + 1) keys[group.val]
          rw [List.take_succ_eq_append_getElem hb, valuesFor_append, valuesFor_singleton] at h
          change (_ ++ if row.1 = keys[group.val] then [row.2] else []).length ≤ _ at h
          rw [if_pos hki.symm, List.length_append, List.length_singleton] at h
          omega
        have hpB : position.val < vals.val.length := by
          have hle := packStart_mono keys rows.val (g := group.val + 1) (h := keys.length) (by omega) le_rfl
          rw [packStart_succ keys rows.val hg] at hle
          rw [hs.valuesLength]
          omega
        have hpM : position.val < Usize.max := by
          have := vals.property
          omega
        step
        step
        step
        have hset1 : index_mut_back = vals.set position := by assumption
        have hset2 : index_mut_back1 = loc.set group := by assumption
        have hsucc : next_position.val = position.val + 1 := by scalar_tac
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [r_post2, hset1, hset2, hid]
        exact scatter_step keys rows.val it.start.val hb hn vals loc group position next_position
          hg hki hs hp hsucc
    · step with core.iter.range.IteratorRange.next_Usize_none_spec
      simp only [r_post1, WP.spec_ok]
      have he : it.start.val = rows.val.length := by omega
      rw [he, List.take_length] at hs
      exact ⟨hs.valuesLength, hs.valuesAt⟩
  · exact ⟨by simp, by simp, hinit⟩

theorem group_column_spec (rows : Vec PairRow) (index : KeyIndex) (ids : Vec Usize)
    (groups : Usize) (keys : List I32) (hlen : keys.length = groups.val) (hn : keys.Nodup)
    (hi : ValidIndex index) (hm : GroupMap index ids keys) (hcap : keys.length < Usize.max) :
    group_column rows index ids groups ⦃ col => Packed col keys rows.val ⦄ := by
  unfold group_column
  step with count_rows_spec rows index ids groups keys hlen hn hi hm
  step with prefix_offsets_spec counts keys rows counts_post hn hcap
  unfold scatter
  have ho : PackedOffsets offsets keys rows.val := offsets_post
  have hb : groups.val < offsets.val.length := by have := ho.length; omega
  step as ⟨total, total_post⟩
  have hc := ho.cell keys.length le_rfl
  have hs : total.val = packStart keys rows.val keys.length := by
    rw [hlen, List.getElem?_eq_getElem hb, Option.getD_some, ← total_post] at hc
    simpa only [hlen] using hc
  step with scatter_initial_values as ⟨values, values_post⟩
  step with scatter_initial_positions as ⟨positions, positions_post⟩
  have hinit : ScatterState keys rows.val [] values positions := by
    refine ⟨values_post.trans hs, ?_, ?_, ?_⟩
    · simp only [positions_post, List.length_take, ← hlen, ho.length]
      omega
    · intro g hg
      rw [positions_post, List.getElem?_take, if_pos (by omega)]
      simpa only [valuesFor, List.filter_nil, List.map_nil, List.length_nil, Nat.add_zero] using
        ho.cell g (by omega)
    · intro g hg j hj
      simp [valuesFor] at hj
  step with scatter_loop_spec rows index ids keys values positions hi hm hn hinit as ⟨v, v_post1, v_post2⟩
  exact packed_of_scatter keys rows.val offsets v ho v_post1 v_post2

end JoblightCompactRowQ61_optimized
