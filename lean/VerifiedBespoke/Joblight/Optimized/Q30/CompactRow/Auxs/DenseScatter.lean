import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Dense
import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Fallback

open Aeneas Aeneas.Std
open joblight_optimized_compact_q30
open optimized.compact.q30

namespace JoblightCompactRowQ30_optimized

def DenseWritten (slots : List Nat) (rows seen : List (I32 × I32)) (size : Nat)
    (values : alloc.vec.Vec I32) : Prop :=
  values.val.length = denseOffset slots rows size ∧ ∀ i < size, i ∈ slots →
    ∀ (j : Nat) value, (densePayloads i seen)[j]? = some value →
      values.val[denseOffset slots rows i + j]? = some value

private def DenseScatterState (slots : List Nat) (rows seen : List (I32 × I32)) (size : Nat)
    (values : alloc.vec.Vec I32) (cursors : alloc.vec.Vec U32) : Prop :=
  DenseWritten slots rows seen size values ∧ cursors.val.length = size ∧ ∀ i < size,
    (cursors.val[i]?).map UScalar.val = some
      (if denseWeight slots rows i = 0 then 0
       else denseOffset slots rows i + (densePayloads i seen).length + 1)

private theorem densePayloads_take_le (slot : Nat) (rows : List (I32 × I32)) (n : Nat) :
    (densePayloads slot (rows.take n)).length ≤ (densePayloads slot rows).length := by
  have h := congrArg (fun rs => (densePayloads slot rs).length) (List.take_append_drop n rows)
  simp only [densePayloads, List.filter_append, List.map_append, List.length_append] at h
  exact Nat.le.intro h

private theorem dense_skip {slots : List Nat} {rows seen : List (I32 × I32)} {size : Nat}
    {values : alloc.vec.Vec I32} {cursors : alloc.vec.Vec U32} {row : I32 × I32}
    (h : DenseScatterState slots rows seen size values cursors)
    (hmiss : denseSlot row.1 ∉ slots ∨ size ≤ denseSlot row.1 ∨ denseWeight slots rows (denseSlot row.1) = 0)
    (hbound : ∀ i, (densePayloads i (seen ++ [row])).length ≤ (densePayloads i rows).length) :
    DenseScatterState slots rows (seen ++ [row]) size values cursors := by
  have hskip : ∀ i < size, i ∈ slots → densePayloads i (seen ++ [row]) = densePayloads i seen := by
    intro i hi hm
    have hne : denseSlot row.1 ≠ i := by
      intro he
      rw [he] at hmiss
      rcases hmiss with h | h | hz
      · exact h hm
      · exact Nat.not_le_of_gt hi h
      · rw [denseWeight, if_pos hm] at hz
        have hh := hbound i
        rw [densePayloads_append, if_pos he, List.length_append, List.length_singleton, hz] at hh
        omega
    simp [densePayloads_append, hne]
  refine ⟨⟨h.1.1, ?_⟩, h.2.1, ?_⟩
  · intro i hi hm j value hv
    rw [hskip i hi hm] at hv
    exact h.1.2 i hi hm j value hv
  · intro i hi
    have hc := h.2.2 i hi
    by_cases hm : i ∈ slots
    · rwa [hskip i hi hm]
    · simpa only [denseWeight, if_neg hm, if_true, if_pos rfl] using hc

private theorem dense_write {slots : List Nat} {rows seen : List (I32 × I32)} {size : Nat}
    {values : alloc.vec.Vec I32} {cursors : alloc.vec.Vec U32} {row : I32 × I32}
    (pos : Usize) (next : U32) (h : DenseScatterState slots rows seen size values cursors)
    (hk : denseSlot row.1 < size) (hm : denseSlot row.1 ∈ slots)
    (hpos : pos.val = denseOffset slots rows (denseSlot row.1) + (densePayloads (denseSlot row.1) seen).length)
    (hnext : next.val = pos.val + 2) (hfit : pos.val < values.val.length)
    (hroom : (densePayloads (denseSlot row.1) seen).length < (densePayloads (denseSlot row.1) rows).length)
    (hbound : ∀ i, (densePayloads i seen).length ≤ (densePayloads i rows).length) :
    DenseScatterState slots rows (seen ++ [row]) size
      (values.set pos row.2) (cursors.set (IScalar.hcast .Usize row.1) next) := by
  have hkfit : (denseSlot row.1) < cursors.val.length := h.2.1.symm ▸ hk
  have hself : densePayloads (denseSlot row.1) (seen ++ [row]) = densePayloads (denseSlot row.1) seen ++ [row.2] := by
    rw [densePayloads_append, if_pos rfl]
  have hother : ∀ i, (denseSlot row.1) ≠ i → densePayloads i (seen ++ [row]) = densePayloads i seen := by
    intro i hi
    simp only [densePayloads_append, if_neg hi, List.append_nil]
  refine ⟨⟨by simpa using h.1.1, ?_⟩, by simpa using h.2.1, ?_⟩
  · intro i hi hmi j value hv
    simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set]
    by_cases he : (denseSlot row.1) = i
    · subst i
      rw [hself] at hv
      by_cases hj : j < (densePayloads (denseSlot row.1) seen).length
      · have hneq : pos.val ≠ denseOffset slots rows (denseSlot row.1) + j := by omega
        simp only [if_neg hneq]
        exact h.1.2 (denseSlot row.1) hk hm j value (by simpa only [List.getElem?_append_left hj] using hv)
      · have hlt := (List.getElem?_eq_some_iff.mp hv).1
        have hj' : j = (densePayloads (denseSlot row.1) seen).length := by
          rw [List.length_append, List.length_singleton] at hlt
          omega
        have hh : pos.val = denseOffset slots rows (denseSlot row.1) + j := by omega
        simp only [if_pos hh, if_pos hfit]
        rwa [hj', List.getElem?_append_right (by rfl), Nat.sub_self] at hv
    · rw [hother i he] at hv
      have hlocal := (List.getElem?_eq_some_iff.mp hv).1
      have hp : pos.val = denseOffset slots rows (denseSlot row.1) + (densePayloads (denseSlot row.1) seen).length := hpos
      have hr : (densePayloads (denseSlot row.1) seen).length < (densePayloads (denseSlot row.1) rows).length := hroom
      have hnei : pos.val ≠ denseOffset slots rows i + j := by
        rcases Nat.lt_or_gt_of_ne he with hi' | hi'
        · have hh := denseOffset_mono slots rows (show (denseSlot row.1) + 1 ≤ i by omega)
          rw [denseOffset_succ, denseWeight, if_pos hm] at hh
          omega
        · have hh := denseOffset_mono slots rows (show i + 1 ≤ (denseSlot row.1) by omega)
          rw [denseOffset_succ, denseWeight, if_pos hmi] at hh
          have hb := hbound i
          omega
      simpa only [if_neg hnei] using h.1.2 i hi hmi j value hv
  · intro i hi
    simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set]
    change Option.map UScalar.val
      (if (denseSlot row.1) = i then if (denseSlot row.1) < cursors.val.length then some next else none else cursors.val[i]?) = _
    by_cases he : (denseSlot row.1) = i
    · subst i
      have hn : denseWeight slots rows (denseSlot row.1) ≠ 0 := by
        rw [denseWeight, if_pos hm]
        omega
      simp only [if_true, if_pos hkfit, Option.map_some, if_neg hn, hself, List.length_append,
        List.length_singleton, Option.some.injEq]
      have hp : pos.val = denseOffset slots rows (denseSlot row.1) + (densePayloads (denseSlot row.1) seen).length := hpos
      omega
    · simp only [if_neg he, hother i he]
      exact h.2.2 i hi

theorem dense_scatter (companies : alloc.vec.Vec (I32 × I32)) (slots : List Nat) (size : Nat)
    (cursors : alloc.vec.Vec U32) (hc : DenseCursors slots companies.val size size cursors)
    (values : alloc.vec.Vec I32) (hv : values.val.length = denseOffset slots companies.val size)
    (hcap : companies.val.length < U32.max) :
    DenseTitleIndex.new_loop4 ⟨0#usize, companies.len⟩ companies cursors values ⦃ res =>
      DenseWritten slots companies.val companies.val size res ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun (r, pos, vals) => r.end.val = companies.val.length ∧ r.start.val ≤ r.end.val ∧
      DenseScatterState slots companies.val (companies.val.take r.start.val) size vals pos)
    (measure := fun (r, _, _) => r.end.val - r.start.val)
  · rintro ⟨r, pos, vals⟩ ⟨he, hs, hstate⟩
    unfold DenseTitleIndex.new_loop4.body
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨next, r', hn, he'⟩
    by_cases h : r.start.val < r.end.val
    · simp only [if_pos h] at hn
      obtain ⟨ho, hstep⟩ := hn
      simp only [ho, lift, bind_tc_ok]
      have hi : r.start.val < companies.val.length := by omega
      step as ⟨key, value, hrow⟩
      let k := IScalar.hcast .Usize key
      have htake : companies.val.take r'.start.val = companies.val.take r.start.val ++ [(key, value)] := by
        rw [hstep, List.take_succ_eq_append_getElem hi, ← hrow]
      have hend' : r'.end.val = companies.val.length := by simpa only [he'] using he
      have hstart' : r'.start.val ≤ r'.end.val := by rw [he', hstep]; omega
      have hdecr : r'.end.val - r'.start.val < r.end.val - r.start.val := by rw [he', hstep]; omega
      have hlen := hstate.2.1
      have hbounded : ∀ slot, (densePayloads slot (companies.val.take r.start.val ++ [(key, value)])).length ≤
          (densePayloads slot companies.val).length := fun slot =>
        htake ▸ densePayloads_take_le slot companies.val r'.start.val
      split
      · rename_i hk'
        have hidx : k.val < pos.val.length := hk'
        have hk : denseSlot key < size := by change k.val < size; omega
        step as ⟨cursor, hcursor⟩
        have hcval : cursor.val = if denseWeight slots companies.val (denseSlot key) = 0 then 0
            else denseOffset slots companies.val (denseSlot key) +
              (densePayloads (denseSlot key) (companies.val.take r.start.val)).length + 1 := by
          have hh := hstate.2.2 (denseSlot key) hk
          change (pos.val[k.val]?).map UScalar.val = _ at hh
          rw [List.getElem?_eq_getElem hidx, Option.map_some, Option.some.injEq] at hh
          simpa only [hcursor] using hh
        split
        · rename_i hcurNonzero
          have hcurPos : cursor.val ≠ 0 := by
            intro hz
            exact (bne_iff_ne.mp hcurNonzero) (UScalar.eq_of_val_eq (by simpa using hz))
          have hw : denseWeight slots companies.val (denseSlot key) ≠ 0 := by
            intro hz
            exact hcurPos (by simpa only [if_pos hz] using hcval)
          simp only [if_neg hw] at hcval
          have hm : denseSlot key ∈ slots := by
            by_contra hmiss
            simp [denseWeight, hmiss] at hw
          have hroom : (densePayloads (denseSlot key) (companies.val.take r.start.val)).length <
              (densePayloads (denseSlot key) companies.val).length := by
            have hh := hbounded (denseSlot key)
            rw [densePayloads_append, if_pos rfl, List.length_append, List.length_singleton] at hh
            omega
          have hlast := denseOffset_succ slots companies.val (denseSlot key)
          rw [denseWeight, if_pos hm] at hlast
          have hlimit := denseOffset_le slots companies.val (denseSlot key + 1)
          have htotal := denseOffset_mono slots companies.val (show denseSlot key + 1 ≤ size by omega)
          have hcurAdd : cursor.val + 1 ≤ U32.max := by omega
          step as ⟨off, hoff⟩
          let position := UScalar.cast .Usize off
          have hposition : position.val = denseOffset slots companies.val (denseSlot key) +
              (densePayloads (denseSlot key) (companies.val.take r.start.val)).length := by
            have hcast := U32.cast_Usize_val_eq off
            change position.val = off.val at hcast
            omega
          have hvfit : position.val < vals.val.length := by rw [hstate.1.1]; omega
          step with alloc.vec.Vec.index_mut_usize_spec vals position hvfit as ⟨_, writeVal, _, hwval⟩
          step as ⟨cursor', hc'⟩
          step with alloc.vec.Vec.index_mut_usize_spec pos k hidx as ⟨_, writePos, _, hwpos⟩
          refine ⟨hend', hstart', ?_, hdecr⟩
          rw [htake, hwval, hwpos]
          exact dense_write position cursor' hstate hk hm hposition (by omega) hvfit hroom
            (fun slot => densePayloads_take_le slot companies.val r.start.val)
        · rename_i hcurZero
          have hz : cursor = 0#u32 := by simpa only [bne_iff_ne, not_not] using hcurZero
          have hw : denseWeight slots companies.val (denseSlot key) = 0 := by
            by_contra hh
            simp only [if_neg hh, hz] at hcval
            have h0 : (0#u32 : U32).val = 0 := by simp
            omega
          exact ⟨hend', hstart', htake.symm ▸ dense_skip hstate (Or.inr (Or.inr hw)) hbounded, hdecr⟩
      · rename_i hk
        have hb : size ≤ denseSlot key := by
          change ¬ k.val < pos.val.length at hk
          change size ≤ k.val
          omega
        exact ⟨hend', hstart', htake.symm ▸ dense_skip hstate (Or.inr (Or.inl hb)) hbounded, hdecr⟩
    · simp only [if_neg h] at hn
      obtain ⟨ho, _⟩ := hn
      simp only [ho, WP.spec_ok]
      have hf : companies.val.take r.start.val = companies.val := List.take_of_length_le (by omega)
      simpa only [hf] using hstate.1
  · refine ⟨by simp, by simp, ⟨hv, ?_⟩, hc.1, ?_⟩
    · simp [densePayloads]
    · intro i hi
      simpa only [show (0#usize : Usize).val = 0 by simp, List.take_zero, densePayloads, List.filter_nil, List.map_nil, List.length_nil,
        Nat.add_zero, if_pos hi] using hc.2 i hi

private theorem denseSlot_inj {a b : I32} (h : denseSlot a = denseSlot b) : a = b := by
  apply IScalar.eq_of_val_eq
  have ha : -2147483648 ≤ a.val ∧ a.val ≤ 2147483647 := by scalar_tac
  have hb : -2147483648 ≤ b.val ∧ b.val ≤ 2147483647 := by scalar_tac
  simp only [denseSlot, IScalar.hcast_val_eq, UScalarTy.Usize_numBits_eq] at h
  rcases System.Platform.numBits_eq with h32 | h64
  · rw [h32] at h
    norm_num at h
    omega
  · rw [h64] at h
    norm_num at h
    omega

private theorem densePayloads_key (key : I32) (rows : List (I32 × I32)) :
    densePayloads (denseSlot key) rows = (matchesKey key rows).map Prod.snd := by
  have hp : (fun row : I32 × I32 => decide (denseSlot row.1 = denseSlot key)) =
      (fun row => decide (row.1 = key)) := by
    funext row
    have he : (denseSlot row.1 = denseSlot key) ↔ row.1 = key :=
      ⟨denseSlot_inj, fun h => congrArg denseSlot h⟩
    simp only [he]
  simp only [densePayloads, matchesKey, hp]

private theorem count_unique_slot (titles : List (I32 × I32)) (key : I32)
    (hn : (titles.map fun row => denseSlot row.1).Nodup) :
    (matchesKey key titles).length =
      if denseSlot key ∈ titles.map (fun row => denseSlot row.1) then 1 else 0 := by
  induction titles with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    have hh := ih hn.2
    by_cases he : t.1 = key
    · have hslot := congrArg denseSlot he
      simp only [hslot] at hn
      simp only [matchesKey, List.filter_cons, decide_eq_true he, if_true, List.length_cons,
        List.map_cons, List.mem_cons, hslot, true_or]
      rw [show (List.filter (fun row : I32 × I32 => decide (row.1 = key)) ts).length = 0 from
        by simpa only [matchesKey, if_neg hn.1] using hh]
    · have hslot : denseSlot key ≠ denseSlot t.1 := fun h => he (denseSlot_inj h.symm)
      have h : t.1 ≠ key := he
      simp only [matchesKey, List.filter_cons, decide_eq_false h, Bool.false_eq_true, if_false,
        List.map_cons, List.mem_cons, hslot, false_or]
      exact hh

private theorem dense_matches (db : CompactDb) (size : Nat)
    (index : DenseTitleIndex)
    (hs : ∀ t ∈ eligibleTitles db.titles.val, denseSlot t.1 < size)
    (hn : ((eligibleTitles db.titles.val).map fun t => denseSlot t.1).Nodup)
    (hRanges : DenseRanges ((eligibleTitles db.titles.val).map fun t => denseSlot t.1)
      db.movie_companies.val size index.ranges)
    (hValues : DenseWritten ((eligibleTitles db.titles.val).map fun t => denseSlot t.1)
      db.movie_companies.val db.movie_companies.val size index.companies) :
    DenseMatches db index := by
  intro cast
  let slots := (eligibleTitles db.titles.val).map fun t => denseSlot t.1
  let i := denseSlot cast.1
  have hCount : (matchesKey cast.1 (eligibleTitles db.titles.val)).length =
      if i ∈ slots then 1 else 0 := count_unique_slot _ _ hn
  have hcast :
      castAnswers db cast =
        if i ∈ slots then (densePayloads i db.movie_companies.val).map (makeRow cast.1 cast.2) else [] := by
    rw [castAnswers_replicate, hCount]
    have hpay : densePayloads i db.movie_companies.val =
        (matchesKey cast.1 db.movie_companies.val).map Prod.snd := densePayloads_key _ _
    by_cases hm : i ∈ slots <;> simp [hm, hpay]
  change (if h : i < index.ranges.val.length then _ else _)
  by_cases hi : i < size
  · have hir : i < index.ranges.val.length := hRanges.1.symm ▸ hi
    rw [dif_pos hir]
    have h := hRanges.2 i hi
    rw [List.getElem?_eq_getElem hir, Option.map_some, Option.some.injEq] at h
    obtain ⟨hf, hl⟩ := Prod.mk.inj h
    have hoff := denseOffset_succ slots db.movie_companies.val i
    have hcap := denseOffset_mono slots db.movie_companies.val (show i + 1 ≤ size by omega)
    have hlv : index.ranges.val[i].end.val ≤ index.companies.val.length := by
      rw [hValues.1]
      exact hl ▸ hcap
    have hfirst : index.ranges.val[i].start.val ≤ index.ranges.val[i].end.val := by
      change _ = denseOffset slots db.movie_companies.val i at hf
      change _ = denseOffset slots db.movie_companies.val (i + 1) at hl
      rw [hf, hl, hoff]
      omega
    refine ⟨hfirst, hlv, ?_⟩
    change (rangeRows index.companies index.ranges.val[i].start.val index.ranges.val[i].end.val).map
      (makeRow cast.1 cast.2) = castAnswers db cast
    rw [hcast]
    by_cases hm : i ∈ slots
    · rw [if_pos hm]
      congr 1
      apply List.ext_getElem
      · rw [rangeRows_length index.companies hlv]
        have hh : denseWeight slots db.movie_companies.val i =
            (densePayloads i db.movie_companies.val).length := if_pos hm
        change _ = denseOffset slots db.movie_companies.val i at hf
        change _ = denseOffset slots db.movie_companies.val (i + 1) at hl
        omega
      · intro j hj hkj
        have hget := hValues.2 i hi hm j (densePayloads i db.movie_companies.val)[j]
          (List.getElem?_eq_getElem hkj)
        obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.mp hget
        change index.ranges.val[i].start.val = denseOffset slots db.movie_companies.val i at hf
        simpa only [rangeRows, List.getElem_take, List.getElem_drop, hf] using hget
    · rw [if_neg hm]
      have hh : denseWeight slots db.movie_companies.val i = 0 := if_neg hm
      have hnil : rangeRows index.companies index.ranges.val[i].start.val index.ranges.val[i].end.val = [] := by
        apply List.length_eq_zero_iff.mp
        rw [rangeRows_length index.companies hlv]
        change _ = denseOffset slots db.movie_companies.val i at hf
        change _ = denseOffset slots db.movie_companies.val (i + 1) at hl
        omega
      simp [hnil]
  · have hir : ¬ i < index.ranges.val.length := by simpa only [hRanges.1] using hi
    rw [dif_neg hir, hcast, if_neg]
    intro hm
    obtain ⟨t, ht, hslot⟩ := List.mem_map.mp hm
    exact hi (hslot ▸ hs t ht)

theorem dense_build_spec (db : CompactDb) (hcap : db.movie_companies.val.length < U32.max)
    (size : Nat) (hs : ∀ t ∈ eligibleTitles db.titles.val, denseSlot t.1 < size)
    (marked : alloc.vec.Vec U32)
    (hm : MarkedTitles size ((eligibleTitles db.titles.val).map fun t => denseSlot t.1) marked) :
    denseBuildRanges db.movie_companies marked ⦃ found =>
      ∀ idx, found = some idx → DenseMatches db idx ⦄ := by
  unfold denseBuildRanges
  step with dense_count_companies db.movie_companies marked size _ hm hcap as ⟨counts, hc⟩
  have hsize : counts.len.val = size := hc.1
  have hc' : DenseCounts counts.len.val ((eligibleTitles db.titles.val).map fun t => denseSlot t.1)
      db.movie_companies.val counts := by simpa only [hsize] using hc
  step with dense_ranges _ _ counts.len counts hc' hcap as ⟨cursors, total, ranges, ht, hr, hcur⟩
  simp only [lift, bind_tc_ok]
  step with dense_zero_payloads as ⟨values, hv⟩
  have hcur' : DenseCursors ((eligibleTitles db.titles.val).map fun t => denseSlot t.1)
      db.movie_companies.val size size cursors := by simpa only [hsize] using hcur
  have hv' : values.val.length = denseOffset ((eligibleTitles db.titles.val).map fun t => denseSlot t.1)
      db.movie_companies.val size := by
    rw [hv, List.length_replicate, U32.cast_Usize_val_eq, ht, hsize]
  step with dense_scatter db.movie_companies _ size cursors hcur' values hv' hcap as ⟨payloads, hp⟩
  intro idx he
  cases he
  exact dense_matches db size _ hs hm.2.1 (by simpa only [hsize] using hr) hp

end JoblightCompactRowQ30_optimized
