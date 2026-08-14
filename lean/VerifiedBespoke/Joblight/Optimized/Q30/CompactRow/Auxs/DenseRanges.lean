import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.DenseCount

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_optimized_compact_q30
open optimized.compact.q30

namespace JoblightCompactRowQ30_optimized

set_option maxHeartbeats 2000000

/-- The constructed range endpoints are the offsets in the packed company vector. -/
def DenseRangesRep (size upto : Nat) (rows : List (Nat × I32)) (ranges : Vec CompanyRange) : Prop :=
  ranges.val.length = upto ∧ ∀ j range, ranges.val[j]? = some range →
    range.start.val = baseOffset rows (List.range size) j ∧
    range.end.val = range.start.val + (payloads rows j).length

theorem densePacked_length_le (size : Nat) (rows : List (Nat × I32)) :
    (packedPayloads rows (List.range size)).length ≤ rows.length := by
  simpa only [packedPayloads, List.length_flatMap] using
    sum_payload_counts_le rows (List.range size) List.nodup_range

private theorem dense_ranges_push (size i : Nat) (rows : List (Nat × I32))
    (ranges ranges1 : Vec CompanyRange) (start stop : U32)
    (hrep : DenseRangesRep size i rows ranges)
    (hvals : ranges1.val = ranges.val ++ [{ start := start, «end» := stop }])
    (hstart : start.val = baseOffset rows (List.range size) i)
    (hstop : stop.val = start.val + (payloads rows i).length) :
    DenseRangesRep size (i + 1) rows ranges1 := by
  refine ⟨by simp [hvals, hrep.1], ?_⟩
  intro j range hget
  have hj := (List.getElem?_eq_some_iff.mp hget).1
  simp only [hvals, List.length_append, List.length_singleton, hrep.1] at hj
  rw [hvals] at hget
  by_cases hlt : j < i
  · rw [List.getElem?_append_left (by simpa only [hrep.1] using hlt)] at hget
    exact hrep.2 j range hget
  · have he : j = i := by omega
    subst j
    rw [List.getElem?_append_right (by rw [hrep.1]), hrep.1, Nat.sub_self] at hget
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst range
    exact ⟨hstart, hstop⟩

private def DensePrefixRep (size i : Nat) (positions : Vec U32)
    (titles : List Nat) (rows : List (Nat × I32)) : Prop :=
  positions.val.length = size ∧ ∀ j, j < size → ∃ v,
    positions.val[j]? = some v ∧ v.val =
      if j < i then denseCursor size rows [] j else denseCount titles rows j

private theorem dense_prefix_set (size : Nat) (slot : Usize) (pos : Vec U32) (cursor : U32)
    (titles : List Nat) (rows : List (Nat × I32)) (hslot : slot.val < size)
    (hrep : DensePrefixRep size slot.val pos titles rows)
    (hcursor : cursor.val = denseCursor size rows [] slot.val) :
    DensePrefixRep size (slot.val + 1) (pos.set slot cursor) titles rows := by
  refine ⟨by simpa [Vec.set] using hrep.1, ?_⟩
  intro j hj
  have hi : slot.val < pos.val.length := by rw [hrep.1]; exact hslot
  by_cases he : slot.val = j
  · subst j
    simp only [Nat.lt_succ_self, if_true]
    exact ⟨cursor, by simp [Vec.set, hi], hcursor⟩
  · obtain ⟨v, hv, hval⟩ := hrep.2 j hj
    have hj' : j < slot.val + 1 ↔ j < slot.val := by omega
    exact ⟨v, by simpa only [Vec.set, List.getElem?_set, if_neg he] using hv,
      by simpa only [hj'] using hval⟩

@[step]
theorem dense_ranges_spec (companies : List KeyRow) (size : Nat) (positions : Vec U32)
    (titles : List Nat)
    (hcounts : DenseCountsRep size positions titles (denseRows titles companies))
    (hcap : companies.length < U32.max) :
    DenseTitleIndex.new_loop2 { start := 0#usize, «end» := positions.len }
      positions 0#u32 (Vec.new CompanyRange) ⦃ result =>
        DenseCursorsRep size result.1 (denseRows titles companies) [] ∧
        result.2.1.val = (packedPayloads (denseRows titles companies) (List.range size)).length ∧
        DenseRangesRep size size (denseRows titles companies) result.2.2 ⦄ := by
  let rows := denseRows titles companies
  let keys := List.range size
  have htotal : (packedPayloads rows keys).length < U32.max :=
    ((densePacked_length_le size rows).trans (denseRows_length titles companies)).trans_lt hcap
  unfold DenseTitleIndex.new_loop2
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, pos, stop, ranges⟩ => iter.end = positions.len ∧ iter.start ≤ iter.end ∧
      DensePrefixRep size iter.start.val pos titles rows ∧
      stop.val = baseOffset rows keys iter.start.val ∧
      DenseRangesRep size iter.start.val rows ranges)
    (measure := fun (iter, _, _, _) => iter.end.val - iter.start.val)
  · rintro ⟨iter, pos, stop, ranges⟩ ⟨hend, hstart, hpos, hstop, hranges⟩
    dsimp only
    unfold DenseTitleIndex.new_loop2.body
    step
    split
    · simp only [WP.spec_ok]
      have hlen := hcounts.1
      have he : iter.start.val = size := by grind
      refine ⟨⟨hpos.1, ?_⟩, ?_, by simpa only [he] using hranges⟩
      · intro j hj
        obtain ⟨v, hv, hv'⟩ := hpos.2 j hj
        exact ⟨v, hv, by simpa only [he, if_pos hj] using hv'⟩
      · simpa [he, baseOffset, keys] using hstop
    next slot =>
      simp at o_post1
      have hlen := hcounts.1
      have hslot : slot.val < size := by grind
      have hstep : iter1.start.val = slot.val + 1 := by grind
      have hiter : iter.start.val = slot.val := by grind
      have hpos' : DensePrefixRep size slot.val pos titles rows := by simpa only [hiter] using hpos
      obtain ⟨count, hcount, hcountval⟩ := hpos'.2 slot.val hslot
      simp only [Nat.lt_irrefl, if_false] at hcountval
      have hlookup : pos.index_usize slot = ok count := by simp [Vec.index_usize, hcount]
      rw [hlookup, bind_tc_ok]
      let width := (payloads rows slot.val).length
      have hwidth : count.val - 1 = width := by
        rw [hcountval]
        exact denseCount_sub_one titles companies slot.val
      have hbase : stop.val = baseOffset rows keys slot.val := by simpa only [hiter] using hstop
      have hget : keys[slot.val]? = some slot.val := List.getElem?_range hslot
      have hbound : stop.val + width ≤ (packedPayloads rows keys).length := by
        rw [hbase]
        exact baseOffset_payload_bound rows keys hget
      have hnewbase : baseOffset rows keys iter1.start.val = stop.val + width := by
        rw [hstep, baseOffset_succ rows keys hget, hbase]
      apply WP.spec_bind
        (Pₘ := fun result : Vec U32 × U32 => ∃ cursor : U32,
          result.1 = pos.set slot cursor ∧ result.2.val = stop.val + width ∧
          cursor.val = denseCursor size rows [] slot.val)
      · split
        next hnonempty =>
          have hposIdx : slot.val < pos.val.length := by rw [hpos.1]; exact hslot
          change (1#u32).val < count.val at hnonempty
          have hone : (1#u32).val = 1 := by simp
          have hsub : (1#u32).val ≤ count.val := by omega
          have hpositive : 0 < width := by omega
          step as ⟨w, hw⟩
          have hw' : w.val = width := by omega
          have hnewcap : stop.val + w.val ≤ U32.max := by omega
          step as ⟨end1, hend1⟩
          have hcursorcap : stop.val + 1 ≤ U32.max := by omega
          step as ⟨cursor, hcursor⟩
          step as ⟨old, back, hold, hback⟩
          refine ⟨cursor, by rw [hback], by omega, ?_⟩
          have hne : (payloads rows slot.val).length ≠ 0 := by exact Nat.ne_of_gt hpositive
          rw [hcursor, hbase]
          simp only [denseCursor, if_neg hne, payloads_nil, List.length_nil, Nat.add_zero, keys]
        next hempty =>
          have hposIdx : slot.val < pos.val.length := by rw [hpos.1]; exact hslot
          change ¬ (1#u32).val < count.val at hempty
          have hone : (1#u32).val = 1 := by simp
          have hz : (payloads rows slot.val).length = 0 := by
            change width = 0
            omega
          step as ⟨old, back, hold, hback⟩
          exact ⟨0#u32, by rw [hback], by simp [width, hz], by simp [denseCursor, hz]⟩
      · rintro ⟨pos1, end1⟩ ⟨cursor, rfl, he, hc⟩
        dsimp only at he
        have hcur := dense_prefix_set size slot pos cursor titles rows hslot hpos' hc
        have hpush : ranges.val.length < Usize.max := by
          rw [hranges.1, hiter]
          have hm : positions.val.length ≤ Usize.max := positions.property
          omega
        step as ⟨ranges1, hranges1⟩
        refine ⟨by grind, by grind, ?_, he.trans hnewbase.symm, ?_, by grind⟩
        · simpa only [hstep] using hcur
        · rw [hstep]
          exact dense_ranges_push size slot.val rows ranges ranges1 stop end1
            (by simpa only [hiter] using hranges) hranges1 hbase he
  · refine ⟨rfl, by scalar_tac, ?_, ?_, ?_⟩
    · simpa [DensePrefixRep, DenseCountsRep, rows] using hcounts
    · simp [baseOffset, packedPayloads]
    · simp [DenseRangesRep]

end JoblightCompactRowQ30_optimized
