import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.DenseCount

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_optimized_compact_q30
open optimized.compact.q30

namespace JoblightCompactRowQ30_optimized

set_option maxHeartbeats 2000000

private theorem dense_cursors_step (size : Nat) (pos : Vec U32)
    (rows before : List (Nat × I32)) (slot : Usize) (id : I32) (old next : U32)
    (hrep : DenseCursorsRep size pos rows before)
    (hold : pos.val[slot.val]? = some old) (hnext : next.val = old.val + 1)
    (hcount : 0 < (payloads rows slot.val).length) :
    DenseCursorsRep size (pos.set slot next) rows (before ++ [(slot.val, id)]) := by
  refine ⟨by simpa [Vec.set] using hrep.1, ?_⟩
  intro j hj
  obtain ⟨p, hp, hv⟩ := hrep.2 j hj
  by_cases hslotj : slot.val = j
  · subst j
    have hpold : p = old := Option.some.inj (hp.symm.trans hold)
    subst p
    have hin := (List.getElem?_eq_some_iff.mp hold).1
    refine ⟨next, by simp [Vec.set, hin], ?_⟩
    simp only [denseCursor, if_neg (Nat.ne_of_gt hcount)] at hv ⊢
    rw [payloads_append_row]
    simp only [reduceIte]
    omega
  · refine ⟨p, by simpa [Vec.set, List.getElem?_set, hslotj] using hp, ?_⟩
    simpa [denseCursor, payloads_append_row, hslotj] using hv

/-- Dense scattering fills each interval with its company payloads in input order. -/
theorem dense_scatter_spec (companies : Vec KeyRow) (titles : List Nat) (size : Nat)
    (pos : Vec U32) (values : Vec I32) (hslots : ∀ j ∈ titles, j < size)
    (hcap : companies.val.length < U32.max)
    (hpos : DenseCursorsRep size pos (denseRows titles companies.val) [])
    (hvalues : values.val = List.replicate
      (packedPayloads (denseRows titles companies.val) (List.range size)).length 0#i32) :
    DenseTitleIndex.new_loop4 { start := 0#usize, «end» := companies.len } companies pos values
      ⦃ out => out.val = packedPayloads (denseRows titles companies.val) (List.range size) ⦄ := by
  let rows := denseRows titles companies.val
  let keys := List.range size
  have hn : keys.Nodup := List.nodup_range
  have hpacked : (packedPayloads rows keys).length ≤ companies.val.length := by
    simp only [packedPayloads, List.length_flatMap]
    exact (sum_payload_counts_le rows keys hn).trans (denseRows_length titles companies.val)
  unfold DenseTitleIndex.new_loop4
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, pos, values⟩ =>
      iter.end = companies.len ∧ iter.start ≤ iter.end ∧
      DenseCursorsRep size pos rows (denseRows titles (companies.val.take iter.start.val)) ∧
      values.val = scatterState keys (denseRows titles (companies.val.take iter.start.val))
        (denseRows titles (companies.val.drop iter.start.val)))
    (measure := fun (iter, _, _) => iter.end.val - iter.start.val)
  · rintro ⟨iter, pos, values⟩ ⟨hend, hstart, hrep, hvals⟩
    dsimp only
    unfold DenseTitleIndex.new_loop4.body
    step
    split
    · simp only [WP.spec_ok]
      have hstop : iter.start.val = companies.val.length := by grind
      simpa [hstop, denseRows, scatterState_empty_after] using hvals
    next i =>
      simp at o_post1
      step as ⟨movie, id, hrow⟩
      let slot := IScalar.hcast .Usize movie
      let before := denseRows titles (companies.val.take iter.start.val)
      let after := denseRows titles (companies.val.drop iter1.start.val)
      have hcurrent : companies.val[iter.start.val]? = some (movie, id) := by grind
      have hin := (List.getElem?_eq_some_iff.mp hcurrent).1
      have htake : companies.val.take iter1.start.val =
          companies.val.take iter.start.val ++ [(movie, id)] := by
        rw [o_post1.2.2, List.take_add_one, hcurrent]
        rfl
      have hdrop : companies.val.drop iter.start.val =
          [(movie, id)] ++ companies.val.drop iter1.start.val := by
        rw [List.drop_eq_getElem_cons hin, o_post1.2.2]
        simp [(List.getElem?_eq_some_iff.mp hcurrent).2]
      have hsplit : before ++ denseRows titles (companies.val.drop iter.start.val) = rows := by
        simp only [before, rows, ← denseRows_append, List.take_append_drop]
      have hparts :
          denseRows titles (companies.val.take iter1.start.val) =
            before ++ denseRows titles [(movie, id)] ∧
          denseRows titles (companies.val.drop iter.start.val) =
            denseRows titles [(movie, id)] ++ after := by
        constructor
        · rw [htake, denseRows_append]
        · rw [hdrop, denseRows_append]
      have hskip (hm : slot.val ∉ titles) :
          DenseCursorsRep size pos rows (denseRows titles (companies.val.take iter1.start.val)) ∧
          values.val = scatterState keys (denseRows titles (companies.val.take iter1.start.val))
            (denseRows titles (companies.val.drop iter1.start.val)) := by
        have hnone : denseRows titles [(movie, id)] = [] := by
          have h : denseKey movie ∉ titles := hm
          simp [denseRows, h]
        rw [hnone, List.append_nil, List.nil_append] at hparts
        exact ⟨by simpa only [hparts.1] using hrep, by simpa only [hparts.1, hparts.2] using hvals⟩
      have hsome (hm : slot.val ∈ titles) :
          denseRows titles (companies.val.take iter1.start.val) = before ++ [(slot.val, id)] ∧
          denseRows titles (companies.val.drop iter.start.val) = (slot.val, id) :: after := by
        have hone : denseRows titles [(movie, id)] = [(slot.val, id)] := by
          have h : denseKey movie ∈ titles := hm
          simp only [denseRows, List.filterMap_cons, if_pos h, List.filterMap_nil]
          rfl
        simpa only [hone, List.singleton_append] using hparts
      have hprefix (hm : slot.val ∈ titles) :
          (payloads before slot.val).length < (payloads rows slot.val).length := by
        rw [← hsplit, (hsome hm).2, payloads_append]
        simp only [payloads, List.filterMap_cons, reduceIte, List.length_append, List.length_cons]
        omega
      simp only [lift, bind_tc_ok]
      split
      next hkey =>
        have hslot : slot.val < size := by
          have hlen := hrep.1
          scalar_tac
        obtain ⟨old, hold, holdval⟩ := hrep.2 slot.val hslot
        have hlookup : pos.index_usize slot = ok old := by simp [Vec.index_usize, hold]
        rw [hlookup, bind_tc_ok]
        split
        next hnonzero =>
          have hcount : 0 < (payloads rows slot.val).length := by
            by_contra! hz
            have he : (payloads rows slot.val).length = 0 := by omega
            rw [denseCursor, if_pos he] at holdval
            scalar_tac
          have hm : slot.val ∈ titles := by
            by_contra hm
            have he : payloads rows slot.val = [] := denseRows_payloads_absent _ _ _ hm
            simp [he] at hcount
          obtain ⟨htake', hdrop'⟩ := hsome hm
          have hkey' : keys[slot.val]? = some slot.val := List.getElem?_range hslot
          have hp := hprefix hm
          have hoff : old.val = baseOffset rows keys slot.val +
              (payloads before slot.val).length + 1 := by
            simpa [denseCursor, keys, Nat.ne_of_gt hcount] using holdval
          have hlen : values.val.length = (packedPayloads rows keys).length := by
            rw [hvals, scatterState_length, hsplit]
          have hb : old.val - 1 < values.val.length := by
            have hgroup := baseOffset_payload_bound rows keys hkey'
            omega
          have hwidth : old.val + 1 ≤ U32.max := by omega
          step as ⟨offset, hoffset⟩
          have hindex : (UScalar.cast .Usize offset).val = old.val - 1 := by
            rw [U32.cast_Usize_val_eq]
            scalar_tac
          step as ⟨value, backValues, hvalue, hbackValues⟩
          step as ⟨next, hnext⟩
          have hslotBound : slot.val < pos.val.length := by rw [hrep.1]; exact hslot
          step as ⟨cursor, backPos, hcursor, hbackPos⟩
          rw [hbackValues, hbackPos]
          refine ⟨by grind, by grind, ?_, ?_, by grind⟩
          · rw [htake']
            exact dense_cursors_step size pos rows before slot id old next hrep hold
              (by scalar_tac) hcount
          · simp only [Vec.set]
            have hfull : before ++ (slot.val, id) :: after = rows := by rwa [← hdrop']
            have hstate := scatterState_step keys hn before (slot.val, id) after slot.val hkey'
            rw [hfull] at hstate
            rw [htake', hstate, ← hdrop', ← hvals, hindex, hoff]
            simp
        next hzero =>
          have hm : slot.val ∉ titles := by
            intro hm
            have hcount : 0 < (payloads rows slot.val).length := by have := hprefix hm; omega
            rw [denseCursor, if_neg (Nat.ne_of_gt hcount)] at holdval
            scalar_tac
          simp only [WP.spec_ok]
          exact ⟨by grind, by grind, (hskip hm).1, (hskip hm).2, by grind⟩
      next hkey =>
        have hm : slot.val ∉ titles := by
          intro hm
          have hslot := hslots slot.val hm
          have hlen := hrep.1
          scalar_tac
        simp only [WP.spec_ok]
        exact ⟨by grind, by grind, (hskip hm).1, (hskip hm).2, by grind⟩
  · refine ⟨rfl, by scalar_tac, ?_, ?_⟩
    · simpa [denseRows, rows] using hpos
    · simpa [scatterState_empty_before, denseRows, rows, keys] using hvalues

end JoblightCompactRowQ30_optimized
