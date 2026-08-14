import VerifiedBespoke.Joblight.SortMerge.Q1.FullRow.Auxs.Runs

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_sort_merge_q1.sort_merge

open core.ops.range core.iter.range core.slice.index

namespace JoblightSortMergeQ1

abbrev KeyRow := SortRow

abbrev keyLE := rowLE

/-- Half-open slice used only in proof invariants. -/
def segment {α : Type} (xs : List α) (lo hi : Nat) : List α :=
  (xs.drop lo).take (hi - lo)

@[simp] theorem segment_self {α : Type} (xs : List α) (i : Nat) :
    segment xs i i = [] := by simp [segment]

theorem segment_cons {α : Type} (xs : List α) (lo hi : Nat)
    (hlo : lo < hi) (hhi : hi ≤ xs.length) :
    segment xs lo hi = xs[lo] :: segment xs (lo + 1) hi := by
  have h : lo < xs.length := by omega
  unfold segment
  rw [List.drop_eq_getElem_cons h]
  have hn : hi - lo = (hi - (lo + 1)) + 1 := by omega
  rw [hn, List.take_succ_cons]

theorem take_set_succ {α : Type} (xs : List α) (i : Nat) (x : α)
    (hi : i < xs.length) :
    (xs.set i x).take (i + 1) = xs.take i ++ [x] := by
  rw [List.take_add_one, List.take_set_of_le (by omega)]
  simp [List.getElem?_set_self hi]

/-- The unconsumed portions of the two input runs. -/
def mergeRemaining (xs : List KeyRow) (left mid right stop : Nat) : List KeyRow :=
  (segment xs left mid).merge (segment xs right stop) keyLE

theorem mergeRemaining_left (xs : List KeyRow) (left mid right stop : Nat)
    (hl : left < mid) (hm : mid ≤ xs.length) (hr : right ≤ stop)
    (he : stop ≤ xs.length)
    (hchoose : right = stop ∨
      ∃ h : right < xs.length, xs[left].1.val ≤ (xs[right]'h).1.val) :
    mergeRemaining xs left mid right stop =
      xs[left] :: mergeRemaining xs (left + 1) mid right stop := by
  unfold mergeRemaining
  rw [segment_cons xs left mid hl hm]
  rcases hchoose with rfl | ⟨h, hle⟩
  · simp
  · by_cases hlt : right < stop
    · rw [segment_cons xs right stop hlt he]
      rw [List.cons_merge_cons_pos keyLE _ _ (by simpa [keyLE, rowLE] using hle)]
    · have : right = stop := by omega
      subst right
      simp

theorem mergeRemaining_right (xs : List KeyRow) (left mid right stop : Nat)
    (hl : left ≤ mid) (hm : mid ≤ xs.length) (hr : right < stop)
    (he : stop ≤ xs.length)
    (hchoose : left = mid ∨
      ∃ h : left < xs.length, ¬ (xs[left]'h).1.val ≤ xs[right].1.val) :
    mergeRemaining xs left mid right stop =
      xs[right] :: mergeRemaining xs left mid (right + 1) stop := by
  unfold mergeRemaining
  rw [segment_cons xs right stop hr he]
  rcases hchoose with rfl | ⟨h, hle⟩
  · simp
  · by_cases hlt : left < mid
    · rw [segment_cons xs left mid hlt hm]
      rw [List.cons_merge_cons_neg keyLE _ _ (by simpa [keyLE, rowLE] using hle)]
    · have : left = mid := by omega
      subst left
      simp

/-- The initial copy for bottom-up merge sort returns an exact copy. -/
@[step]
theorem sort_copy_spec (rows : Vec KeyRow) :
    merge.sort_by_movie_id_loop0 { start := 0#usize, «end» := rows.len }
      rows (Vec.new _) ⦃ buffer => buffer.val = rows.val ⦄ := by
  simpa only [merge.sort_by_movie_id_loop0, List.filterMap_some] using
    collect_spec rows some (merge.sort_by_movie_id_loop0.body rows) (by intros; rfl)

theorem merge_frame_write (buf : List KeyRow) (out stop : Nat) (x : KeyRow)
    (rest : List KeyRow) (ho : out < stop) (hs : stop ≤ buf.length) :
    (buf.set out x).take (out + 1) ++ rest ++ (buf.set out x).drop stop =
      buf.take out ++ (x :: rest) ++ buf.drop stop := by
  rw [take_set_succ buf out x (by omega), List.drop_set_of_lt ho]
  simp only [List.append_assoc, List.singleton_append]

private def MergeRunsPost (rows buffer : Vec KeyRow) (start mid stop : Usize)
    (res : Vec KeyRow) : Prop :=
  res.val.length = rows.val.length ∧
    res.val = buffer.val.take start.val ++
      mergeRemaining rows.val start.val mid.val mid.val stop.val ++ buffer.val.drop stop.val

private def MergeRunsInv (rows buffer : Vec KeyRow) (start mid stop : Usize) :
    Vec KeyRow × Usize × Usize × Usize → Prop :=
  fun (state : Vec KeyRow × Usize × Usize × Usize) =>
      let ⟨buf, left, right, out⟩ := state;
      left.val ≤ mid.val ∧ mid.val ≤ right.val ∧ right.val ≤ stop.val ∧
      out.val ≤ stop.val ∧ out.val + (mid.val - left.val) + (stop.val - right.val) = stop.val ∧
      buf.val.length = rows.val.length ∧
      buf.val.take out.val ++ mergeRemaining rows.val left.val mid.val right.val stop.val ++
        buf.val.drop stop.val = buffer.val.take start.val ++
        mergeRemaining rows.val start.val mid.val mid.val stop.val ++ buffer.val.drop stop.val

/-- The imperative inner merge computes the library merge of its two input runs,
while retaining the buffer outside the written interval. -/
@[step]
theorem merge_runs_spec (rows buffer : Vec KeyRow) (start mid stop : Usize)
    (hs : start.val ≤ mid.val) (hm : mid.val ≤ stop.val)
    (he : stop.val ≤ rows.val.length) (hb : buffer.val.length = rows.val.length) :
    merge.sort_by_movie_id_loop1_loop0_loop0 rows buffer mid stop start mid start ⦃ res =>
      res.val.length = rows.val.length ∧
      res.val = buffer.val.take start.val ++
        mergeRemaining rows.val start.val mid.val mid.val stop.val ++
        buffer.val.drop stop.val ⦄ := by
  change merge.sort_by_movie_id_loop1_loop0_loop0 rows buffer mid stop start mid start
    ⦃ MergeRunsPost rows buffer start mid stop ⦄
  unfold merge.sort_by_movie_id_loop1_loop0_loop0
  apply loop.spec_decr_nat (β := Vec KeyRow)
    (inv := MergeRunsInv rows buffer start mid stop)
    (measure := fun (_, _, _, out) => stop.val - out.val)
  · rintro ⟨buf, left, right, out⟩ ⟨hl, hmr, hr, ho, hcount, hlen, hframe⟩
    dsimp only
    unfold merge.sort_by_movie_id_loop1_loop0_loop0.body
    split
    next hout =>
      split
      next hleft =>
        split
        next hright =>
          step as ⟨p, hp⟩
          step as ⟨x, hold, hback⟩
          rcases x with ⟨old, back⟩
          dsimp only at hback ⊢
          rw [hback]
          step as ⟨left1, hleft1⟩
          step as ⟨out1, hout1⟩
          refine ⟨?_, by scalar_tac⟩
          refine ⟨by scalar_tac, hmr, hr, by scalar_tac, by scalar_tac,
            by simpa using hlen, ?_⟩
          rw [hout1, hleft1]
          change (buf.val.set out.val p).take (out.val + 1) ++ _ ++
            (buf.val.set out.val p).drop stop.val = _
          rw [merge_frame_write buf.val out.val stop.val p _ (by scalar_tac) (by omega)]
          rw [hp, ← mergeRemaining_left rows.val left.val mid.val right.val stop.val
            (by scalar_tac) (by omega) hr he (Or.inl (by scalar_tac))]
          exact hframe
        next hright =>
          have hli : left.val < rows.val.length := by scalar_tac
          have hri : right.val < rows.val.length := by scalar_tac
          step as ⟨p, hp⟩
          rcases p with ⟨lk, lv⟩
          step as ⟨q, hq⟩
          rcases q with ⟨rk, rv⟩
          change (do
            let (buffer1, left1, right1) ← if lk ≤ rk then do
              let (_, back) ← buf.index_mut_usize out
              let l ← left + 1#usize
              ok (back (lk, lv), l, right)
            else do
              let (_, back) ← buf.index_mut_usize out
              let r ← right + 1#usize
              ok (back (rk, rv), left, r)
            let o ← out + 1#usize
            ok (cont (buffer1, left1, right1, o))) ⦃ _ ⦄
          split
          next hchoose =>
            step as ⟨x, hold, hback⟩
            rcases x with ⟨old, back⟩
            dsimp only at hback ⊢
            rw [hback]
            step as ⟨left1, hleft1⟩
            step as ⟨out1, hout1⟩
            refine ⟨?_, by scalar_tac⟩
            refine ⟨by scalar_tac, hmr, hr, by scalar_tac, by scalar_tac,
              by simpa using hlen, ?_⟩
            rw [hout1, hleft1]
            change (buf.val.set out.val (lk, lv)).take (out.val + 1) ++ _ ++
              (buf.val.set out.val (lk, lv)).drop stop.val = _
            rw [merge_frame_write buf.val out.val stop.val (lk, lv) _
              (by scalar_tac) (by omega)]
            have hc : rows.val[left.val].1.val ≤ rows.val[right.val].1.val := by
              simpa only [← hp, ← hq] using (show lk.val ≤ rk.val by scalar_tac)
            rw [hp, ← mergeRemaining_left rows.val left.val mid.val right.val stop.val
              (by scalar_tac) (by omega) hr he (Or.inr ⟨by scalar_tac, hc⟩)]
            exact hframe
          next hchoose =>
            step as ⟨x, hold, hback⟩
            rcases x with ⟨old, back⟩
            dsimp only at hback ⊢
            rw [hback]
            step as ⟨right1, hright1⟩
            step as ⟨out1, hout1⟩
            refine ⟨?_, by scalar_tac⟩
            refine ⟨hl, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac,
              by simpa using hlen, ?_⟩
            rw [hout1, hright1]
            change (buf.val.set out.val (rk, rv)).take (out.val + 1) ++ _ ++
              (buf.val.set out.val (rk, rv)).drop stop.val = _
            rw [merge_frame_write buf.val out.val stop.val (rk, rv) _
              (by scalar_tac) (by omega)]
            have hc : ¬ rows.val[left.val].1.val ≤ rows.val[right.val].1.val := by
              simpa only [← hp, ← hq] using (show ¬ lk.val ≤ rk.val by scalar_tac)
            rw [hq, ← mergeRemaining_right rows.val left.val mid.val right.val stop.val
              hl (by omega) (by scalar_tac) he (Or.inr ⟨by scalar_tac, hc⟩)]
            exact hframe
      next hleft =>
        step as ⟨p, hp⟩
        step as ⟨x, hold, hback⟩
        rcases x with ⟨old, back⟩
        dsimp only at hback ⊢
        rw [hback]
        step as ⟨right1, hright1⟩
        step as ⟨out1, hout1⟩
        refine ⟨?_, by scalar_tac⟩
        refine ⟨hl, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac,
          by simpa using hlen, ?_⟩
        rw [hout1, hright1]
        change (buf.val.set out.val p).take (out.val + 1) ++ _ ++
          (buf.val.set out.val p).drop stop.val = _
        rw [merge_frame_write buf.val out.val stop.val p _ (by scalar_tac) (by omega)]
        rw [hp, ← mergeRemaining_right rows.val left.val mid.val right.val stop.val
          hl (by omega) (by scalar_tac) he (Or.inl (by scalar_tac))]
        exact hframe
    next hout =>
      change MergeRunsPost rows buffer start mid stop buf
      unfold MergeRunsPost
      have hlo : left.val = mid.val := by scalar_tac
      have hro : right.val = stop.val := by scalar_tac
      have hoo : out.val = stop.val := by scalar_tac
      refine ⟨hlen, ?_⟩
      simpa only [hlo, hro, hoo, mergeRemaining, segment_self,
        List.nil_merge, List.append_nil, List.take_append_drop] using hframe
  · exact ⟨hs, le_rfl, hm, by omega, by omega, hb, rfl⟩

/-- Copying the completed merge buffer back preserves every row exactly. -/
@[step]
theorem sort_copy_back_spec (rows buffer : Vec KeyRow)
    (hlen : rows.val.length = buffer.val.length) :
    merge.sort_by_movie_id_loop1_loop1 { start := 0#usize, «end» := rows.len }
      rows buffer ⦃ res => res.val = buffer.val ⦄ := by
  unfold merge.sort_by_movie_id_loop1_loop1
  apply loop.spec_decr_nat
    (inv := fun (state : Range Usize × Vec KeyRow) =>
      let (iter, acc) := state
      iter.end = rows.length ∧ iter.start ≤ iter.end ∧
      acc.val.length = rows.val.length ∧
      ∀ j, j < iter.start.val → acc.val[j]? = buffer.val[j]?)
    (measure := fun (iter, _) => iter.end - iter.start)
  · rintro ⟨iter, acc⟩ ⟨hend, hstart, hacc, hall⟩
    dsimp only
    unfold merge.sort_by_movie_id_loop1_loop1.body
    step
    split
    · simp only [WP.spec_ok]
      apply List.ext_getElem?
      intro j
      by_cases hj : j < acc.val.length
      · exact hall j (by grind)
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    next i =>
      simp at o_post1
      step as ⟨p, hp⟩
      step as ⟨old, back, hold, hback⟩
      rw [hback]
      refine ⟨by grind, by grind, by simpa using hacc, ?_, by grind⟩
      intro j hj
      have hi : i.val = iter.start.val := by grind
      have hib : i.val < buffer.val.length := by grind
      have hia : i.val < acc.val.length := by grind
      by_cases hji : j = i.val
      · subst j
        change (acc.val.set i.val p)[i.val]? = buffer.val[i.val]?
        rw [List.getElem?_set_self hia, hp, List.getElem?_eq_getElem hib]
      · rw [show (acc.set i p).val = acc.val.set i.val p by rfl,
          List.getElem?_set_ne (Ne.symm hji)]
        exact hall j (by grind)
  · simp

theorem segment_clip (xs : List KeyRow) (start width : Nat) :
    segment xs start (min (start + width) xs.length) = (xs.drop start).take width := by
  unfold segment
  apply List.take_eq_take_iff.mpr
  simp only [List.length_drop]
  omega

theorem drop_clip (xs : List KeyRow) (start width : Nat) :
    xs.drop (min (start + width) xs.length) = (xs.drop start).drop width := by
  rw [List.drop_drop]
  exact List.drop_eq_drop_min.symm

theorem mergePass_segment (xs : List KeyRow) (start mid stop width : Nat)
    (hw : 0 < width) (hm : mid = min (start + width) xs.length)
    (he : stop = min (mid + width) xs.length) :
    mergePass width (xs.drop start) =
      mergeRemaining xs start mid mid stop ++ mergePass width (xs.drop stop) := by
  rw [mergePass_unfold width _ hw]
  unfold mergeRemaining
  have hs1 := segment_clip xs start width
  rw [← hm] at hs1
  have hs2 := segment_clip xs mid width
  rw [← he] at hs2
  rw [hs1, hs2]
  have hd : xs.drop stop = xs.drop (start + (width + width)) := by
    apply List.drop_eq_drop_iff.mpr
    omega
  rw [hd, hm, drop_clip, List.drop_drop, List.drop_drop]

private def SortPassInv (rows : Vec KeyRow) (width : Usize) :
    Vec KeyRow × Usize → Prop := fun (buf, start) =>
  start.val ≤ rows.val.length ∧ buf.val.length = rows.val.length ∧
  buf.val.take start.val ++ mergePass width.val (rows.val.drop start.val) =
    mergePass width.val rows.val

/-- Bounds-safe clipped addition, matching the extracted run-boundary calculation. -/
private theorem clipped_add_spec (len start width remaining : Usize)
    (hs : start.val ≤ len.val) (hr : remaining.val = len.val - start.val) :
    (if width < remaining then start + width else ok len) ⦃ stop =>
      stop.val = min (start.val + width.val) len.val ⦄ := by
  split
  · step
    scalar_tac
  · simp only [WP.spec_ok]
    scalar_tac

/-- A complete imperative pass computes the list-level merge pass. -/
@[step]
theorem sort_pass_spec (rows buffer : Vec KeyRow) (width : Usize)
    (hw : 0 < width.val) (hb : buffer.val.length = rows.val.length) :
    merge.sort_by_movie_id_loop1_loop0 rows rows.len buffer width 0#usize ⦃ res =>
      res.val.length = rows.val.length ∧ res.val = mergePass width.val rows.val ⦄ := by
  unfold merge.sort_by_movie_id_loop1_loop0
  apply loop.spec_decr_nat
    (inv := SortPassInv rows width)
    (measure := fun (_, start) => rows.val.length - start.val)
  · rintro ⟨buf, start⟩ ⟨hs, hlen, hprefix⟩
    dsimp only
    unfold merge.sort_by_movie_id_loop1_loop0.body
    split
    next hstart =>
      step as ⟨remaining, hremaining⟩
      step with clipped_add_spec rows.len start width remaining (by scalar_tac) hremaining
        as ⟨mid, hm⟩
      step as ⟨remaining1, hremaining1⟩
      step with clipped_add_spec rows.len mid width remaining1 (by scalar_tac) hremaining1
        as ⟨stop, he⟩
      have hm' : mid.val = min (start.val + width.val) rows.val.length := by simpa using hm
      have he' : stop.val = min (mid.val + width.val) rows.val.length := by simpa using he
      have hsm : start.val ≤ mid.val := by scalar_tac
      have hme : mid.val ≤ stop.val := by scalar_tac
      have hstop : stop.val ≤ rows.val.length := by scalar_tac
      step with merge_runs_spec rows buf start mid stop hsm hme hstop hlen
        as ⟨buf1, hlen1, hbuf1⟩
      refine ⟨⟨hstop, hlen1, ?_⟩, by scalar_tac⟩
      have hmlen : (mergeRemaining rows.val start.val mid.val mid.val stop.val).length =
          stop.val - start.val := by
        simp only [mergeRemaining, segment, List.length_merge, List.length_take,
          List.length_drop]
        omega
      have hprelen : (buf.val.take start.val ++
          mergeRemaining rows.val start.val mid.val mid.val stop.val).length = stop.val := by
        simp only [List.length_append, List.length_take, hmlen]
        omega
      have hp : buf1.val.take stop.val = buf.val.take start.val ++
          mergeRemaining rows.val start.val mid.val mid.val stop.val := by
        rw [hbuf1]
        exact List.take_left' hprelen
      rw [hp, List.append_assoc, ← mergePass_segment rows.val start.val mid.val stop.val
        width.val hw hm' he']
      exact hprefix
    next hstart =>
      have hstartval : start.val = rows.val.length := by scalar_tac
      refine ⟨hlen, ?_⟩
      simpa [hstartval, ← hlen] using hprefix
  · simp [SortPassInv, hb]

private def SortPost (original : Vec KeyRow) (res : Vec KeyRow) : Prop :=
  res.val.Perm original.val ∧ res.val.Pairwise (fun a b => rowLE a b)

private def SortInv (original : Vec KeyRow) :
    Vec KeyRow × Vec KeyRow × Usize → Prop := fun (rows, buffer, width) =>
  rows.val.Perm original.val ∧ buffer.val.length = rows.val.length ∧
  0 < width.val ∧ SortedRuns width.val rows.val

/-- The extracted bottom-up merge sort terminates, preserves all rows with their
multiplicities, and orders them by movie ID. No presorted-input assumption is used. -/
@[step]
theorem sort_by_movie_id_spec (original : Vec KeyRow) :
    merge.sort_by_movie_id original ⦃ res =>
      res.val.Perm original.val ∧ res.val.Pairwise (fun a b => rowLE a b) ⦄ := by
  change merge.sort_by_movie_id original ⦃ SortPost original ⦄
  unfold merge.sort_by_movie_id
  step with sort_copy_spec original as ⟨buffer, hbuffer⟩
  unfold merge.sort_by_movie_id_loop1
  apply loop.spec_decr_nat
    (inv := SortInv original)
    (measure := fun (_, _, width) => original.val.length - width.val)
  · rintro ⟨rows, buf, width⟩ ⟨hperm, hbuf, hw, hsorted⟩
    dsimp only
    have hlen := hperm.length_eq
    have hlenEq : original.len = rows.len := by scalar_tac
    unfold merge.sort_by_movie_id_loop1.body
    rw [hlenEq]
    split
    next hwidth =>
      step with sort_pass_spec rows buf width hw hbuf as ⟨buf1, hlen1, hpass⟩
      step with sort_copy_back_spec rows buf1 hlen1.symm as ⟨rows1, hrows1⟩
      step as ⟨remaining, hremaining⟩
      have hval : rows1.val = mergePass width.val rows.val := hrows1.trans hpass
      have hperm1 : rows1.val.Perm original.val := by
        rw [hval]
        exact (mergePass_perm width.val rows.val hw).trans hperm
      have hsorted1 : SortedRuns (width.val + width.val) rows1.val := by
        rw [hval]
        exact mergePass_sorted width.val rows.val hw hsorted
      have hlength1 : rows1.val.length = rows.val.length := hperm1.length_eq.trans hlen.symm
      have hremainingval : remaining.val = rows.val.length - width.val := by
        simpa only [Vec.len_val] using hremaining
      have hwidthval : width.val < rows.val.length := by
        simpa only [UScalar.lt_equiv, Vec.len_val] using hwidth
      split
      next hfinal =>
        have hf : remaining.val ≤ width.val := (UScalar.le_equiv _ _).mp hfinal
        exact ⟨hperm1, hsorted1.sorted (by omega)⟩
      next hfinal =>
        step as ⟨width1, hwidth1⟩
        refine ⟨⟨hperm1, ?_, by omega, ?_⟩, by omega⟩
        · exact hrows1 ▸ rfl
        · simpa only [hwidth1] using hsorted1
    next hwidth =>
      have hn : ¬ width.val < rows.val.length := by
        simpa only [UScalar.lt_equiv, Vec.len_val] using hwidth
      exact ⟨hperm, hsorted.sorted (by omega)⟩
  · exact ⟨List.Perm.refl _, by simp [hbuffer], by decide, SortedRuns.of_one _⟩

#print axioms sort_by_movie_id_spec

end JoblightSortMergeQ1
