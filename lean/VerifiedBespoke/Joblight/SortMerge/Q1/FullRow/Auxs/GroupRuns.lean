import VerifiedBespoke.Joblight.SortMerge.Q1.FullRow.Auxs.Groups

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_sort_merge_q1.sort_merge
open core.ops.range core.iter.range core.slice.index

namespace JoblightSortMergeQ1

structure MatchingRuns (inputs : Vec (Vec KeyRow)) (before after : Vec Usize)
    (groups : Vec (Usize × Usize)) (key : I32) : Prop where
  advance : CursorAdvance inputs before after (fun x => x.1 = key)
  length : groups.val.length = inputs.val.length
  starts : ∀ r, r < inputs.val.length → groups.val[r]!.1 = before.val[r]!
  ends : ∀ r, r < inputs.val.length → groups.val[r]!.2 = after.val[r]!
  nonempty : ∀ r, r < inputs.val.length → before.val[r]!.val < after.val[r]!.val
  stopped : ∀ r, r < inputs.val.length →
    after.val[r]!.val = inputs.val[r]!.val.length ∨ HeadKey inputs after r ≠ key.val

private theorem equal_scan_progress (rows : Vec KeyRow) (positions after : Vec Usize)
    (r start : Usize) (key : I32)
    (hscan : ScanPost rows positions r start (fun x => x.1 = key) after)
    (hstart : start.val < rows.val.length) (hhead : rows.val[start.val]!.1.val = key.val) :
    ∃ cursor, after = positions.set r cursor ∧ start.val < cursor.val ∧
      cursor.val ≤ rows.val.length ∧
      (cursor.val = rows.val.length ∨ rows.val[cursor.val]!.1.val ≠ key.val) := by
  obtain ⟨cursor, hafter, hle, hbound, hskip, hstop⟩ := hscan
  have hterminal : cursor.val = rows.val.length ∨ rows.val[cursor.val]!.1.val ≠ key.val := by
    rcases hstop with hend | ⟨x, hx, hnot⟩
    · exact Or.inl hend
    · right
      rw [List.getElem!_of_getElem? hx]
      intro heq
      apply hnot
      scalar_tac
  refine ⟨cursor, hafter, ?_, hbound, hterminal⟩
  by_contra hnot
  have heq : cursor.val = start.val := by omega
  rw [heq] at hterminal
  rcases hterminal with hend | hne
  · omega
  · exact hne hhead

private def CollectedAt (inputs : Vec (Vec KeyRow)) (before current : Vec Usize)
    (groups : Vec (Usize × Usize)) (key : I32) (r : Nat) : Prop :=
  groups.val[r]!.1 = before.val[r]! ∧ groups.val[r]!.2 = current.val[r]! ∧
  before.val[r]!.val < current.val[r]!.val ∧
  (current.val[r]!.val = inputs.val[r]!.val.length ∨
    HeadKey inputs current r ≠ key.val)

private def CollectInv (inputs : Vec (Vec KeyRow)) (before : Vec Usize) (key : I32) :
    Range Usize × Vec Usize × Vec (Usize × Usize) → Prop := fun (iter, current, groups) =>
  iter.end = inputs.len ∧ iter.start.val ≤ inputs.val.length ∧
  CursorAdvance inputs before current (fun x => x.1 = key) ∧
  groups.val.length = iter.start.val ∧
  (∀ r, iter.start.val ≤ r → r < inputs.val.length → current.val[r]! = before.val[r]!) ∧
  ∀ r, r < iter.start.val → CollectedAt inputs before current groups key r

private theorem collect_inv_step (inputs : Vec (Vec KeyRow)) (before current : Vec Usize)
    (groups groups1 : Vec (Usize × Usize)) (key : I32) (iter iter1 : Range Usize)
    (r cursor : Usize)
    (hinv : CollectInv inputs before key (iter, current, groups))
    (hr : r.val = iter.start.val) (hrbound : r.val < inputs.val.length)
    (hnext : iter1.start.val = iter.start.val + 1) (hend : iter1.end = iter.end)
    (hg : groups1.val = groups.val ++ [(before.val[r.val]!, cursor)])
    (hadv : CursorAdvance inputs current (current.set r cursor) (fun x => x.1 = key))
    (hprogress : before.val[r.val]!.val < cursor.val)
    (hstop : cursor.val = inputs.val[r.val]!.val.length ∨
      HeadKey inputs (current.set r cursor) r.val ≠ key.val) :
    CollectInv inputs before key (iter1, current.set r cursor, groups1) := by
  obtain ⟨hend0, hstart, hadv0, hcount, hframe, hprocessed⟩ := hinv
  have hrpos : r.val < current.val.length := by have := hadv.1; omega
  have hnew : groups1.val[r.val]! = (before.val[r.val]!, cursor) := by
    rw [hg, List.getElem!_append_right _ _ _ (by omega)]
    have heq : r.val - groups.val.length = 0 := by omega
    simp [heq]
  refine ⟨hend.trans hend0, by omega, hadv0.trans hadv, ?_, ?_, ?_⟩
  · simp only [hg, List.length_append, List.length_singleton]
    omega
  · intro j hj hjbound
    rw [cursor_set_other current r cursor j (by omega)]
    exact hframe j (by omega) hjbound
  · intro j hj
    by_cases hjold : j < iter.start.val
    · have hneq : r.val ≠ j := by omega
      unfold CollectedAt
      rw [hg, List.getElem!_append_left _ _ _ (by omega),
        cursor_set_other current r cursor j hneq,
        HeadKey.set_other inputs current r cursor j hneq]
      exact hprocessed j hjold
    · have hji : j = r.val := by omega
      rw [hji]
      unfold CollectedAt
      rw [hnew, cursor_set_same current r cursor hrpos]
      exact ⟨rfl, rfl, hprogress, hstop⟩

/-- Collect every nonempty equal-key run, retaining its exact half-open endpoints. -/
@[step]
theorem collect_groups_spec (inputs : Vec (Vec KeyRow)) (positions : Vec Usize) (key : I32)
    (hv : PositionsValid inputs positions)
    (hh : ∀ r, r < inputs.val.length →
      positions.val[r]!.val < inputs.val[r]!.val.length ∧
      HeadKey inputs positions r = key.val) :
    merge.next_group_loop0_loop1 { start := 0#usize, «end» := inputs.len }
      inputs positions key (Vec.new _) ⦃ result =>
        MatchingRuns inputs positions result.1 result.2 key ⦄ := by
  unfold merge.next_group_loop0_loop1
  apply loop.spec_decr_nat
    (inv := CollectInv inputs positions key)
    (measure := fun (iter, _, _) => iter.end.val - iter.start.val)
  · rintro ⟨iter, current, groups⟩ hinv0
    have hinv := hinv0
    obtain ⟨hend, hstart, hadv, hcount, hframe, hprocessed⟩ := hinv
    dsimp only
    unfold merge.next_group_loop0_loop1.body
    step
    split
    · change MatchingRuns inputs positions current groups key
      have hi : iter.start.val = inputs.val.length := by grind
      refine ⟨hadv, by omega, ?_, ?_, ?_, ?_⟩
      · intro r hr
        exact (hprocessed r (by omega)).1
      · intro r hr
        exact (hprocessed r (by omega)).2.1
      · intro r hr
        exact (hprocessed r (by omega)).2.2.1
      · intro r hr
        exact (hprocessed r (by omega)).2.2.2
    next r =>
      simp at o_post1
      have hr : r.val < inputs.val.length := by grind
      have hrpos : r.val < current.val.length := by have := hadv.valid.1; omega
      step as ⟨start, hstart⟩
      have hpr : current.val[r.val]? = some start := by grind
      have hstart' : start = current.val[r.val]! :=
        (List.getElem!_of_getElem? hpr).symm
      have hframecur := hframe r.val (by grind) hr
      have hstartbase : start = positions.val[r.val]! := hstart'.trans hframecur
      let rows := inputs.val[r.val]!
      have hir : inputs.val[r.val]? = some rows := by
        rw [List.getElem?_eq_getElem hr]
        exact congrArg some (List.getElem!_of_getElem? (List.getElem?_eq_getElem hr)).symm
      have hlt : start.val < rows.val.length := by
        rw [hstartbase]
        exact (hh r.val hr).1
      have hhead : rows.val[start.val]!.1.val = key.val := by
        rw [hstartbase]
        exact (hh r.val hr).2
      step with equal_scan_spec inputs current rows r start key hir hpr (by omega)
        as ⟨after, hscan⟩
      have hadv1 := hscan.advance hir hpr hadv.valid
      obtain ⟨cursor, hafter, hprogress, hcbound, hstop⟩ :=
        equal_scan_progress rows current after r start key hscan hlt hhead
      have hget : after.val[r.val]? = some cursor := by
        rw [hafter]
        change (current.val.set r.val cursor)[r.val]? = some cursor
        exact List.getElem?_set_self hrpos
      have hindex : after.index_usize r = ok cursor := by
        simp [Vec.index_usize, hget]
      rw [hindex, bind_tc_ok]
      have hcap : groups.val.length < Usize.max := by
        have := inputs.property
        have : r.val = iter.start.val := by grind
        omega
      step as ⟨groups1, hgroups1⟩
      refine ⟨?_, by grind⟩
      rw [hafter] at hadv1 ⊢
      apply collect_inv_step inputs positions current groups groups1 key iter iter1 r cursor
        hinv0 (by grind) hr (by grind) (by grind)
        (by simpa only [hstartbase] using hgroups1) hadv1
        (by simpa only [hstartbase] using hprogress)
      change cursor.val = rows.val.length ∨
        HeadKey inputs (current.set r cursor) r.val ≠ key.val
      simpa only [HeadKey, cursor_set_same current r cursor hrpos] using hstop
  · refine ⟨rfl, by simp, CursorAdvance.refl inputs positions _ hv, by simp, ?_, ?_⟩
    · intros; rfl
    · simp

#print axioms collect_groups_spec

end JoblightSortMergeQ1
