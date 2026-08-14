import VerifiedBespoke.Joblight.SortMerge.Q1.FullRow.Auxs.Pending
import VerifiedBespoke.Joblight.SortMerge.Q1.FullRow.Auxs.GroupRuns

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_sort_merge_q1.sort_merge
open core.ops.range core.iter.range core.slice.index

namespace JoblightSortMergeQ1

/-- A returned group exactly partitions the pending indexed join witnesses. -/
def ReturnedGroup (inputs : Vec (Vec KeyRow)) (before after : Vec Usize)
    (groups : Vec (Usize × Usize)) : Prop :=
  groups.val.length = inputs.val.length ∧
  (∀ r, r < inputs.val.length →
    before.val[r]!.val ≤ groups.val[r]!.1.val ∧
    groups.val[r]!.1.val < groups.val[r]!.2.val ∧
    groups.val[r]!.2 = after.val[r]!) ∧
  ∃ target : I32, ∀ key indices,
    Pending inputs before key indices ↔
      (key = target ∧ InGroup inputs groups indices) ∨ Pending inputs after key indices

def NextGroupPost (inputs : Vec (Vec KeyRow)) (before : Vec Usize)
    (result : Option (Vec (Usize × Usize)) × Vec Usize) : Prop :=
  PositionsValid inputs result.2 ∧ PositionsLE inputs before result.2 ∧
  match result.1 with
  | none => ∀ key indices, ¬ Pending inputs before key indices
  | some groups => ReturnedGroup inputs before result.2 groups

private def NextInv (inputs : Vec (Vec KeyRow)) (before : Vec Usize)
    (current : Vec Usize) : Prop :=
  PositionsValid inputs current ∧ PositionsLE inputs before current ∧
    ∀ key indices, Pending inputs before key indices ↔ Pending inputs current key indices

private theorem returned_group (inputs : Vec (Vec KeyRow))
    (before aligned after : Vec Usize) (groups : Vec (Usize × Usize)) (target : I32)
    (hs : InputsSorted inputs) (hm : PositionsLE inputs before aligned)
    (hp : ∀ key indices, Pending inputs before key indices ↔ Pending inputs aligned key indices)
    (hruns : MatchingRuns inputs aligned after groups target) :
    ReturnedGroup inputs before after groups := by
  refine ⟨hruns.length, ?_, target, ?_⟩
  · intro r hr
    rw [hruns.starts r hr, hruns.ends r hr]
    exact ⟨hm.2.2 r hr, hruns.nonempty r hr, rfl⟩
  · intro key indices
    rw [hp key indices,
      pending_partition_run hs hruns.advance hruns.nonempty hruns.stopped]
    have heq : Between inputs aligned after indices ↔ InGroup inputs groups indices := by
      constructor
      · intro hb r hr
        rw [hruns.starts r hr, hruns.ends r hr]
        exact hb r hr
      · intro hg r hr
        have hh := hg r hr
        rwa [hruns.starts r hr, hruns.ends r hr] at hh
    rw [heq]

/-- The extracted merge traversal terminates and returns complete matching runs. -/
@[step]
theorem next_group_spec (inputs : Vec (Vec KeyRow)) (positions : Vec Usize)
    (hn : 0 < inputs.val.length) (hs : InputsSorted inputs)
    (hv : PositionsValid inputs positions) :
    merge.next_group inputs positions ⦃ NextGroupPost inputs positions ⦄ := by
  unfold merge.next_group
  have hnonzero : inputs.len ≠ 0#usize := by scalar_tac
  simp only [hnonzero, ↓reduceIte]
  unfold merge.next_group_loop0
  apply loop.spec_decr_nat
    (inv := NextInv inputs positions)
    (measure := cursorMeasure inputs)
  · intro current hinv
    obtain ⟨hvalid, hmono, hpending⟩ := hinv
    unfold merge.next_group_loop0.body
    step with inputs_exhausted_spec inputs current hvalid as ⟨exhausted, hexhausted⟩
    split
    next he =>
      refine ⟨hvalid, hmono, ?_⟩
      intro key indices hp
      exact (hpending key indices).mp hp |>.not_exhausted (hexhausted.mp he)
    next he =>
      have hne : ¬ InputsExhausted inputs current := by
        intro hx
        exact he (hexhausted.mpr hx)
      have hpos0 : 0 < current.val.length := by have := hvalid.1; omega
      step as ⟨rows, hrows⟩
      step as ⟨p, hp⟩
      have hrows' : rows = inputs.val[0]! :=
        hrows.trans (List.getElem!_of_getElem? (List.getElem?_eq_getElem hn)).symm
      have hp' : p = current.val[0]! := by
        have h0 : (0#usize).val = 0 := by decide
        simpa only [h0] using
          hp.trans (List.getElem!_of_getElem? (List.getElem?_eq_getElem hpos0)).symm
      have hbound : p.val < rows.val.length := by
        rw [hp', hrows']
        have hb := hvalid.2 0 hn
        have hh : current.val[0]!.val ≠ inputs.val[0]!.val.length := by
          intro h
          exact hne ⟨0, hn, h⟩
        omega
      step as ⟨key0, id0, hkey0⟩
      have hhead0 : HeadKey inputs current 0 = key0.val := by
        unfold HeadKey
        rw [← hp', ← hrows', List.getElem!_of_getElem? (List.getElem?_eq_getElem hbound)]
        exact congrArg (fun x : KeyRow => x.1.val) hkey0.symm
      have hmax0 : MaxKey inputs current (1#usize).val key0 := by
        refine ⟨?_, 0, by decide, hhead0⟩
        intro r hr
        have : r = 0 := by scalar_tac
        subst r
        exact le_of_eq hhead0
      step with max_key_spec inputs current
        { start := 1#usize, «end» := inputs.len } key0 hvalid hne rfl
        (by scalar_tac) hmax0 as ⟨target, hmax⟩
      step with align_to_key_spec inputs current target hvalid as ⟨o, aligned, halign⟩
      have hadv : CursorAdvance inputs current aligned (fun x => x.1 < target) := halign.1
      have hpending1 : ∀ key indices,
          Pending inputs positions key indices ↔ Pending inputs aligned key indices := by
        intro key indices
        exact (hpending key indices).trans (pending_alignment hs hmax hadv key indices)
      have hmono1 : PositionsLE inputs positions aligned := hmono.trans hadv.le
      cases o with
      | none =>
        refine ⟨hadv.valid, hmono1, ?_⟩
        intro key indices hp
        exact (hpending1 key indices).mp hp |>.not_exhausted halign.2
      | some allEqual =>
        dsimp only at halign ⊢
        split
        next hall =>
          have hheads : ∀ r, r < inputs.val.length →
              aligned.val[r]!.val < inputs.val[r]!.val.length ∧
                HeadKey inputs aligned r = target.val := by
            intro r hr
            exact ⟨(halign.2.1 r hr).1, halign.2.2.mp hall r hr⟩
          step with collect_groups_spec inputs aligned target hadv.valid hheads
            as ⟨after, groups, hruns⟩
          refine ⟨hruns.advance.valid, hmono1.trans hruns.advance.le, ?_⟩
          exact returned_group inputs positions aligned after groups target hs hmono1
            hpending1 hruns
        next hall =>
          have hfalse : allEqual = false := by
            cases allEqual with
            | false => rfl
            | true => exact False.elim (hall rfl)
          have ha : AlignPost inputs current target (some false, aligned) := by
            simpa only [hfalse] using halign
          refine ⟨⟨hadv.valid, hmono1, hpending1⟩, ?_⟩
          exact cursorMeasure_lt hadv.valid hadv.le (alignment_false_progress hmax ha)
  · exact ⟨hv, PositionsLE.refl inputs positions hv, by intros; rfl⟩

#print axioms next_group_spec

end JoblightSortMergeQ1
