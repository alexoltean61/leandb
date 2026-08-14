import VerifiedBespoke.Joblight.HashJoin.Q3.FullRow.Auxs.Table
import VerifiedBespoke.Joblight.HashJoin.Q3.FullRow.Auxs.Range

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_hash_join_q3.hash_join

namespace JoblightHashJoinQ3

set_option maxHeartbeats 1500000

def slots : List Usize := [0#usize, 1#usize, 2#usize]

theorem slot_bound {i : Usize} (h : i ∈ slots) : i.val < 3 := by
  simp [slots] at h
  rcases h with rfl | rfl | rfl <;> simp

theorem slot_mem {i : Usize} (h : i.val < 3) : i ∈ slots := by
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  simp only [slots, List.mem_cons, List.not_mem_nil, or_false]
  rcases hi with h | h | h
  · left; scalar_tac
  · right; left; scalar_tac
  · right; right; scalar_tac

theorem len_eq {α : Type} (v : Vec α) (n : Usize) (h : v.val.length = n.val) :
    v.len = n := by scalar_tac

private theorem initial_order :
    join.build_plan_loop0 ⟨0#usize, 3#usize⟩ (Vec.new _) ⦃ v => v.val = slots ⦄ := by
  unfold join.build_plan_loop0
  apply loop.spec_decr_nat
    (inv := fun (iter, order) => iter.end = 3#usize ∧ iter.start ≤ iter.end ∧
      order.val = slots.take iter.start.val)
    (measure := fun (iter, _) => 3 - iter.start.val)
  · rintro ⟨iter, order⟩ ⟨he, hs, ho⟩
    dsimp only
    unfold join.build_plan_loop0.body
    step
    split
    · have h : iter.start = 3#usize := by grind
      simpa [h, slots] using ho
    next i =>
      simp at o_post1
      have hcap : order.val.length < Usize.max := by
        have hlen := List.length_take_le iter.start.val slots
        rw [← ho] at hlen
        scalar_tac
      step as ⟨order1, ho1⟩
      refine ⟨by grind, by grind, ?_, by scalar_tac⟩
      rw [ho1, ho, o_post1.2.2, ← o_post1.2.1]
      have hi : i.val < 3 := by scalar_tac
      have hm := slot_mem hi
      simp [slots] at hm
      rcases hm with rfl | rfl | rfl <;> rfl
  · simp

private theorem move_hole {α : Type} (xs : List α) (selected : α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (hne : i ≠ j) :
    ((xs.set j xs[i]).set i selected).Perm (xs.set j selected) := by
  have hi' : i < (xs.set j selected).length := by simpa
  have hj' : j < (xs.set j selected).length := by simpa
  have h := List.set_set_perm hi' hj'
  rw [List.getElem_set_self hj', List.getElem_set_ne hne.symm hi',
    List.set_comm selected selected hne.symm, List.set_set] at h
  rwa [List.set_comm selected xs[i] hne] at h

/-- Filling the current insertion hole with the saved slot always restores a permutation. -/
private theorem shift_spec (inputs : Vec (Vec KeyRow)) (hinput : inputs.val.length = 3)
    (order : Vec Usize) (selected j : Usize)
    (hj : j.val < order.val.length)
    (hperm : (order.val.set j.val selected).Perm slots) :
    join.build_plan_loop1_loop0 inputs order selected j ⦃ out =>
      out.2.val < out.1.val.length ∧
      (out.1.val.set out.2.val selected).Perm slots ⦄ := by
  unfold join.build_plan_loop1_loop0
  apply loop.spec_decr_nat
    (inv := fun (o, k) => k.val < o.val.length ∧ (o.val.set k.val selected).Perm slots)
    (measure := fun (_, k) => k.val)
  · rintro ⟨o, k⟩ ⟨hk, hp⟩
    dsimp only
    unfold join.build_plan_loop1_loop0.body
    split
    next hpos =>
      step as ⟨i, hi⟩
      have hik : i.val < k.val := by scalar_tac
      have hio : i.val < o.val.length := by omega
      step as ⟨rel, hrel⟩
      have hrel' : rel = o.val[i.val] := hrel
      have hrm : rel ∈ o.val.set k.val selected := by
        apply List.mem_iff_getElem?.mpr
        refine ⟨i.val, ?_⟩
        rw [List.getElem?_set_ne (by omega), List.getElem?_eq_getElem hio, hrel']
      have hsm : selected ∈ o.val.set k.val selected := by
        apply List.mem_iff_getElem?.mpr
        exact ⟨k.val, List.getElem?_set_self hk⟩
      have hr := slot_bound (hp.mem_iff.mp hrm)
      have hs := slot_bound (hp.mem_iff.mp hsm)
      step
      step
      split
      · step as ⟨rel', hrel'₂⟩
        step as ⟨old, back, hold, hback⟩
        rw [hback]
        refine ⟨by simpa using hio, ?_, hik⟩
        rw [hrel'₂]
        exact (move_hole o.val selected hio hk (by omega)).trans hp
      · exact ⟨hk, hp⟩
    · exact ⟨hk, hp⟩
  · exact ⟨hj, hperm⟩

private theorem sort_order (inputs : Vec (Vec KeyRow)) (hinput : inputs.val.length = 3)
    (order : Vec Usize) (horder : order.val = slots) :
    join.build_plan_loop1 ⟨1#usize, 3#usize⟩ inputs order ⦃ o => o.val.Perm slots ⦄ := by
  unfold join.build_plan_loop1
  apply loop.spec_decr_nat
    (inv := fun (iter, o) => iter.end = 3#usize ∧ iter.start ≤ iter.end ∧ o.val.Perm slots)
    (measure := fun (iter, _) => 3 - iter.start.val)
  · rintro ⟨iter, o⟩ ⟨he, hs, hp⟩
    dsimp only
    unfold join.build_plan_loop1.body
    step
    split
    · exact hp
    next i =>
      simp at o_post1
      have hlen : o.val.length = 3 := hp.length_eq
      step as ⟨selected, hselected⟩
      have hi : i.val < o.val.length := by scalar_tac
      have hfill : (o.val.set i.val selected).Perm slots := by
        rw [hselected, List.set_getElem_self]
        exact hp
      step with shift_spec inputs hinput o selected i hi hfill as ⟨o1, j, hj, hperm⟩
      step as ⟨old, back, hold, hback⟩
      rw [hback]
      exact ⟨by grind, by grind, hperm, by scalar_tac⟩
  · exact ⟨rfl, by decide, horder ▸ List.Perm.refl _⟩

def TablesRep (tables : Vec table.ChainTable) (inputs : Vec (Vec KeyRow))
    (probe : Usize) : Prop :=
  tables.val.length = 3 ∧
    ∀ i : Usize, i ≠ probe → ∀ rows, inputs.val[i.val]? = some rows →
      ∃ t, tables.val[i.val]? = some t ∧ TableRep t rows.val

private theorem build_tables (inputs : Vec (Vec KeyRow)) (hinput : inputs.val.length = 3)
    (probe : Usize) :
    join.build_plan_loop2 ⟨0#usize, 3#usize⟩ inputs probe (Vec.new _) ⦃ tables =>
      TablesRep tables inputs probe ⦄ := by
  unfold join.build_plan_loop2
  apply loop.spec_decr_nat
    (inv := fun (iter, tables) => iter.end = 3#usize ∧ iter.start ≤ iter.end ∧
      tables.val.length = iter.start.val ∧
      ∀ i : Usize, i.val < iter.start.val → i ≠ probe →
        ∀ rows, inputs.val[i.val]? = some rows →
          ∃ t, tables.val[i.val]? = some t ∧ TableRep t rows.val)
    (measure := fun (iter, _) => 3 - iter.start.val)
  · rintro ⟨iter, tables⟩ ⟨he, hs, hlen, htables⟩
    dsimp only
    unfold join.build_plan_loop2.body
    step
    split
    · have hstart : iter.start.val = 3 := by grind
      refine ⟨by omega, ?_⟩
      intro i hn rows hrows
      have hi := (List.getElem?_eq_some_iff.mp hrows).1
      exact htables i (by omega) hn rows hrows
    next i =>
      simp at o_post1
      have hi : i.val < inputs.val.length := by scalar_tac
      have ht : (if i = probe then table.ChainTable.new 0#usize else do
          let rows ← inputs.index_usize i
          table.build rows) ⦃ t =>
            i ≠ probe → ∀ rows, inputs.val[i.val]? = some rows → TableRep t rows.val ⦄ := by
        split
        · step
          contradiction
        · step as ⟨rows, hrows⟩
          step as ⟨t, ht⟩
          grind
      step with ht as ⟨t, ht⟩
      have hcap : tables.val.length < Usize.max := by
        have : 3 ≤ Usize.max := by scalar_tac
        scalar_tac
      step as ⟨tables1, ht1⟩
      refine ⟨by grind, by grind, by simp [ht1, hlen, o_post1.2.2], ?_, by scalar_tac⟩
      intro j hj hn rows hrows
      rw [ht1]
      by_cases hji : j.val < iter.start.val
      · rw [List.getElem?_append_left (by omega)]
        exact htables j hji hn rows hrows
      · have : j = i := by scalar_tac
        subst j
        refine ⟨t, ?_, ht hn rows hrows⟩
        rw [List.getElem?_append_right (by scalar_tac)]
        simp [hlen, o_post1.2.1]
  · simp

/-- A plan either certifies an empty input or chooses distinct physical slots
and builds complete hash tables for the two non-probe inputs. -/
theorem build_plan_spec (inputs : Vec (Vec KeyRow)) (hinput : inputs.val.length = 3) :
    join.build_plan inputs ⦃ plan =>
      (plan.empty = true ∧ ∃ rows ∈ inputs.val, rows.val = []) ∨
      (plan.empty = false ∧ ∃ a b, plan.order.val = [a, b, plan.probe] ∧
        plan.order.val.Perm slots ∧ TablesRep plan.tables inputs plan.probe) ⦄ := by
  have hi : inputs.len = 3#usize := len_eq inputs _ hinput
  unfold join.build_plan
  rw [hi]
  simp only [show (3#usize ≥ 2#usize) from by decide, massert, if_true, bind_tc_ok]
  step with initial_order as ⟨order, ho⟩
  rw [len_eq order 3#usize (by simp [ho, slots])]
  step with sort_order inputs hinput order ho as ⟨sorted, hp⟩
  have hl : sorted.val.length = 3 := hp.length_eq
  rw [len_eq sorted 3#usize hl]
  step as ⟨last, hlast⟩
  have hlast' : last = 2#usize := by scalar_tac
  subst last
  have three {α : Type} (l : List α) (h : l.length = 3) : ∃ a b c, l = [a,b,c] := by
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp_all
  obtain ⟨a, b, p, hsorted⟩ := three sorted.val hl
  rw [index_eq sorted 2#usize p (by simp [hsorted]), bind_tc_ok,
    index_eq sorted 0#usize a (by simp [hsorted]), bind_tc_ok]
  have ha : a.val < 3 := slot_bound (hp.mem_iff.mp (by simp [hsorted]))
  step as ⟨rows, hrows⟩
  split
  · left
    exact ⟨rfl, rows, by grind, by apply List.length_eq_zero_iff.mp; scalar_tac⟩
  · step with build_tables inputs hinput p as ⟨tables, ht⟩
    exact Or.inr ⟨a, b, hsorted, hp, ht⟩

end JoblightHashJoinQ3
