import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Scan

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_optimized_compact_q46.optimized

namespace JoblightCompactRowQ46_optimized

set_option maxHeartbeats 1400000

def CodeAt (keys : List Usize) (ordinal code : Usize) : Prop :=
  (code.val = 0 ↔ ordinal ∉ keys) ∧
    ∀ group : Nat, code.val = group + 1 ↔ keys[group]? = some ordinal

structure OrdinalIds (ids : Vec Usize) (keys : List Usize) (n : Nat) : Prop where
  length_eq : ids.val.length = n
  code_at : ∀ ordinal : Usize, ordinal.val < n → CodeAt keys ordinal ids.val[ordinal.val]!

private theorem code_zero (keys : List Usize) (o : Usize) (h : o ∉ keys) : CodeAt keys o 0#usize := by
  have hz : (0#usize : Usize).val = 0 := rfl
  refine ⟨by simp [hz, h], ?_⟩
  intro g
  simp only [hz, Nat.succ_ne_zero, eq_comm (a := 0), false_iff]
  exact fun he => h (List.mem_of_getElem? he)

private theorem code_append (keys : List Usize) (o code : Usize) (hn : o ∉ keys)
    (he : code.val = keys.length + 1) : CodeAt (keys ++ [o]) o code := by
  refine ⟨by simp [he], ?_⟩
  intro g
  simp only [he, Nat.add_right_cancel_iff]
  constructor
  · intro h
    subst g
    simp
  · intro hg
    by_cases hb : g < keys.length
    · rw [List.getElem?_append_left hb] at hg
      exact False.elim (hn (List.mem_of_getElem? hg))
    · rw [List.getElem?_append_right (by omega)] at hg
      have := (List.getElem?_eq_some_iff.mp hg).1
      simp only [List.length_singleton] at this
      omega

private theorem code_append_other (keys : List Usize) (o j c : Usize) (h : j ≠ o)
    (hc : CodeAt keys j c) : CodeAt (keys ++ [o]) j c := by
  refine ⟨by simpa [h] using hc.1, ?_⟩
  intro g
  rw [hc.2]
  by_cases hb : g < keys.length
  · simp [List.getElem?_append_left hb]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (by omega : keys.length ≤ g)]
    cases e : g - keys.length <;> simp [Ne.symm h]

private theorem get_set_at {α : Type} [Inhabited α] (xs : List α) (i : Nat) (x : α)
    (hi : i < xs.length) : (xs.set i x)[i]! = x := by
  apply List.getElem!_of_getElem?
  simp [hi]

private theorem get_set_other {α : Type} [Inhabited α] (xs : List α) (i j : Nat)
    (x : α) (hn : i ≠ j) (hj : j < xs.length) : (xs.set i x)[j]! = xs[j]! := by
  have h : (xs.set i x)[j]? = xs[j]? := by simp [hn]
  rw [List.getElem!_of_getElem? (h.trans (List.getElem?_eq_getElem hj)), getElem!_pos xs j hj]

structure LiveOrdinals (counts : Vec Usize) (keys : List Usize) : Prop where
  increasing : keys.Pairwise (fun a b : Usize => a.val < b.val)
  mem_iff : ∀ o : Usize, o ∈ keys ↔ o.val < counts.val.length ∧ 0 < counts.val[o.val]!.val

theorem LiveOrdinals.nodup {counts keys} (h : LiveOrdinals counts keys) : keys.Nodup :=
  h.increasing.imp (fun hlt he => (Nat.ne_of_lt hlt) (congrArg UScalar.val he))

theorem increasing_length (keys : List Usize)
    (hp : keys.Pairwise (fun a b : Usize => a.val < b.val)) (lo hi : Nat)
    (hb : ∀ o ∈ keys, lo ≤ (o : Usize).val ∧ o.val < hi) :
    keys.length ≤ hi - lo := by
  induction keys generalizing lo with
  | nil => exact Nat.zero_le _
  | cons o os ih =>
    obtain ⟨hord, ht⟩ := List.pairwise_cons.mp hp
    have hj := hb o List.mem_cons_self
    have hk := ih ht (o.val + 1) (by
      intro j hj
      exact ⟨hord j hj, (hb j (List.mem_cons_of_mem _ hj)).2⟩)
    simp only [List.length_cons]
    omega

theorem cast_ids_spec (counts ids : Vec Usize) (rows : List OrdinalRow)
    (hcounts : OrdinalCounts counts ids.val.length rows)
    (hinit : ids.val = List.replicate ids.val.length 0#usize) :
    q46.group_cast_loop0 {start := 0#usize, «end» := ids.len} counts ids (Vec.new _)
      ⦃ r => ∃ keys, LiveOrdinals counts keys ∧ OrdinalIds r.1 keys ids.val.length ∧
        CountsRep r.2 keys rows ⦄ := by
  unfold q46.group_cast_loop0
  apply WP.spec_mono (rangeLoop_spec 0#usize ids.len (ids, Vec.new Usize)
    (fun iter s => q46.group_cast_loop0.body counts iter s.1 s.2) id _
    (fun i (s : Vec Usize × Vec Usize) => ∃ keys : List Usize,
      keys.Pairwise (fun a b : Usize => a.val < b.val) ∧
      (∀ o : Usize, o ∈ keys ↔ o.val < i ∧ 0 < counts.val[o.val]!.val) ∧
      OrdinalIds s.1 keys ids.val.length ∧ CountsRep s.2 keys rows)
    (by intros; rfl) (Nat.zero_le _) ?_ ?_)
  · rintro _ ⟨s, rfl, keys, horder, hmem, hids, hgroups⟩
    have he : ids.len.val = counts.val.length := (Vec.len_val ids).trans hcounts.length_eq.symm
    exact ⟨keys, ⟨horder, fun o => by simpa only [he] using hmem o⟩, hids, hgroups⟩
  · refine ⟨[], by simp, by simp, ⟨rfl, ?_⟩, rfl⟩
    intro o ho
    have hg : ids.val[o.val]? = some 0#usize := by rw [hinit]; simp [ho]
    rw [List.getElem!_of_getElem? hg]
    exact code_zero [] o (by simp)
  · rintro next o ⟨ids', groups⟩ _ hi ⟨keys, horder, hmem, hids, hgroups⟩
    have ho : o.val < ids.val.length := by simpa only [Vec.len_val] using hi
    have hci : o.val < counts.val.length := hcounts.length_eq ▸ ho
    have hi' : o.val < ids'.val.length := hids.length_eq ▸ ho
    have hnot : o ∉ keys := fun h => (Nat.lt_irrefl _) ((hmem o).mp h).1
    have hlen : keys.length ≤ o.val := by
      simpa only [Nat.sub_zero] using increasing_length keys horder 0 o.val
        (fun j hj => ⟨Nat.zero_le _, ((hmem j).mp hj).1⟩)
    apply bind_eq_spec (readAt_default_spec counts o hci)
    let c := counts.val[o.val]!
    change WP.spec (if c > 0#usize then _ else _) _
    split
    next hp =>
      have hp' : 0 < c.val := by exact hp
      have hcap : groups.val.length < Usize.max := by
        have hg : groups.val.length = keys.length := counts_rep_length hgroups
        have hm := ids.property
        omega
      step as ⟨groups', hpush⟩
      have hlen' : groups'.len.val = keys.length + 1 := by
        have hg : groups.val.length = keys.length := counts_rep_length hgroups
        rw [Vec.len_val]
        change groups'.val.length = _
        rw [hpush, List.length_append, List.length_singleton, hg]
      step as ⟨old, back, hold, hback⟩
      rw [hback]
      refine ⟨(ids'.set o groups'.len, groups'), rfl, keys ++ [o], ?_, ?_, ?_, ?_⟩
      · simp only [List.pairwise_append, List.pairwise_singleton, List.mem_singleton,
          forall_eq]
        exact ⟨horder, trivial, fun a ha => ((hmem a).mp ha).1⟩
      · intro j
        rw [List.mem_append, List.mem_singleton, hmem]
        by_cases he : j = o
        · subst j
          exact iff_of_true (Or.inr rfl) ⟨Nat.lt_succ_self _, hp'⟩
        · have hne : j.val ≠ o.val := fun h => he (UScalar.eq_of_val_eq h)
          simp only [he, or_false]
          omega
      · refine ⟨by simp [Vec.set, hids.length_eq], ?_⟩
        intro j hj
        change CodeAt (keys ++ [o]) j (ids'.val.set o.val groups'.len)[j.val]!
        by_cases he : j = o
        · subst j
          rw [get_set_at _ _ _ hi']
          exact code_append keys o _ hnot hlen'
        · have hne : o.val ≠ j.val := fun h => he (UScalar.eq_of_val_eq h.symm)
          rw [get_set_other _ _ _ _ hne (hids.length_eq ▸ hj)]
          exact code_append_other keys o j _ he (hids.code_at j hj)
      · unfold CountsRep at hgroups ⊢
        rw [hpush, List.map_append, List.map_append, hgroups]
        simp only [List.map_singleton]
        rw [hcounts.count_eq o ho]
    next hp =>
      have hp' : ¬ 0 < c.val := hp
      step as ⟨old, back, hold, hback⟩
      rw [hback]
      refine ⟨(ids'.set o 0#usize, groups), rfl, keys, horder, ?_, ?_, hgroups⟩
      · intro j
        rw [hmem]
        by_cases he : j = o
        · subst j
          simp only [Nat.lt_irrefl, false_and, false_iff]
          exact fun h => hp' h.2
        · have hne : j.val ≠ o.val := fun h => he (UScalar.eq_of_val_eq h)
          omega
      · refine ⟨by simp [Vec.set, hids.length_eq], ?_⟩
        intro j hj
        change CodeAt keys j (ids'.val.set o.val 0#usize)[j.val]!
        by_cases he : j = o
        · subst j
          rw [get_set_at _ _ _ hi']
          exact code_zero keys o hnot
        · have hne : o.val ≠ j.val := fun h => he (UScalar.eq_of_val_eq h.symm)
          rw [get_set_other _ _ _ _ hne (hids.length_eq ▸ hj)]
          exact hids.code_at j hj

end JoblightCompactRowQ46_optimized
