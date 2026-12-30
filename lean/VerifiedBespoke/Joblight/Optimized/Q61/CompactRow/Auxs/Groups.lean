import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Auxs.Candidates
import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Auxs.Emit

open Aeneas Aeneas.Std Result
open joblight_optimized_compact_q61

namespace JoblightCompactRowQ61_optimized

open optimized.index optimized.q61 optimized.join
open alloc.vec (Vec)

def CodeFor (keys : List I32) (key : I32) (code : Usize) : Prop :=
  (code.val = 0 ∧ key ∉ keys) ∨ (0 < code.val ∧ keys[code.val - 1]? = some key)

theorem CodeFor.positive_iff {keys : List I32} {key code} (hk : CodeFor keys key code) :
    0 < code.val ↔ key ∈ keys := by
  rcases hk with h | h
  · simp [h.1, h.2]
  · exact iff_of_true h.1 (List.mem_iff_getElem?.mpr ⟨_, h.2⟩)

theorem CodeFor.ordinal_iff {keys : List I32} {key code}
    (hn : keys.Nodup) (hk : CodeFor keys key code) (g : Nat) :
    code.val = g + 1 ↔ keys[g]? = some key := by
  rcases hk with h | h
  · exact iff_of_false (by omega) (fun z => h.2 (List.mem_iff_getElem?.mpr ⟨_, z⟩))
  · constructor
    · intro eq
      rw [eq, Nat.add_sub_cancel] at h
      exact h.2
    · intro h'
      obtain ⟨h₁, e₁⟩ := List.getElem?_eq_some_iff.mp h.2
      obtain ⟨h₂, e₂⟩ := List.getElem?_eq_some_iff.mp h'
      have he := (hn.getElem_inj_iff (hi := h₁) (hj := h₂)).mp (e₁.trans e₂.symm)
      omega

structure GroupMap (index : KeyIndex) (groupIds : Vec Usize) (keys : List I32) : Prop where
  length : groupIds.val.length = index.keys.val.length
  subset : ∀ key ∈ keys, key ∈ index.keys.val
  code : ∀ (j : Nat) k, index.keys.val[j]? = some k →
    CodeFor keys k (groupIds.val[j]?.getD 0#usize)

theorem group_code_spec (index : KeyIndex) (groupIds : Vec Usize) (keys : List I32)
    (hi : ValidIndex index) (hm : GroupMap index groupIds keys) (key : I32) :
    group_code index groupIds key ⦃ code => CodeFor keys key code ⦄ := by
  unfold group_code
  step with lookup_spec
  split
  · exact (WP.spec_ok _).mpr (.inl ⟨by simp, fun h => o_post (hm.subset _ h)⟩)
  · rename_i j
    have hb : j.val < groupIds.val.length := hm.length.symm ▸ (List.getElem?_eq_some_iff.mp o_post).1
    have hc := hm.code j.val key o_post
    step
    simpa [List.getElem?_eq_getElem hb, *] using hc

open Classical in
private structure GroupBuild (candidate : Candidates) (eligible : I32 → Prop)
    (cursor : Nat) (ids : Vec Usize) (groups : Usize) : Prop where
  length : ids.val.length = candidate.index.keys.val.length
  bound : groups.val ≤ cursor
  data : ∃ keys : List I32, keys.length = groups.val ∧ keys.Nodup ∧
    (∀ k ∈ keys, eligible k ∧ ∃ j < cursor, candidate.index.keys.val[j]? = some k) ∧
    ∀ (j : Nat) k, candidate.index.keys.val[j]? = some k →
      let code := ids.val[j]?.getD 0#usize
      if j < cursor ∧ eligible k then 0 < code.val ∧ keys[code.val - 1]? = some k
      else code.val = 0

theorem assign_groups_spec (candidate : Candidates) (ids : Vec Usize)
    (hs : StageState candidate 4 eligible) (hi : ValidIndex candidate.index)
    (hz : ids.val = List.replicate candidate.index.keys.val.length 0#usize) :
    execute_loop3 ⟨0#usize, ids.len⟩ candidate.stages ids 0#usize ⦃ ids' groups =>
      groups.val ≤ candidate.index.keys.val.length ∧
      ∃ keys : List I32, keys.length = groups.val ∧ keys.Nodup ∧
        (∀ k, k ∈ keys ↔ eligible k) ∧ GroupMap candidate.index ids' keys ⦄ := by
  classical
  unfold execute_loop3
  apply loop.spec_decr_nat
    (measure := fun (it, _, _) => it.end.val - it.start.val)
    (inv := fun (it, idVec, groups) => it.end.val = candidate.index.keys.val.length ∧
      it.start.val ≤ it.end.val ∧ GroupBuild candidate eligible it.start.val idVec groups)
  · intro ⟨it, cur, n⟩ ⟨hend, hstart, hbuild⟩
    obtain ⟨hcur, hn, keys, hlen, hnd, hseen, hcodes⟩ := hbuild
    unfold execute_loop3.body
    by_cases h : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec
      simp only [r_post1]
      have hnextEnd := congrArg UScalar.val r_post3
      have hb : it.start.val < candidate.index.keys.val.length := by omega
      let key := candidate.index.keys.val[it.start.val]'hb
      have hkey : candidate.index.keys.val[it.start.val]? = some key :=
        List.getElem?_eq_getElem hb
      have hbStages : it.start.val < candidate.stages.val.length := hs.length.symm ▸ hb
      have hcurb : it.start.val < cur.val.length := hcur.symm ▸ hb
      have ⟨hstage, hstageKey⟩ := hs.cell _ _ hkey
      rw [List.getElem?_eq_getElem hbStages, Option.getD_some] at hstage hstageKey
      have hmax := candidate.index.keys.property
      step
      have hv : i.val = candidate.stages.val[it.start.val].val := congrArg UScalar.val i_post
      have heq : i = 4#usize ↔ eligible key := by
        rw [← hstageKey, ← hv]
        constructor
        · intro e
          simp [e]
        · intro hge
          scalar_tac
      by_cases hyes : i = 4#usize
      · simp only [hyes, if_true]
        have hk : eligible key := heq.mp hyes
        step
        step
        have hback : index_mut_back = cur.set it.start := by assumption
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [r_post2, hback]
        refine ⟨by simp [hcur], by omega, keys ++ [key], by simp; omega, ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hnd, List.nodup_singleton _, ?_⟩
          intro k hm v hv' e
          have hsame : k = key := e.trans (List.mem_singleton.mp hv')
          obtain ⟨_, j, hj, hget⟩ := hseen _ (hsame ▸ hm)
          have := keyOrdinal_unique candidate.index hi.1 hget hkey
          omega
        · intro k hm
          rcases List.mem_append.mp hm with hm | hm
          · obtain ⟨hk', j, hj, hget⟩ := hseen _ hm
            exact ⟨hk', j, by omega, hget⟩
          · obtain rfl := List.mem_singleton.mp hm
            exact ⟨hk, it.start.val, by omega, hkey⟩
        · intro j k hget
          by_cases e : j = it.start.val
          · subst j
            have eq : k = key := Option.some.inj (hget.symm.trans hkey)
            subst k
            have hi' : it.start.val < it.start.val + 1 := by omega
            simp only [Vec.set_val_eq, List.getElem?_set_self hcurb, Option.getD_some,
              hi', hk, and_true, if_true]
            have hgn : groups1.val = n.val + 1 := by scalar_tac
            refine ⟨by omega, ?_⟩
            rw [hgn, Nat.add_sub_cancel, ← hlen, List.getElem?_append_right le_rfl]
            simp
          · have hlt : j < it.start.val + 1 ↔ j < it.start.val := by omega
            have hc := hcodes j k hget
            simp only [Vec.set_val_eq, List.getElem?_set_ne (Ne.symm e), hlt]
            split
            · rename_i hcond
              simp only [hcond] at hc
              exact ⟨hc.1, (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc.2).1).trans hc.2⟩
            · rename_i hcond
              simpa only [hcond, if_false] using hc
      · simp only [hyes, if_false, WP.spec_ok]
        have hk := mt heq.mpr hyes
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [r_post2]
        refine ⟨hcur, by omega, keys, hlen, hnd, ?_, ?_⟩
        · intro k hm
          obtain ⟨hk', j, hj, hget⟩ := hseen _ hm
          exact ⟨hk', j, by omega, hget⟩
        · intro j k hget
          by_cases e : j = it.start.val
          · subst j
            have eq : k = key := Option.some.inj (hget.symm.trans hkey)
            subst k
            simpa [hk] using hcodes _ _ hget
          · have hlt : j < it.start.val + 1 ↔ j < it.start.val := by omega
            simpa only [hlt] using hcodes j k hget
    · step with core.iter.range.IteratorRange.next_Usize_none_spec
      simp only [r_post1, WP.spec_ok]
      have hfull : it.start.val = candidate.index.keys.val.length := by omega
      refine ⟨by omega, keys, hlen, hnd, ?_, ⟨hcur, ?_, ?_⟩⟩
      · intro k
        constructor
        · exact fun hm => (hseen k hm).1
        · intro hk
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (hs.included _ hk)
          have hb := (List.getElem?_eq_some_iff.mp hj).1
          have hlt : j < it.start.val := by omega
          have hc := hcodes j k hj
          simp only [hlt, hk, and_true, if_true] at hc
          exact List.mem_iff_getElem?.mpr ⟨_, hc.2⟩
      · intro k hm
        obtain ⟨_, j, _, hget⟩ := hseen k hm
        exact List.mem_iff_getElem?.mpr ⟨j, hget⟩
      · intro j k hget
        have hb := (List.getElem?_eq_some_iff.mp hget).1
        have hlt : j < it.start.val := by omega
        have hc := hcodes j k hget
        by_cases hk : eligible k
        · exact .inr (by simpa only [hlt, hk, and_true, if_true] using hc)
        · exact .inl ⟨by simpa only [hk, and_false, if_false] using hc, fun hm => hk (hseen k hm).1⟩
  · refine ⟨by simp [hz], by simp, ?_⟩
    refine ⟨by simp [hz], by simp, [], by simp, by simp, by simp, ?_⟩
    intro j k hj
    have hjb := (List.getElem?_eq_some_iff.mp hj).1
    simp [hz, hjb]

end JoblightCompactRowQ61_optimized
