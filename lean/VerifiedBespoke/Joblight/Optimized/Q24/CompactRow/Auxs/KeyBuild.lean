import VerifiedBespoke.Joblight.Optimized.Q24.CompactRow.Auxs.KeyLookup
import VerifiedBespoke.Joblight.Optimized.Q24.CompactRow.Auxs.IndexInit

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open joblight_optimized_compact_q24.optimized

namespace JoblightCompactRowQ24_optimized

private theorem getAfterAppend {α : Type} {xs : List α} {i : Nat} {x a : α}
    (h : xs[i]? = some x) : (xs ++ [a])[i]? = some x := by
  rw [List.getElem?_append_left ((List.getElem?_eq_some_iff.mp h).choose), h]

private theorem getNew {α : Type} (xs : List α) (x : α) :
    (xs ++ [x])[xs.length]? = some x := by
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

private theorem BucketChain.extend {ks : List I32} {ns : List Usize} {c : Nat} {pool : List I32}
    (h : BucketChain ks ns c pool) (key : I32) (head : Usize) :
    BucketChain (ks ++ [key]) (ns ++ [head]) c pool := by
  induction h with
  | nil => exact .nil
  | link hk hn hdec _ ih => exact .link (getAfterAppend hk) (getAfterAppend hn) hdec ih

private theorem denseInsert_valid (ix : index.KeyIndex) (key : I32)
    (hd : DenseValid ix) (h0 : 0 ≤ key.val) (hlt : key.val.toNat < ix.slots.val.length)
    (keys : alloc.vec.Vec I32) (hk : keys.val = ix.keys.val ++ [key])
    (pos : Usize) (hp : pos.val = key.val.toNat) :
    DenseValid { ix with keys, slots := ix.slots.set pos keys.len } := by
  have hslen : (ix.slots.set pos keys.len).val.length = ix.slots.val.length := by simp
  refine ⟨?_, ?_⟩
  · intro k hm
    change k ∈ keys.val at hm
    simp [hk] at hm
    rcases hm with hm | rfl
    · have hr := hd.1 k hm
      exact ⟨hr.1, hslen.symm ▸ hr.2⟩
    · exact ⟨h0, hslen.symm ▸ hlt⟩
  · intro k hnon hbound
    change k.val.toNat < (ix.slots.set pos keys.len).val.length at hbound
    rw [hslen] at hbound
    change ∃ c : Usize, (ix.slots.set pos keys.len).val[k.val.toNat]? = some c ∧
      (if c.val = 0 then k ∉ keys.val else keys.val[c.val - 1]? = some k)
    simp only [alloc.vec.Vec.set_val_eq]
    by_cases heq : k = key
    · subst k
      refine ⟨keys.len, ?_, ?_⟩
      · rw [← hp]
        exact List.getElem?_set_self (hp.symm ▸ hlt)
      · simp [hk]
    · have hne : pos.val ≠ k.val.toNat := by
        intro h
        apply heq
        apply IScalar.eq_of_val_eq
        omega
      obtain ⟨code, hs, hc⟩ := hd.2 k hnon hbound
      refine ⟨code, (List.getElem?_set_ne hne).trans hs, ?_⟩
      by_cases hz : code.val = 0
      · simp only [hz, if_true] at hc ⊢
        simp [hk, heq, hc]
      · simp only [if_neg hz] at hc ⊢
        rw [hk]
        exact getAfterAppend hc

private theorem hashInsert_valid (ix : index.KeyIndex) (key : I32) (hv : HashValid ix)
    (pos : Usize) (hp : pos.val = bucketFor ix.slots.val.length key)
    (head : Usize) (hh : ix.slots.val[pos.val]? = some head)
    (keys : alloc.vec.Vec I32) (hk : keys.val = ix.keys.val ++ [key])
    (next : alloc.vec.Vec Usize) (hn : next.val = ix.next.val ++ [head]) :
    HashValid { keys, slots := ix.slots.set pos keys.len, next, dense := false } := by
  obtain ⟨hnz, hlen, hbucket⟩ := hv
  have hslen : (ix.slots.set pos keys.len).val.length = ix.slots.val.length := by simp
  have hcode : keys.len.val = ix.keys.val.length + 1 := by simp [hk]
  have hpos := (List.getElem?_eq_some_iff.mp hh).choose
  have hhead (b : Nat) (pool : List I32) (ht : BucketChain ix.keys.val ix.next.val b pool) :
      b ≤ ix.keys.val.length := by
    cases ht with
    | nil => omega
    | link hkey _ _ _ =>
      have := (List.getElem?_eq_some_iff.mp hkey).choose
      omega
  refine ⟨hslen.symm ▸ hnz, by simp [hk, hn, hlen], ?_⟩
  intro bucket hb
  dsimp only at hb ⊢
  rw [hslen] at hb ⊢
  obtain ⟨code, pool, hslot, hchain, hmem⟩ := hbucket bucket hb
  by_cases heq : pos.val = bucket
  · have hcodeEq : code = head := Option.some.inj (hslot.symm.trans (heq ▸ hh))
    subst code
    refine ⟨keys.len, key :: pool, ?_, ?_, ?_⟩
    · rw [alloc.vec.Vec.set_val_eq, ← heq]
      exact List.getElem?_set_self hpos
    · rw [hk, hn, hcode]
      apply BucketChain.link (getNew _ _)
      · rw [← hlen]
        exact getNew _ _
      · exact hhead _ _ hchain
      · exact hchain.extend _ _
    · intro k hkb
      simp only [List.mem_cons, hk, List.mem_append, List.not_mem_nil, or_false]
      rw [hmem k hkb, or_comm]
  · refine ⟨code, pool, ?_, ?_, ?_⟩
    · exact (List.getElem?_set_ne heq).trans hslot
    · rw [hk, hn]
      exact hchain.extend _ _
    · intro k hkb
      have hne : k ≠ key := by
        intro h
        apply heq
        exact hp.trans (h ▸ hkb)
      simpa [hk, hne] using hmem k hkb

theorem insert_spec (ix : index.KeyIndex) (key : I32) (hv : KeyIndexValid ix)
    (hcap : ix.keys.val.length < Usize.max)
    (hrange : ix.dense = true → 0 ≤ key.val ∧ key.val.toNat < ix.slots.val.length) :
    ix.insert key ⦃ next =>
      KeyIndexValid next ∧ next.dense = ix.dense ∧ next.slots.val.length = ix.slots.val.length ∧
      (next.keys.val = ix.keys.val ∨ next.keys.val = ix.keys.val ++ [key]) ∧
      (∀ k, k ∈ next.keys.val ↔ k ∈ ix.keys.val ∨ k = key) ⦄ := by
  unfold index.KeyIndex.insert
  apply spec_bind (lookup_spec ix hv key)
  intro result hr
  cases result with
  | none =>
    change key ∉ ix.keys.val at hr
    apply spec_bind (alloc.vec.Vec.push_spec ix.keys key hcap)
    intro keys hk
    have hnodup : keys.val.Nodup := by
      rw [hk, List.nodup_append]
      refine ⟨hv.1, List.nodup_singleton _, ?_⟩
      intro a ha b hb h
      exact hr ((h.trans (List.mem_singleton.mp hb)) ▸ ha)
    split
    · rename_i hd
      obtain ⟨h0, hlt⟩ := hrange hd
      apply spec_bind (IScalar.hcast_inBounds_spec .Usize key (by scalar_tac))
      intro pos hpos
      have hp : pos.val = key.val.toNat := by omega
      apply spec_bind (alloc.vec.Vec.index_mut_usize_spec ix.slots pos (by simpa [hp] using hlt))
      rintro ⟨_, back⟩ ⟨_, hback⟩
      simp only [hback]
      have hvd : DenseValid ix := by simpa [hd] using hv.2
      refine ⟨⟨hnodup, ?_⟩, rfl, by simp, Or.inr hk, ?_⟩
      · simpa only [hd, if_true] using denseInsert_valid ix key hvd h0 hlt keys hk pos hp
      · intro k
        simp [hk]
    · rename_i hd
      have hvh : HashValid ix := by simpa [hd] using hv.2
      simp only [lift, bind_tc_ok]
      apply spec_bind (bucket_spec ix key hvh.1)
      intro pos hp
      have hb : pos.val < ix.slots.val.length := hp ▸ Nat.mod_lt _ hvh.1
      apply spec_bind (alloc.vec.Vec.index_usize_spec ix.slots pos hb)
      intro head hh
      have hhn : ix.slots.val[pos.val]? = some head :=
        (List.getElem?_eq_getElem hb).trans (congrArg some hh.symm)
      apply spec_bind (alloc.vec.Vec.push_spec ix.next head (by rw [hvh.2.1]; exact hcap))
      intro next hn
      apply spec_bind (alloc.vec.Vec.index_mut_usize_spec ix.slots pos hb)
      rintro ⟨_, back⟩ ⟨_, hback⟩
      simp only [hback]
      refine ⟨⟨hnodup, hashInsert_valid ix key hvh pos hp head hhn keys hk next hn⟩, ?_,
        by simp, Or.inr hk, ?_⟩
      · exact (Bool.eq_false_iff.mpr hd).symm
      · intro k
        simp [hk]
  | some i =>
    have hm : key ∈ ix.keys.val := List.mem_iff_getElem?.mpr ⟨i.val, hr⟩
    simp only [spec_ok]
    refine ⟨hv, trivial, trivial, Or.inl trivial, ?_⟩
    intro k
    exact ⟨Or.inl, fun h => h.elim id (· ▸ hm)⟩

def IndexOfCompanies (rows : alloc.vec.Vec (I32 × I32)) (ix : index.KeyIndex) : Prop :=
  KeyIndexValid ix ∧ ix.keys.val.length ≤ rows.val.length ∧
    ∀ key, key ∈ ix.keys.val ↔ ∃ row ∈ rows.val, row.1 = key

private theorem keyBuildLoop_spec (rows : alloc.vec.Vec (I32 × I32)) (ix : index.KeyIndex)
    (hv : KeyIndexValid ix) (he : ix.keys.val = [])
    (hd : ix.dense = true → ∀ row ∈ rows.val, 0 ≤ row.1.val ∧
      row.1.val.toNat < ix.slots.val.length) :
    index.KeyIndex.new_loop ⟨0#usize, rows.len⟩ rows ix ⦃ result =>
      IndexOfCompanies rows result ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun (iter, cur) =>
      iter.end = rows.len ∧ iter.start.val ≤ rows.val.length ∧
      KeyIndexValid cur ∧ cur.dense = ix.dense ∧ cur.slots.val.length = ix.slots.val.length ∧
      cur.keys.val.length ≤ iter.start.val ∧
      (∀ key, key ∈ cur.keys.val ↔ ∃ row ∈ rows.val.take iter.start.val, row.1 = key))
    (measure := fun (iter, _) => iter.end.val - iter.start.val)
  · intro ⟨iter, cur⟩ ⟨hend, hs, hvalid, hmode, hslots, hkeys, hmem⟩
    unfold index.KeyIndex.new_loop.body
    by_cases hlt : iter.start.val < iter.end.val
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec _ hlt)
      rintro ⟨o, iter'⟩ ⟨ho, hs', he'⟩
      simp only [ho]
      have hi : iter.start.val < rows.val.length := by simpa [hend] using hlt
      apply spec_bind (alloc.vec.Vec.index_usize_spec rows iter.start hi)
      intro row heq
      change (cur.insert row.1 >>= _) ⦃ _ ⦄
      have hm : row ∈ rows.val := heq.symm ▸ List.getElem_mem _
      have hsize := rows.property
      apply spec_bind (insert_spec cur row.1 hvalid (by omega)
        (fun h => by simpa [hslots] using hd (hmode.symm ▸ h) row hm))
      intro new ⟨hv', hm', hl', hgrow, hmem'⟩
      simp only [spec_ok]
      refine ⟨⟨he'.trans hend, by omega, hv', hm'.trans hmode, hl'.trans hslots, ?_, ?_⟩, ?_⟩
      · rcases hgrow with h | h
        · rw [h, hs']
          omega
        · rw [h, hs']
          simp
          omega
      · intro key
        rw [hs', List.take_succ_eq_append_getElem hi, hmem', hmem, heq]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (⟨x, hx, h⟩ | h)
          · exact ⟨x, Or.inl hx, h⟩
          · exact ⟨_, Or.inr rfl, h.symm⟩
        · rintro ⟨x, hx | rfl, h⟩
          · exact Or.inl ⟨x, hx, h⟩
          · exact Or.inr h.symm
      · rw [he', hs']
        omega
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec _ (by omega))
      rintro ⟨o, iter'⟩ ⟨ho, _⟩
      simp only [ho]
      have hfull : rows.val.length ≤ iter.start.val := by simpa [hend] using show iter.end.val ≤ iter.start.val from by omega
      exact ⟨hvalid, hkeys.trans hs, by simpa [List.take_of_length_le hfull] using hmem⟩
  · exact ⟨rfl, by simp, hv, rfl, rfl, by simp [he], by simp [he]⟩

theorem keyNew_spec (rows : alloc.vec.Vec (I32 × I32)) :
    index.KeyIndex.new rows ⦃ result => IndexOfCompanies rows result ⦄ := by
  unfold index.KeyIndex.new
  apply spec_bind (denseSize_spec rows)
  intro direct hd
  have hsize : (if direct > 0#usize then ok direct
      else if rows.len > 0#usize then ok rows.len else ok 1#usize) ⦃ size =>
    0 < size.val ∧ (direct > 0#usize → size = direct) ⦄ := by
    split
    · rename_i h
      exact ⟨by simpa using h, fun _ => rfl⟩
    · rename_i h
      split
      · rename_i hn
        exact ⟨by simpa using hn, fun hp => False.elim (h hp)⟩
      · exact ⟨by simp, fun hp => False.elim (h hp)⟩
  apply spec_bind hsize
  intro size ⟨hs, he⟩
  apply spec_bind (filled_spec size 0#usize)
  intro slots hslots
  let initial : index.KeyIndex :=
    ⟨alloc.vec.Vec.new I32, slots, alloc.vec.Vec.new Usize, decide (direct > 0#usize)⟩
  have hv : KeyIndexValid initial := by
    refine ⟨by simp [initial], ?_⟩
    by_cases h : direct > 0#usize
    · simp only [initial, h, decide_true, if_true]
      refine ⟨by simp, ?_⟩
      intro key _ hb
      refine ⟨0#usize, ?_, by simp⟩
      rw [hslots, List.getElem?_replicate, if_pos]
      simpa [hslots] using hb
    · simp only [initial, h, decide_false, Bool.false_eq_true, if_false]
      refine ⟨by simpa [hslots] using hs, by simp, ?_⟩
      intro bucket hb
      refine ⟨0#usize, [], ?_, ?_, by simp⟩
      · rw [hslots, List.getElem?_replicate, if_pos]
        simpa [hslots] using hb
      · simpa using (BucketChain.nil (keys := []) (next := []))
  apply keyBuildLoop_spec rows initial hv rfl
  intro h row hm
  have hp : direct > 0#usize := of_decide_eq_true h
  have hpos : 0 < direct.val := by simpa using hp
  have hh := hd (Nat.ne_of_gt hpos) row hm
  simpa [initial, hslots, he hp] using hh

end JoblightCompactRowQ24_optimized
