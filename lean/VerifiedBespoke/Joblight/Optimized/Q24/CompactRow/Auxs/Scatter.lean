import VerifiedBespoke.Joblight.Optimized.Q24.CompactRow.Auxs.Grouping

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open joblight_optimized_compact_q24.optimized

namespace JoblightCompactRowQ24_optimized

private theorem scatterZeros_spec (size : Usize) :
    join.scatter_loop0 ⟨0#usize, size⟩ (alloc.vec.Vec.new I32) ⦃ vec =>
      vec.val.length = size.val ⦄ := by
  have hstep (i : Usize) (_ : i.val < (List.replicate size.val ()).length)
      (v : alloc.vec.Vec I32) (hc : v.val.length + ([0#i32] : List I32).length ≤ Usize.max) :
      v.push 0#i32 ⦃ result => result.val = v.val ++ [0#i32] ⦄ :=
    alloc.vec.Vec.push_spec _ _ (by simpa using hc)
  have hlist : (List.replicate size.val ()).flatMap (fun _ => [0#i32]) =
      List.replicate size.val 0#i32 := by simp [List.flatMap_def]
  have h := rangeAppend_spec (List.replicate size.val ()) (fun _ => [0#i32])
    (fun _ v => v.push 0#i32) hstep ⟨0#usize, size⟩ (alloc.vec.Vec.new I32) (by simp) (by simp)
    (by simpa [hlist] using (show size.val ≤ Usize.max by scalar_tac))
  simp [hlist] at h
  unfold join.scatter_loop0 join.scatter_loop0.body
  exact spec_mono h (fun v hv => by simp [hv])

private theorem scatterPositions_spec (offsets : alloc.vec.Vec Usize) (size : Usize)
    (hb : size.val ≤ offsets.val.length) :
    join.scatter_loop1 ⟨0#usize, size⟩ offsets (alloc.vec.Vec.new Usize) ⦃ vec =>
      vec.val = offsets.val.take size.val ⦄ := by
  let append (i : Usize) (v : alloc.vec.Vec Usize) : Result (alloc.vec.Vec Usize) := do
    let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) offsets i
    v.push x
  have hstep (i : Usize) (hi : i.val < offsets.val.length) (v : alloc.vec.Vec Usize)
      (hc : v.val.length + ([offsets.val[i.val]] : List Usize).length ≤ Usize.max) :
      append i v ⦃ result => result.val = v.val ++ [offsets.val[i.val]] ⦄ := by
    unfold append
    apply spec_bind (alloc.vec.Vec.index_usize_spec offsets i hi)
    intro x hx
    rw [hx]
    exact alloc.vec.Vec.push_spec _ _ (by simpa using hc)
  have hlist (xs : List Usize) : xs.flatMap (fun x => [x]) = xs := by simp
  have h := rangeAppend_spec offsets.val (fun x => [x]) append hstep
    ⟨0#usize, size⟩ (alloc.vec.Vec.new Usize) (by simp) hb
    (by simp [hlist, Nat.min_eq_left hb]; scalar_tac)
  simp [hlist] at h
  unfold join.scatter_loop1 join.scatter_loop1.body
  simp only [append, bind_assoc] at h
  exact h

variable {codeOf : I32 → Nat}

def Scattered (values : alloc.vec.Vec I32) (groups : Nat) (codeOf : I32 → Nat)
    (rows : List (I32 × I32)) : Prop :=
  values.val.length = offset codeOf rows groups ∧
  ∀ g < groups, ∀ j x, (selected codeOf rows g)[j]? = some x →
    values.val[offset codeOf rows g + j]? = some x

private def Scattering (values : alloc.vec.Vec I32) (positions : alloc.vec.Vec Usize)
    (groups : Nat) (codeOf : I32 → Nat) (rows processed : List (I32 × I32)) : Prop :=
  values.val.length = offset codeOf rows groups ∧ positions.val.length = groups ∧
  ∀ g < groups,
    uget positions g = some (offset codeOf rows g + (selected codeOf processed g).length) ∧
    ∀ j x, (selected codeOf processed g)[j]? = some x →
      values.val[offset codeOf rows g + j]? = some x

private theorem scatterLoop_spec (rows : alloc.vec.Vec (I32 × I32)) (ix : index.KeyIndex)
    (ids : alloc.vec.Vec Usize) (groups : Nat)
    (hcode : ∀ key, join.group_code ix ids key ⦃ c => c.val = codeOf key ⦄)
    (hbound : ∀ key, codeOf key ≤ groups)
    (values : alloc.vec.Vec I32) (positions : alloc.vec.Vec Usize)
    (hinit : Scattering values positions groups codeOf rows.val []) :
    join.scatter_loop2 ⟨0#usize, rows.len⟩ rows ix ids values positions ⦃ result =>
      Scattered result groups codeOf rows.val ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun (iter, values, positions) =>
      iter.end = rows.len ∧ iter.start.val ≤ rows.val.length ∧
      Scattering values positions groups codeOf rows.val (rows.val.take iter.start.val))
    (measure := fun (iter, _, _) => iter.end.val - iter.start.val)
  · intro ⟨iter, values, positions⟩ ⟨hend, hs, hv, hp, hsc⟩
    unfold join.scatter_loop2.body
    by_cases hlt : iter.start.val < iter.end.val
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec _ hlt)
      rintro ⟨o, iter'⟩ ⟨ho, hs', he'⟩
      simp only [ho]
      have hi : iter.start.val < rows.val.length := by simpa [hend] using hlt
      have hnextBound : iter'.start.val ≤ rows.val.length := by omega
      let processed := rows.val.take iter.start.val
      have hprefix : rows.val.take iter'.start.val = processed ++ [rows.val[iter.start.val]] := by
        rw [hs', List.take_succ_eq_append_getElem hi]
      apply spec_bind (alloc.vec.Vec.index_usize_spec rows iter.start hi)
      intro row hr
      change (join.group_code ix ids row.1 >>= _) ⦃ _ ⦄
      simp only [← hr] at hprefix
      apply spec_bind (hcode row.1)
      intro code hc
      by_cases hn : code ≠ 0#usize
      · simp only [bne_iff_ne, if_pos hn]
        have hpos : 0 < code.val := by
          by_contra! h
          exact hn (UScalar.eq_of_val_eq (by simp; omega))
        apply spec_bind (Usize.sub_spec (x := code) (y := 1#usize) (by simp; omega))
        intro g hg
        have he : codeOf row.1 = g.val + 1 := by simp at hg; omega
        have hb := hbound row.1
        have hgb : g.val < groups := by omega
        have hposGet := (hsc g.val hgb).1
        apply spec_bind (usizeIndex_spec positions g _ hposGet)
        intro pos hposVal
        change pos.val = offset codeOf rows.val g.val + (selected codeOf processed g.val).length at hposVal
        have hselected : selected codeOf (rows.val.take iter'.start.val) g.val =
            selected codeOf processed g.val ++ [row.2] := by
          rw [hprefix, selected_append]
          simp [selected, he]
        have hslen := (selected_prefix codeOf rows.val iter'.start.val g.val).length_le
        rw [hselected, List.length_append, List.length_singleton] at hslen
        have hsuc := offset_succ codeOf rows.val g.val
        have hmono := offset_mono codeOf rows.val (show g.val + 1 ≤ groups by omega)
        have hpb : pos.val < values.val.length := by omega
        apply spec_bind (alloc.vec.Vec.index_mut_usize_spec values pos hpb)
        rintro ⟨_, vback⟩ ⟨_, hvback⟩
        have hvmax := values.property
        apply spec_bind (Usize.add_spec (x := pos) (y := 1#usize) (by simp; omega))
        intro next hn'
        have hpg : g.val < positions.val.length := hp.symm ▸ hgb
        apply spec_bind (alloc.vec.Vec.index_mut_usize_spec positions g hpg)
        rintro ⟨_, pback⟩ ⟨_, hpback⟩
        simp only [hvback, hpback]
        refine ⟨⟨he'.trans hend, hnextBound, by simpa using hv, by simpa using hp, ?_⟩, ?_⟩
        · intro k hk
          by_cases eq : g.val = k
          · subst k
            rw [hselected, uget_set_eq _ _ _ hpg]
            refine ⟨by simp [hn', hposVal, Nat.add_assoc], ?_⟩
            intro j x hj
            by_cases hjlt : j < (selected codeOf processed g.val).length
            · rw [List.getElem?_append_left hjlt] at hj
              rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega)]
              exact (hsc g.val hgb).2 j x hj
            · have hlen := (List.getElem?_eq_some_iff.mp hj).choose
              have hjeq : j = (selected codeOf processed g.val).length := by
                simp only [List.length_append, List.length_singleton] at hlen
                omega
              rw [List.getElem?_append_right (by omega), hjeq] at hj
              simp at hj
              have heqPos : offset codeOf rows.val g.val + j = pos.val := by
                rw [hjeq, hposVal]
              rw [alloc.vec.Vec.set_val_eq, heqPos, List.getElem?_set_self hpb, hj]
          · have hne : codeOf row.1 ≠ k + 1 := by omega
            have hsame : selected codeOf (rows.val.take iter'.start.val) k =
                selected codeOf processed k := by
              rw [hprefix, selected_append]
              simp [selected, hne]
            rw [hsame, uget_set_ne _ _ _ eq]
            refine ⟨(hsc k hk).1, ?_⟩
            intro j x hj
            have hpre := (selected_prefix codeOf rows.val iter.start.val k).length_le
            have hjlt := (List.getElem?_eq_some_iff.mp hj).choose
            change j < (selected codeOf processed k).length at hjlt
            change (selected codeOf processed k).length ≤ (selected codeOf rows.val k).length at hpre
            have hsuck := offset_succ codeOf rows.val k
            have hnepos : pos.val ≠ offset codeOf rows.val k + j := by
              rcases Nat.lt_or_gt_of_ne eq with h | h
              · have hm := offset_mono codeOf rows.val (show g.val + 1 ≤ k by omega)
                omega
              · have hm := offset_mono codeOf rows.val (show k + 1 ≤ g.val by omega)
                omega
            rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne hnepos]
            exact (hsc k hk).2 j x hj
        · rw [he', hs']
          omega
      · simp only [bne_iff_ne, if_neg hn]
        have hz : codeOf row.1 = 0 := by
          have h : code = 0#usize := not_not.mp hn
          simpa [h] using hc.symm
        refine ⟨⟨he'.trans hend, hnextBound, hv, hp, ?_⟩, ?_⟩
        · intro k hk
          rw [hprefix, selected_append]
          simpa [selected, hz] using hsc k hk
        · rw [he', hs']
          omega
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec _ (by omega))
      rintro ⟨o, iter'⟩ ⟨ho, _⟩
      simp only [ho]
      have hfull : rows.val.length ≤ iter.start.val := by
        simpa [hend] using show iter.end.val ≤ iter.start.val from by omega
      refine ⟨hv, fun g hg => ?_⟩
      simpa only [List.take_of_length_le hfull] using (hsc g hg).2
  · exact ⟨rfl, by simp, by simpa using hinit⟩

theorem scatter_spec (rows : alloc.vec.Vec (I32 × I32)) (ix : index.KeyIndex)
    (ids : alloc.vec.Vec Usize) (groups : Usize)
    (hcode : ∀ key, join.group_code ix ids key ⦃ c => c.val = codeOf key ⦄)
    (hbound : ∀ key, codeOf key ≤ groups.val)
    (offsets : alloc.vec.Vec Usize) (ho : Offsets offsets groups.val codeOf rows.val) :
    join.scatter rows ix ids offsets groups ⦃ values =>
      Scattered values groups.val codeOf rows.val ⦄ := by
  unfold join.scatter
  apply spec_bind (usizeIndex_spec offsets groups _ (ho.2 _ (Nat.le_refl _)))
  intro size hsize
  apply spec_bind (scatterZeros_spec size)
  intro values hv
  apply spec_bind (scatterPositions_spec offsets groups (by rw [ho.1]; omega))
  intro positions hp
  apply scatterLoop_spec rows ix ids groups.val hcode hbound values positions
  refine ⟨hv.trans hsize, by simp [hp, ho.1], ?_⟩
  intro g hg
  have hpos : uget positions g = uget offsets g := by
    unfold uget
    rw [hp, List.getElem?_take]
    simp [hg]
  simp [selected, hpos, ho.2 g (Nat.le_of_lt hg)]

theorem scattered_slice (rows : List (I32 × I32)) (groups : Nat) (v : alloc.vec.Vec I32)
    (hv : Scattered v groups codeOf rows) (g : Nat) (hg : g < groups)
    (start stop : Usize) (hs : start.val = offset codeOf rows g)
    (he : stop.val = offset codeOf rows (g + 1)) :
    companySlice v start stop = selected codeOf rows g := by
  have hb : stop.val ≤ v.val.length := by
    rw [he, hv.1]
    exact offset_mono codeOf rows (by omega)
  have hwidth : stop.val - start.val = (selected codeOf rows g).length := by
    rw [he, hs, offset_succ]
    omega
  unfold companySlice
  apply List.ext_getElem
  · simp [List.length_drop, List.length_take, Nat.min_eq_left hb, hwidth]
  · intro i _ hi
    have hc := hv.2 g hg i ((selected codeOf rows g)[i]) (List.getElem?_eq_getElem hi)
    have hlt : start.val + i < stop.val := by omega
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, List.getElem?_drop, List.getElem?_take, if_pos hlt, hs]
    exact hc

end JoblightCompactRowQ24_optimized
