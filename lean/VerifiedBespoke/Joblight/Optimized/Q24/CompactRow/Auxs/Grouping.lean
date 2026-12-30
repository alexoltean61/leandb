import VerifiedBespoke.Joblight.Optimized.Q24.CompactRow.Auxs.TitleCounts

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open joblight_optimized_compact_q24.optimized

namespace JoblightCompactRowQ24_optimized

variable (codeOf : I32 → Nat)

def selected (rows : List (I32 × I32)) (g : Nat) : List I32 :=
  (rows.filter fun row => decide (codeOf row.1 = g + 1)).map Prod.snd

def offset (rows : List (I32 × I32)) (g : Nat) : Nat :=
  (rows.filter fun row => decide (0 < codeOf row.1 ∧ codeOf row.1 ≤ g)).length

theorem selected_append (rows suffix : List (I32 × I32)) (g : Nat) :
    selected codeOf (rows ++ suffix) g = selected codeOf rows g ++ selected codeOf suffix g := by
  simp [selected, List.filter_append]

theorem offset_zero (rows : List (I32 × I32)) : offset codeOf rows 0 = 0 := by
  simp [offset]
  intro a b hmem hpos heq
  omega

theorem offset_succ (rows : List (I32 × I32)) (g : Nat) :
    offset codeOf rows (g + 1) = offset codeOf rows g + (selected codeOf rows g).length := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have hc : codeOf row.1 ≤ g ∨ codeOf row.1 = g + 1 ∨ g + 1 < codeOf row.1 := by omega
    rcases hc with h | h | h
    · by_cases hp : 0 < codeOf row.1
      · have hne : codeOf row.1 ≠ g + 1 := by omega
        simp [offset, selected, hp, h, show codeOf row.1 ≤ g + 1 by omega, hne] at ih ⊢
        omega
      · simpa [offset, selected, hp, show codeOf row.1 ≠ g + 1 by omega] using ih
    · simp [offset, selected, h] at ih ⊢
      omega
    · have hn : ¬ codeOf row.1 ≤ g := by omega
      have hn' : ¬ codeOf row.1 ≤ g + 1 := by omega
      simpa [offset, selected, hn, hn', show codeOf row.1 ≠ g + 1 by omega] using ih

theorem offset_mono (rows : List (I32 × I32)) : Monotone (offset codeOf rows) :=
  monotone_nat_of_le_succ fun g => by rw [offset_succ]; omega

theorem offset_le_length (rows : List (I32 × I32)) (g : Nat) :
    offset codeOf rows g ≤ rows.length := List.length_filter_le ..

theorem selected_prefix (rows : List (I32 × I32)) (i g : Nat) :
    selected codeOf (rows.take i) g <+: selected codeOf rows g := by
  refine ⟨selected codeOf (rows.drop i) g, ?_⟩
  rw [← selected_append, List.take_append_drop]

variable {codeOf}

def Counts (v : alloc.vec.Vec Usize) (groups : Nat) (codeOf : I32 → Nat)
    (rows : List (I32 × I32)) : Prop :=
  v.val.length = groups ∧ ∀ g < groups, uget v g = some (selected codeOf rows g).length

def Offsets (v : alloc.vec.Vec Usize) (groups : Nat) (codeOf : I32 → Nat)
    (rows : List (I32 × I32)) : Prop :=
  v.val.length = groups + 1 ∧ ∀ g ≤ groups, uget v g = some (offset codeOf rows g)

theorem countRows_spec (rows : alloc.vec.Vec (I32 × I32)) (ix : index.KeyIndex)
    (ids : alloc.vec.Vec Usize) (groups : Usize)
    (hcode : ∀ key, join.group_code ix ids key ⦃ c => c.val = codeOf key ⦄)
    (hbound : ∀ key, codeOf key ≤ groups.val) :
    join.count_rows rows ix ids groups ⦃ counts => Counts counts groups.val codeOf rows.val ⦄ := by
  unfold join.count_rows
  apply spec_bind (filled_spec groups 0#usize)
  intro zeros hz
  apply loop.spec_decr_nat
    (inv := fun (iter, counts) =>
      iter.end = rows.len ∧ iter.start.val ≤ rows.val.length ∧
      Counts counts groups.val codeOf (rows.val.take iter.start.val))
    (measure := fun (iter, _) => iter.end.val - iter.start.val)
  · intro ⟨iter, counts⟩ ⟨hend, hs, hl, hcounts⟩
    unfold join.count_rows_loop.body
    by_cases hlt : iter.start.val < iter.end.val
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec _ hlt)
      rintro ⟨o, iter'⟩ ⟨ho, hs', he'⟩
      simp only [ho]
      have hi : iter.start.val < rows.val.length := by simpa [hend] using hlt
      have hnextBound : iter'.start.val ≤ rows.val.length := by omega
      have hprefix : rows.val.take iter'.start.val =
          rows.val.take iter.start.val ++ [rows.val[iter.start.val]] := by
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
        have hgb : g.val < groups.val := by omega
        apply spec_bind (usizeIndexMut_spec counts g _ (hcounts g.val hgb))
        rintro ⟨old, back⟩ ⟨hold, hback⟩
        have hslen := List.length_filter_le (fun pair => decide (codeOf pair.1 = g.val + 1))
          (rows.val.take iter.start.val)
        have hrmax := rows.property
        simp only [List.length_take] at hslen
        apply spec_bind (Usize.add_spec (x := old) (y := 1#usize) (by
          simp [hold, selected]
          omega))
        intro new hnew
        simp only [hback]
        refine ⟨⟨he'.trans hend, hnextBound, by simpa using hl, ?_⟩, ?_⟩
        · intro j hj
          rw [hprefix, selected_append]
          by_cases heq : g.val = j
          · subst j
            rw [uget_set_eq _ _ _ (hl.symm ▸ hgb)]
            simp [hnew, hold, selected, he]
          · rw [uget_set_ne _ _ _ heq, hcounts j hj]
            have hne : codeOf row.1 ≠ j + 1 := by omega
            simp [selected, hne]
        · rw [he', hs']
          omega
      · simp only [bne_iff_ne, if_neg hn] at ⊢
        have hz' : codeOf row.1 = 0 := by
          have h : code = 0#usize := not_not.mp hn
          simpa [h] using hc.symm
        refine ⟨⟨he'.trans hend, hnextBound, hl, ?_⟩, ?_⟩
        · intro g hg
          rw [hprefix, selected_append]
          simpa [selected, hz'] using hcounts g hg
        · rw [he', hs']
          omega
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec _ (by omega))
      rintro ⟨o, iter'⟩ ⟨ho, _⟩
      simp only [ho]
      have hfull : rows.val.length ≤ iter.start.val := by
        simpa [hend] using show iter.end.val ≤ iter.start.val from by omega
      exact ⟨hl, by simpa [List.take_of_length_le hfull] using hcounts⟩
  · refine ⟨rfl, by simp, by simp [hz], ?_⟩
    intro g hg
    simp [selected, uget_replicate zeros hz hg]

theorem prefixOffsets_spec (rows : alloc.vec.Vec (I32 × I32)) (groups : Nat)
    (counts : alloc.vec.Vec Usize) (hc : Counts counts groups codeOf rows.val)
    (hg : groups < Usize.max) :
    join.prefix_offsets counts ⦃ offsets => Offsets offsets groups codeOf rows.val ⦄ := by
  unfold join.prefix_offsets
  apply spec_bind (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) 0#usize (by simp; scalar_tac))
  intro initial hinitial
  apply loop.spec_decr_nat
    (inv := fun (iter, offsets, sum) =>
      iter.end = counts.len ∧ iter.start.val ≤ groups ∧
      Offsets offsets iter.start.val codeOf rows.val ∧
      sum.val = offset codeOf rows.val iter.start.val)
    (measure := fun (iter, _, _) => iter.end.val - iter.start.val)
  · intro ⟨iter, offsets, sum⟩ ⟨hend, hs, ⟨hl, hoff⟩, hsum⟩
    unfold join.prefix_offsets_loop.body
    by_cases hlt : iter.start.val < iter.end.val
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec _ hlt)
      rintro ⟨o, iter'⟩ ⟨ho, hs', he'⟩
      simp only [ho]
      have hi : iter.start.val < groups := by simpa [hend, hc.1] using hlt
      apply spec_bind (usizeIndex_spec counts iter.start _ (hc.2 _ hi))
      intro count hcount
      have hsum' : sum.val + count.val = offset codeOf rows.val iter'.start.val := by
        rw [hs', offset_succ, hsum, hcount]
      have hmax : sum.val + count.val ≤ Usize.max :=
        hsum'.symm ▸ (offset_le_length codeOf rows.val iter'.start.val).trans rows.property
      apply spec_bind (Usize.add_spec (x := sum) (y := count) hmax)
      intro next hnext
      apply spec_bind (alloc.vec.Vec.push_spec offsets next (by omega))
      intro new hnew
      have hnextBound : iter'.start.val ≤ groups := by omega
      refine ⟨⟨he'.trans hend, hnextBound, ?_, hnext.trans hsum'⟩, ?_⟩
      · refine ⟨by simp [hnew, hl, hs'], ?_⟩
        intro i hb
        change i ≤ iter'.start.val at hb
        unfold uget
        rw [hnew]
        by_cases eq : i = iter'.start.val
        · subst i
          have he : offsets.val.length = iter'.start.val := hl.trans hs'.symm
          rw [← he, List.getElem?_append_right (Nat.le_refl _)]
          simpa [he] using hnext.trans hsum'
        · exact (congrArg (Option.map UScalar.val) (List.getElem?_append_left (by omega))).trans
            (hoff i (by omega))
      · rw [he', hs']
        omega
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec _ (by omega))
      rintro ⟨o, iter'⟩ ⟨ho, _⟩
      simp only [ho]
      have hfull : iter.start.val = groups := by
        have hge : groups ≤ iter.start.val := by simpa [hend, hc.1] using
          show iter.end.val ≤ iter.start.val from by omega
        omega
      exact ⟨hl.trans (congrArg (· + 1) hfull), fun j hj => hoff j (hfull.symm ▸ hj)⟩
  · refine ⟨rfl, by simp, ⟨by simp [hinitial], ?_⟩, by simp [offset_zero]⟩
    intro g hg
    have h : g = 0 := by simpa using hg
    simp [uget, h, hinitial, offset_zero]

end JoblightCompactRowQ24_optimized
