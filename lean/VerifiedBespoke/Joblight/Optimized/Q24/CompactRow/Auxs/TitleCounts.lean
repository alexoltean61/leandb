import VerifiedBespoke.Joblight.Optimized.Q24.CompactRow.Auxs.KeyBuild

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open joblight_optimized_compact_q24.optimized

namespace JoblightCompactRowQ24_optimized

def uget (v : alloc.vec.Vec Usize) (i : Nat) : Option Nat :=
  v.val[i]?.map UScalar.val

theorem usizeIndex_spec (v : alloc.vec.Vec Usize) (i : Usize) (n : Nat)
    (hn : uget v i.val = some n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) v i ⦃ x => x.val = n ⦄ := by
  obtain ⟨x, hx, hv⟩ := Option.map_eq_some_iff.mp hn
  exact spec_mono (index_of_getElem? v i hx) (fun y h => congrArg UScalar.val h |>.trans hv)

theorem usizeIndexMut_spec (v : alloc.vec.Vec Usize) (i : Usize) (n : Nat)
    (hn : uget v i.val = some n) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) v i ⦃ x back =>
      x.val = n ∧ back = v.set i ⦄ := by
  obtain ⟨x, hx, hv⟩ := Option.map_eq_some_iff.mp hn
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hx
  apply spec_mono (alloc.vec.Vec.index_mut_usize_spec v i hi)
  rintro ⟨y, back⟩ ⟨hy, hb⟩
  exact ⟨congrArg UScalar.val (hy.trans he) |>.trans hv, hb⟩

theorem uget_set_eq (v : alloc.vec.Vec Usize) (i : Usize) (x : Usize)
    (hi : i.val < v.val.length) :
    uget (v.set i x) i.val = some x.val := by
  simp [uget, alloc.vec.Vec.set_val_eq, List.getElem?_set_self hi]

theorem uget_set_ne (v : alloc.vec.Vec Usize) (i : Usize) (x : Usize) {j : Nat}
    (hne : i.val ≠ j) : uget (v.set i x) j = uget v j := by
  simp [uget, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne hne]

theorem uget_replicate (v : alloc.vec.Vec Usize) {groups : Nat} {value : Usize}
    (h : v.val = List.replicate groups value) {i : Nat} (hi : i < groups) :
    uget v i = some value.val := by simp [uget, h, hi]

theorem idxOf_of_getKey (ix : index.KeyIndex) (hv : KeyIndexValid ix)
    (key : I32) (g : Nat) (h : ix.keys.val[g]? = some key) :
    ix.keys.val.idxOf key = g := by
  obtain ⟨hb, he⟩ := List.getElem?_eq_some_iff.mp h
  rw [← he]
  exact hv.1.idxOf_getElem g hb

def titlesFor (ix : index.KeyIndex) (g : Nat) (titles : List I32) : List I32 :=
  titles.filter fun title => decide (ix.keys.val[g]? = some title)

def TitleCounts (ix : index.KeyIndex) (titles : List I32)
    (counts groups : alloc.vec.Vec Usize) : Prop :=
  counts.val.length = ix.keys.val.length ∧ groups.val.length = ix.keys.val.length ∧
    ∀ g < ix.keys.val.length,
      uget counts g = some (titlesFor ix g titles).length ∧
      uget groups g = some (if (titlesFor ix g titles).isEmpty then 0 else g + 1)

theorem titleCounts_spec (titles : alloc.vec.Vec I32) (ix : index.KeyIndex)
    (hv : KeyIndexValid ix) (zeros : alloc.vec.Vec Usize)
    (hz : zeros.val = List.replicate ix.keys.val.length 0#usize) :
    q24.CompanyIndex.new_loop ⟨0#usize, titles.len⟩ titles ix zeros zeros ⦃ result =>
      TitleCounts ix titles.val result.1 result.2 ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun (iter, counts, groups) =>
      iter.end = titles.len ∧ iter.start.val ≤ titles.val.length ∧
      TitleCounts ix (titles.val.take iter.start.val) counts groups)
    (measure := fun (iter, _, _) => iter.end.val - iter.start.val)
  · intro ⟨iter, counts, groups⟩ ⟨hend, hs, hlc, hlg, hcounts⟩
    unfold q24.CompanyIndex.new_loop.body
    by_cases hlt : iter.start.val < iter.end.val
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec _ hlt)
      rintro ⟨o, iter'⟩ ⟨ho, hs', he'⟩
      simp only [ho]
      have hi : iter.start.val < titles.val.length := by simpa [hend] using hlt
      have hnextBound : iter'.start.val ≤ titles.val.length := by omega
      have hprefix : titles.val.take iter'.start.val =
          titles.val.take iter.start.val ++ [titles.val[iter.start.val]] := by
        rw [hs', List.take_succ_eq_append_getElem hi]
      apply spec_bind (alloc.vec.Vec.index_usize_spec titles iter.start hi)
      intro title ht
      simp only [← ht] at hprefix
      apply spec_bind (lookup_spec ix hv title)
      intro found hf
      cases found with
      | none =>
        change title ∉ ix.keys.val at hf
        refine ⟨⟨he'.trans hend, hnextBound, hlc, hlg, ?_⟩, ?_⟩
        · intro g hg
          have hn : ix.keys.val[g]? ≠ some title :=
            fun h => hf (List.mem_iff_getElem?.mpr ⟨g, h⟩)
          simpa [hprefix, titlesFor, List.filter_append, hn] using hcounts g hg
        · rw [he', hs']
          omega
      | some g =>
        change ix.keys.val[g.val]? = some title at hf
        have hg := (List.getElem?_eq_some_iff.mp hf).choose
        have hc := (hcounts g.val hg).1
        apply spec_bind (usizeIndexMut_spec counts g _ hc)
        rintro ⟨old, back⟩ ⟨hold, hback⟩
        have hlen : (titlesFor ix g.val (titles.val.take iter.start.val)).length ≤
            (titles.val.take iter.start.val).length := List.length_filter_le ..
        have htlen := titles.property
        simp only [List.length_take] at hlen
        have hsize : old.val + (1#usize).val ≤ Usize.max := by
          simp [hold]
          omega
        apply spec_bind (Usize.add_spec (x := old) (y := 1#usize) hsize)
        intro inc hinc
        have hgmax := ix.keys.property
        apply spec_bind (Usize.add_spec (x := g) (y := 1#usize) (by simp; omega))
        intro code hcode
        have hgb : g.val < groups.val.length := by omega
        apply spec_bind (alloc.vec.Vec.index_mut_usize_spec groups g hgb)
        rintro ⟨_, back'⟩ ⟨_, hback'⟩
        simp only [hback, hback']
        refine ⟨⟨he'.trans hend, hnextBound, by simpa using hlc, by simpa using hlg, ?_⟩, ?_⟩
        · intro j hj
          by_cases hgj : g.val = j
          · subst j
            rw [uget_set_eq counts g inc (by omega), uget_set_eq groups g code hgb]
            simp [hprefix, titlesFor, hf, hinc, hold, hcode]
          · have hn : ix.keys.val[j]? ≠ some title := by
              intro hjt
              exact hgj ((idxOf_of_getKey ix hv title g.val hf).symm.trans
                (idxOf_of_getKey ix hv title j hjt))
            rw [uget_set_ne _ _ _ hgj, uget_set_ne _ _ _ hgj]
            simpa [hprefix, titlesFor, List.filter_append, hn] using hcounts j hj
        · rw [he', hs']
          omega
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec _ (by omega))
      rintro ⟨o, iter'⟩ ⟨ho, _⟩
      simp only [ho]
      have hfull : titles.val.length ≤ iter.start.val := by
        simpa [hend] using show iter.end.val ≤ iter.start.val from by omega
      exact ⟨hlc, hlg, by simpa only [List.take_of_length_le hfull] using hcounts⟩
  · refine ⟨rfl, by simp, by simp [hz], by simp [hz], ?_⟩
    intro g hg
    simp [titlesFor, uget_replicate zeros hz hg]

def classify (ix : index.KeyIndex) (titles : List I32) (key : I32) : Nat :=
  if key ∈ titles ∧ key ∈ ix.keys.val then ix.keys.val.idxOf key + 1 else 0

theorem classify_le (ix : index.KeyIndex) (titles : List I32) (key : I32) :
    classify ix titles key ≤ ix.keys.val.length := by
  unfold classify
  split
  · exact Nat.succ_le_of_lt (List.idxOf_lt_length_iff.mpr ‹_ ∧ _›.2)
  · exact Nat.zero_le _

theorem groupCode_spec (ix : index.KeyIndex) (titles : List I32) (hv : KeyIndexValid ix)
    (counts codes : alloc.vec.Vec Usize) (hc : TitleCounts ix titles counts codes) (key : I32) :
    join.group_code ix codes key ⦃ code => code.val = classify ix titles key ⦄ := by
  unfold join.group_code
  apply spec_bind (lookup_spec ix hv key)
  intro group hg
  cases group with
  | none =>
    change key ∉ ix.keys.val at hg
    simp [classify, hg, spec_ok]
  | some g =>
    change ix.keys.val[g.val]? = some key at hg
    have hb := (List.getElem?_eq_some_iff.mp hg).choose
    have hm : key ∈ ix.keys.val := List.mem_iff_getElem?.mpr ⟨g.val, hg⟩
    have he := idxOf_of_getKey ix hv key g.val hg
    have hf : (titlesFor ix g.val titles).isEmpty = true ↔ key ∉ titles := by
      simp [titlesFor, hg, List.filter_eq_nil_iff, fun t : I32 => eq_comm (a := key) (b := t)]
      exact ⟨fun h hm => h key hm rfl, fun h a ha he => h (IScalar.eq_of_val_eq he ▸ ha)⟩
    apply usizeIndex_spec
    have hcodes := (hc.2.2 g.val hb).2
    by_cases ht : key ∈ titles
    · have hn : ¬ (titlesFor ix g.val titles).isEmpty = true := fun h => (hf.mp h) ht
      simpa [classify, ht, hm, he, hn] using hcodes
    · simpa [classify, ht, hf.mpr ht] using hcodes

end JoblightCompactRowQ24_optimized
