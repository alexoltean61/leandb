import VerifiedBespoke.Joblight.Optimized.Q24.CompactRow.Auxs.Scatter

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open joblight_optimized_compact_q24.optimized
open joblight_optimized_compact_q24.optimized.compact.q24

namespace JoblightCompactRowQ24_optimized

private theorem titlesFor_eq (db : CompactDb) (ix : index.KeyIndex) (g : Nat) (movie : I32)
    (h : ix.keys.val[g]? = some movie) :
    titlesFor ix g db.title_ids.val = matchingTitles db movie := by
  unfold titlesFor matchingTitles
  congr 1
  funext title
  simp only [h, Option.some.injEq]
  exact decide_eq_decide.mpr eq_comm

private theorem selected_eq (db : CompactDb) (ix : index.KeyIndex) (hv : KeyIndexValid ix)
    (g : Nat) (movie : I32) (hm : ix.keys.val[g]? = some movie)
    (ht : movie ∈ db.title_ids.val) :
    selected (classify ix db.title_ids.val) db.movie_companies.val g =
      matchingCompanies db movie := by
  unfold selected matchingCompanies
  congr 2
  funext row
  apply decide_eq_decide.mpr
  have hmovie := idxOf_of_getKey ix hv movie g hm
  constructor
  · intro he
    unfold classify at he
    split at he
    · rename_i hp
      have hidx := Nat.add_right_cancel he
      have hlt := List.idxOf_lt_length_iff.mpr hp.2
      have hget := List.getElem_idxOf hlt
      have hget? := (List.getElem?_eq_getElem hlt).trans (congrArg some hget)
      rw [hidx, hm] at hget?
      exact (Option.some.inj hget?).symm
    · omega
  · intro he
    have hmem := List.mem_iff_getElem?.mpr ⟨g, hm⟩
    simp [he, classify, ht, hmem, hmovie]

private theorem matches_of_scattered (db : CompactDb) (ix : index.KeyIndex)
    (hc : IndexOfCompanies db.movie_companies ix) (counts ids : alloc.vec.Vec Usize)
    (htitle : TitleCounts ix db.title_ids.val counts ids)
    (offsets : alloc.vec.Vec Usize) (values : alloc.vec.Vec I32)
    (ho : Offsets offsets ix.keys.val.length (classify ix db.title_ids.val) db.movie_companies.val)
    (hv : Scattered values ix.keys.val.length (classify ix db.title_ids.val) db.movie_companies.val) :
    CompanyIndexMatches db ⟨ix, counts, ⟨offsets, values⟩⟩ := by
  intro movie
  apply spec_mono (lookup_spec ix hc.1 movie)
  intro group hgroup
  cases group with
  | none =>
    change movie ∉ ix.keys.val at hgroup
    have hf : db.movie_companies.val.filter (fun row => decide (row.1 = movie)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro row hr he
      exact hgroup ((hc.2.2 movie).mpr ⟨row, hr, of_decide_eq_true he⟩)
    simp [matchingCompanies, hf]
  | some g =>
    change ix.keys.val[g.val]? = some movie at hgroup
    have hg := (List.getElem?_eq_some_iff.mp hgroup).choose
    have hstart := ho.2 g.val (Nat.le_of_lt hg)
    have hstop := ho.2 (g.val + 1) (Nat.succ_le_of_lt hg)
    have hcount := (htitle.2.2 g.val hg).1
    obtain ⟨start, hs, hstart⟩ := Option.map_eq_some_iff.mp hstart
    obtain ⟨stop, he, hstop⟩ := Option.map_eq_some_iff.mp hstop
    obtain ⟨count, hn, hcount⟩ := Option.map_eq_some_iff.mp hcount
    refine ⟨start, stop, count, hs, he, hn, ?_, ?_, ?_, ?_⟩
    · rw [hstart, hstop]
      exact offset_mono _ _ (Nat.le_succ _)
    · rw [hstop, hv.1]
      exact offset_mono _ _ (Nat.succ_le_of_lt hg)
    · exact hcount.trans (congrArg List.length (titlesFor_eq db ix _ movie hgroup))
    · intro hpositive
      have ht : movie ∈ db.title_ids.val := by
        by_contra hm
        have hnil : titlesFor ix g.val db.title_ids.val = [] := by
          unfold titlesFor
          apply List.filter_eq_nil_iff.mpr
          intro title ht h
          exact hm ((Option.some.inj (hgroup.symm.trans (of_decide_eq_true h))).symm ▸ ht)
        exact hpositive (by simpa [hnil] using hcount)
      exact (scattered_slice _ _ _ hv _ hg start stop hstart hstop).trans
        (selected_eq db ix hc.1 _ movie hgroup ht)

theorem companyIndex_spec (db : CompactDb) (hin : InputCapacity db) :
    q24.CompanyIndex.new db.title_ids db.movie_companies ⦃ ix => CompanyIndexMatches db ix ⦄ := by
  unfold q24.CompanyIndex.new
  apply spec_bind (keyNew_spec db.movie_companies)
  intro ix hx
  unfold index.KeyIndex.len
  simp only [bind_tc_ok]
  let groups := ix.keys.len
  apply spec_bind (filled_spec groups 0#usize)
  intro zeros hz
  apply spec_bind (titleCounts_spec db.title_ids ix hx.1 zeros (by simpa [groups] using hz))
  rintro ⟨counts, ids⟩ htitle
  change (join.group_column db.movie_companies ix ids groups >>= _) ⦃ _ ⦄
  unfold join.group_column
  simp only [bind_assoc]
  have hcode := groupCode_spec ix db.title_ids.val hx.1 counts ids htitle
  have hbound (key : I32) : classify ix db.title_ids.val key ≤ groups.val := by
    simpa [groups] using classify_le ix db.title_ids.val key
  apply spec_bind (countRows_spec db.movie_companies ix ids groups hcode hbound)
  intro rowCounts hrows
  have hmax : groups.val < Usize.max := by
    simpa [groups] using hx.2.1.trans_lt hin.2.2
  apply spec_bind (prefixOffsets_spec db.movie_companies groups.val rowCounts hrows hmax)
  intro offsets hoff
  apply spec_bind (scatter_spec db.movie_companies ix ids groups hcode hbound offsets hoff)
  intro values hvalues
  simp only [bind_tc_ok, spec_ok]
  apply matches_of_scattered db ix hx counts ids htitle offsets values
  · simpa [groups] using hoff
  · simpa [groups] using hvalues

end JoblightCompactRowQ24_optimized
