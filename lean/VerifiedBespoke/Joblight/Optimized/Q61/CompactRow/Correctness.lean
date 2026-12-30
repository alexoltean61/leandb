import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Contract
import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Auxs.Relate

open Aeneas Aeneas.Std joblight_optimized_compact_q61
open scoped JoblightCompactRowQ61_optimized

namespace JoblightCompactRowQ61_optimized

open optimized.compact.q61 schema
open alloc.vec (Vec)

private theorem eligible_of_matches (db : CompactDb) (r : RowTMiMiIdxCiMk)
    (hm : Matches db r) : Eligible db r.t_id := by
  obtain ⟨ht, hm, hx, hc, hk⟩ := (matches_iff_values db r).mp hm
  exact ⟨⟨_, (mem_valuesFor _ _ _).mp hx⟩, ⟨_, (mem_valuesFor _ _ _).mp ht⟩,
    ⟨_, (mem_valuesFor _ _ _).mp hm⟩, ⟨_, (mem_valuesFor _ _ _).mp hk⟩,
    ⟨_, (mem_valuesFor _ _ _).mp hc⟩⟩

private theorem hasKey_retain_iff (p : I32 → Prop) (rows : List PairRow) (key : I32) :
    HasKey (retainRows p rows) key ↔ p key ∧ HasKey rows key := by
  unfold HasKey
  constructor
  · rintro ⟨id, hm⟩
    obtain ⟨h, hp⟩ := (mem_retainRows _ _ _).mp hm
    exact ⟨hp, id, h⟩
  · rintro ⟨hp, id, hm⟩
    exact ⟨id, (mem_retainRows _ _ _).mpr ⟨hm, hp⟩⟩

private theorem empty_result (db : CompactDb) (h : ∀ k, ¬ Eligible db k) :
    Result.ok (Vec.new RowTMiMiIdxCiMk) ⦃ output =>
      ∀ r, r ∈ output.val ↔ Matches db r ⦄ := by
  exact (WP.spec_ok _).mpr fun r =>
    iff_of_false List.not_mem_nil (fun hm => h r.t_id (eligible_of_matches db r hm))

/-- Total execution returns exactly the concrete rows witnessed by the compact input. -/
theorem q61_rows_spec (db : CompactDb) (hinput : InputCapacity db) (hanswer : AnswerCapacity db) :
    q61_compact db ⦃ output => ∀ r, r ∈ output.val ↔ Matches db r ⦄ := by
  obtain ⟨htCap, hmCap, hxCap, hcCap, hkCap⟩ := hinput
  unfold q61_compact optimized.q61.execute
  step with filter_info_idx_spec as ⟨infoIdx, hInfoIdx⟩
  by_cases hemptyIdx : infoIdx.len = 0#usize
  · simp only [hemptyIdx, if_true]
    apply empty_result
    intro key h
    have he : infoIdx.val = [] := List.length_eq_zero_iff.mp (by scalar_tac)
    have hk := h.1
    rw [← hInfoIdx, he] at hk
    obtain ⟨_, hf⟩ := hk
    exact List.not_mem_nil hf
  simp only [hemptyIdx, if_false]
  step with new_index_spec as ⟨index, hIndex, hIndexLength, hIndexMem⟩
  simp only [optimized.index.KeyIndex.len, bind_tc_ok]
  step with filled_spec as ⟨stages, hStages⟩
  let init : optimized.q61.Candidates := ⟨index, stages⟩
  let p0 : I32 → Prop := fun key => key ∈ index.keys.val
  let p1 : I32 → Prop := fun key => p0 key ∧ HasKey (titlePairs db.title_ids.val) key
  let p2 : I32 → Prop := fun key => p1 key ∧ HasKey (infoPairs 3#i32 db.movie_infos.val) key
  let p3 : I32 → Prop := fun key => p2 key ∧ HasKey db.movie_keywords.val key
  let p4 : I32 → Prop := fun key => p3 key ∧ HasKey db.cast_infos.val key
  have he0 (key : I32) : p0 key ↔ HasKey (infoPairs 100#i32 db.movie_info_idxs.val) key := by
    simpa only [p0, HasKey, hInfoIdx] using hIndexMem key
  have he4 (key : I32) : p4 key ↔ Eligible db key := by
    simp only [p4, p3, p2, p1, he0, Eligible, and_assoc]
  have hInitial : StageState init 0 p0 := stageState_zero index stages (by simpa using hStages)
  step with scan_titles_spec init db.title_ids hInitial hIndex as ⟨afterTitles, titles, hTitlesIndex,
    hTitlesStage, hTitles⟩
  have hT : titles.val = retainRows p0 (titlePairs db.title_ids.val) := hTitles
  by_cases hemptyTitles : titles.len = 0#usize
  · simp only [hemptyTitles, if_true]
    apply empty_result
    intro key h
    obtain ⟨id, hm⟩ := h.2.1
    have hr := (mem_retainRows p0 _ _).mpr ⟨hm, (he0 _).mpr h.1⟩
    have he : titles.val = [] := List.length_eq_zero_iff.mp (by scalar_tac)
    rw [← hT, he] at hr
    exact List.not_mem_nil hr
  simp only [hemptyTitles, if_false]
  have hIndex₁ : ValidIndex afterTitles.index := hTitlesIndex.symm ▸ hIndex
  step with scan_info_spec afterTitles db.movie_infos hTitlesStage hIndex₁ as
    ⟨afterInfo, info, hInfoIndex, hInfoStage, hInfo⟩
  have hM : info.val = retainRows p1 (infoPairs 3#i32 db.movie_infos.val) := hInfo
  by_cases hemptyInfo : info.len = 0#usize
  · simp only [hemptyInfo, if_true]
    apply empty_result
    intro key h
    obtain ⟨id, hm⟩ := h.2.2.1
    have hr := (mem_retainRows p1 _ _).mpr ⟨hm, ⟨(he0 _).mpr h.1, h.2.1⟩⟩
    have he : info.val = [] := List.length_eq_zero_iff.mp (by scalar_tac)
    rw [← hM, he] at hr
    exact List.not_mem_nil hr
  simp only [hemptyInfo, if_false]
  have hIndex₂ : ValidIndex afterInfo.index := hInfoIndex.symm ▸ hIndex₁
  step with scan_pairs_spec afterInfo 3#usize db.movie_keywords hInfoStage hIndex₂ (by simp) as
    ⟨keywords, afterKeywords, hKeywordsIndex, hKeywordsStage, hKeywords⟩
  have hK : keywords.val = retainRows p2 db.movie_keywords.val := by
    simpa only [p2, p1, p0, and_assoc] using hKeywords
  by_cases hemptyKeywords : keywords.len = 0#usize
  · simp only [hemptyKeywords, if_true]
    apply empty_result
    intro key h
    have hr := (hasKey_retain_iff p2 _ key).mpr
      ⟨⟨⟨(he0 _).mpr h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩
    have he : keywords.val = [] := List.length_eq_zero_iff.mp (by scalar_tac)
    rw [← hK, he] at hr
    obtain ⟨_, hf⟩ := hr
    exact List.not_mem_nil hf
  simp only [hemptyKeywords, if_false]
  have hIndex₃ : ValidIndex afterKeywords.index := hKeywordsIndex.symm ▸ hIndex₂
  step with scan_pairs_spec afterKeywords 4#usize db.cast_infos hKeywordsStage hIndex₃ (by simp) as
    ⟨cast, afterCast, hCastIndex, hCastStage, hCast⟩
  have hC : cast.val = retainRows p3 db.cast_infos.val := by
    simpa only [p3, p2, p1, p0, and_assoc] using hCast
  by_cases hemptyCast : cast.len = 0#usize
  · simp only [hemptyCast, if_true]
    apply empty_result
    intro key h
    have hr := (hasKey_retain_iff p3 _ key).mpr
      ⟨⟨⟨⟨(he0 _).mpr h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2⟩
    have he : cast.val = [] := List.length_eq_zero_iff.mp (by scalar_tac)
    rw [← hC, he] at hr
    obtain ⟨_, hf⟩ := hr
    exact List.not_mem_nil hf
  simp only [hemptyCast, if_false]
  have hIndex₄ : ValidIndex afterCast.index := hCastIndex.symm ▸ hIndex₃
  have hSameIndex : afterCast.index = index :=
    hCastIndex.trans (hKeywordsIndex.trans (hInfoIndex.trans hTitlesIndex))
  step with filled_spec as ⟨groupIds, hGroupIds⟩
  have hIds : groupIds.val = List.replicate afterCast.index.keys.val.length 0#usize := by
    simpa using hGroupIds
  have hCastStage' : StageState afterCast 4 p4 := by
    simpa only [p4, p3, p2, p1, p0, and_assoc] using hCastStage
  have hGroups := assign_groups_spec afterCast groupIds hCastStage' hIndex₄ hIds
  step with hGroups as ⟨ids, groups, hGroupsCount, keys, hKeysLength, hKeysNodup, hKeysMemRaw, hGroupMap⟩
  have hKeysMem (key : I32) : key ∈ keys ↔ p4 key := by
    simpa only [p4, p3, p2, p1, p0, and_assoc] using hKeysMemRaw key
  have hKeysCap : keys.length < Usize.max := by
    have hlength := infoPairs_length_le 100#i32 db.movie_info_idxs.val
    rw [hSameIndex] at hGroupsCount
    rw [hInfoIdx] at hIndexLength
    omega
  have hAllKeys (key : I32) : key ∈ keys ↔ Eligible db key := (hKeysMem key).trans (he4 key)
  step with group_column_spec titles afterCast.index ids groups keys hKeysLength hKeysNodup
    hIndex₄ hGroupMap hKeysCap as ⟨tCol, htCol⟩
  step with group_column_spec info afterCast.index ids groups keys hKeysLength hKeysNodup
    hIndex₄ hGroupMap hKeysCap as ⟨mCol, hmCol⟩
  step with group_column_spec infoIdx afterCast.index ids groups keys hKeysLength hKeysNodup
    hIndex₄ hGroupMap hKeysCap as ⟨xCol, hxCol⟩
  step with group_column_spec cast afterCast.index ids groups keys hKeysLength hKeysNodup
    hIndex₄ hGroupMap hKeysCap as ⟨cCol, hcCol⟩
  step with group_column_spec keywords afterCast.index ids groups keys hKeysLength hKeysNodup
    hIndex₄ hGroupMap hKeysCap as ⟨kCol, hkCol⟩
  let cols : optimized.q61.Columns := ⟨tCol, mCol, xCol, cCol, kCol⟩
  have hPack : PackedDb cols db keys := by
    have hp (key : I32) (hk : key ∈ keys) : p4 key := hKeysMem key |>.mp hk
    rw [hT] at htCol
    rw [hM] at hmCol
    rw [hInfoIdx] at hxCol
    rw [hC] at hcCol
    rw [hK] at hkCol
    exact ⟨htCol.unretain _ p0 (fun k hk => (hp k hk).1.1.1.1),
      hmCol.unretain _ p1 (fun k hk => (hp k hk).1.1.1),
      hxCol,
      hcCol.unretain _ p3 (fun k hk => (hp k hk).1),
      hkCol.unretain _ p2 (fun k hk => (hp k hk).1.1)⟩
  have hcols : ValidColumns cols groups.val :=
    hKeysLength ▸ hPack.validColumns (fun k h => (hAllKeys k).mp h)
  have hcap : (groupedRows cols ⟨0#usize, groups⟩).length ≤ Usize.max :=
    (grouped_length_le cols db keys groups hKeysLength hKeysNodup hPack).trans hanswer
  have hcount := count_groups_spec cols ⟨0#usize, groups⟩ 0#usize (by simp) hcols (by simpa using hcap)
  step with hcount
  have hemits := emit_groups_spec cols ⟨0#usize, groups⟩
    (Vec.with_capacity RowTMiMiIdxCiMk result_len) (by simp)
    hcols.titles hcols.info hcols.info_idx hcols.cast hcols.keywords
    (by simpa [Vec.with_capacity] using hcap)
  apply WP.spec_mono hemits
  intro output hout r
  have he : output.val = groupedRows cols ⟨0#usize, groups⟩ := by
    simpa [Vec.with_capacity] using hout
  rw [he]
  exact grouped_mem_iff hPack hAllKeys groups hKeysLength r

/-- For every abstract tuple, Rust output membership is equivalent to FOL answer membership. -/
theorem q61_membership (db : CompactDb) (hinput : InputCapacity db) (hanswer : AnswerCapacity db) :
    q61_compact db ⦃ (output : Vec RowTMiMiIdxCiMk) =>
      ∀ tuple : DBTuple (sorts q61_fol), tuple ∈ RecordAbs.relAbs output ↔
        tuple ∈ q61_fol.output ↟db ⦄ := by
  apply WP.spec_mono (q61_rows_spec db hinput hanswer)
  intro output h tuple
  rw [mem_output_iff_matches]
  simp only [RecordAbs.relAbs, List.mem_toFinset, List.mem_map]
  exact exists_congr fun r => and_congr_left' (h r)

def q61_solution : ProofContract.ExpectedSolution where
  hyp := ProofContract.expectedHyp
  refines db hdb := by
    apply WP.spec_mono (q61_membership db hdb.1 hdb.2)
    intro output h
    exact Finset.ext h

end JoblightCompactRowQ61_optimized
