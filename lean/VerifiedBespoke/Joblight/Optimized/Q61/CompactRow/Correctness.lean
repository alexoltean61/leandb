import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Contract
import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Auxs.Capacity

open Aeneas Aeneas.Std alloc.vec Result
open joblight_optimized_compact_q61.optimized joblight_optimized_compact_q61.schema
open joblight_optimized_compact_q61.optimized.compact.q61 (CompactDb q61_compact)

namespace JoblightCompactRowQ61_optimized

set_option maxHeartbeats 2400000

private def RowsCorrect (db : CompactDb) (out : Output) : Prop :=
  ∀ row, row ∈ out.val ↔ JoinWitness db row

private theorem empty_result (db : CompactDb) (h : ∀ row, ¬ JoinWitness db row) :
    ok (Vec.new RowTMiMiIdxCiMk) ⦃ out => RowsCorrect db out ⦄ := by
  intro row
  exact iff_of_false (by simp) (h row)

private theorem no_key_of_empty (rows : Vec KeyRow) (h : rows.len = 0#usize) (key : I32) :
    ¬ hasKey rows.val key := by
  have hzero : rows.val.length = 0 := by scalar_tac
  simp [hasKey, List.length_eq_zero_iff.mp hzero]

private theorem column_spec (rows : Vec KeyRow) (idx : index.KeyIndex) (ids : Vec Usize)
    (groups : Usize) (keys : List I32) (hn : keys.Nodup)
    (hcodes : GroupCodeRep idx ids keys (fun _ => true)) (hg : groups.val = keys.length)
    (hrows : rows.val.length < Usize.max) (hkeys : keys.length < Usize.max) :
    join.group_column rows idx ids groups ⦃ col => ColumnRep col keys rows.val ⦄ := by
  apply WP.spec_mono (group_column_spec rows idx ids groups keys hn _ hcodes hg hrows hkeys)
  intro col hcol
  simpa [activeRows] using hcol

private structure Prepared (db : CompactDb) (idx : index.KeyIndex) (levels : I32 → Nat)
    (titles info indices cast keywords : Vec KeyRow) : Prop where
  small : idx.keys.val.length < Usize.max
  titlesSmall : titles.val.length < Usize.max
  infoSmall : info.val.length < Usize.max
  indicesSmall : indices.val.length < Usize.max
  castSmall : cast.val.length < Usize.max
  keywordsSmall : keywords.val.length < Usize.max
  live : ∀ key, key ∈ liveKeys idx levels ↔
    hasKey (indexInput db) key ∧ hasKey (titleInput db) key ∧ hasKey (infoInput db) key ∧
      hasKey db.movie_keywords.val key ∧ hasKey db.cast_infos.val key
  titlesExact : ∀ key ∈ liveKeys idx levels, payloads titles.val key = payloads (titleInput db) key
  infoExact : ∀ key ∈ liveKeys idx levels, payloads info.val key = payloads (infoInput db) key
  indicesExact : indices.val = indexInput db
  castExact : ∀ key ∈ liveKeys idx levels, payloads cast.val key = payloads db.cast_infos.val key
  keywordsExact : ∀ key ∈ liveKeys idx levels, payloads keywords.val key =
    payloads db.movie_keywords.val key

private theorem finish_spec (db : CompactDb) (idx : index.KeyIndex) (levels : I32 → Nat)
    (c : q61.Candidates) (hc : StagesRep c idx levels)
    (lookup : LookupRep idx) (hn : idx.keys.val.Nodup)
    (titles info indices cast keywords : Vec KeyRow)
    (hp : Prepared db idx levels titles info indices cast keywords) (hanswer : AnswerCapacity db) :
    (do
      let indexLen ← index.KeyIndex.len c.index
      let initial ← index.filled indexLen 0#usize
      let (ids, groups) ← q61.execute_loop3 {start := 0#usize, «end» := initial.len}
        c.stages initial 0#usize
      let ct ← join.group_column titles c.index ids groups
      let cm ← join.group_column info c.index ids groups
      let cx ← join.group_column indices c.index ids groups
      let cc ← join.group_column cast c.index ids groups
      let ck ← join.group_column keywords c.index ids groups
      let resultLen ← q61.execute_loop4 {start := 0#usize, «end» := groups}
        ct cm cx cc ck 0#usize
      q61.execute_loop5 {start := 0#usize, «end» := groups} ct cm cx cc ck
        (Vec.with_capacity RowTMiMiIdxCiMk resultLen))
      ⦃ out => RowsCorrect db out ⦄ := by
  rw [hc.1]
  simp only [index.KeyIndex.len, bind_tc_ok]
  let keys := liveKeys idx levels
  have hkeys : keys.length < Usize.max := (List.length_filter_le _ _).trans_lt hp.small
  have hnodup : keys.Nodup := hn.filter _
  let finish := fun (pair : Vec Usize × Usize) =>
    let (ids, groups) := pair
    do
      let ct ← join.group_column titles idx ids groups
      let cm ← join.group_column info idx ids groups
      let cx ← join.group_column indices idx ids groups
      let cc ← join.group_column cast idx ids groups
      let ck ← join.group_column keywords idx ids groups
      let resultLen ← q61.execute_loop4 {start := 0#usize, «end» := groups}
        ct cm cx cc ck 0#usize
      q61.execute_loop5 {start := 0#usize, «end» := groups} ct cm cx cc ck
        (Vec.with_capacity RowTMiMiIdxCiMk resultLen)
  suffices hr : (Bind.bind (do
      let initial ← index.filled idx.keys.len 0#usize
      q61.execute_loop3 {start := 0#usize, «end» := initial.len} c.stages initial 0#usize)
      finish) ⦃ out => RowsCorrect db out ⦄ by
    rw [bind_assoc_eq] at hr
    exact hr
  apply WP.spec_bind (codes_spec idx levels c hc lookup hn)
  · rintro ⟨ids, groups⟩ ⟨hg, hcodes⟩
    apply WP.spec_bind (column_spec titles idx ids groups keys hnodup hcodes hg hp.titlesSmall hkeys)
    intro ct ht
    apply WP.spec_bind (column_spec info idx ids groups keys hnodup hcodes hg hp.infoSmall hkeys)
    intro cm hm
    apply WP.spec_bind (column_spec indices idx ids groups keys hnodup hcodes hg hp.indicesSmall hkeys)
    intro cx hx
    apply WP.spec_bind (column_spec cast idx ids groups keys hnodup hcodes hg hp.castSmall hkeys)
    intro cc hcast
    apply WP.spec_bind (column_spec keywords idx ids groups keys hnodup hcodes hg hp.keywordsSmall hkeys)
    intro ck hkw
    let cols : q61.Columns := ⟨ct, cm, cx, cc, ck⟩
    have hg' : groups.val = keys.length := hg
    have slices (g : Nat) (hlt : g < groups.val) : GroupSlices cols g (groupData db keys g) := by
      rw [hg'] at hlt
      have hk := List.getElem?_eq_getElem hlt
      have hmem := List.mem_of_getElem? hk
      rw [groupData_at db hk]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [← hp.titlesExact _ hmem]
        exact column_slice ht hk
      · rw [← hp.infoExact _ hmem]
        exact column_slice hm hk
      · rw [← hp.indicesExact]
        exact column_slice hx hk
      · rw [← hp.castExact _ hmem]
        exact column_slice hcast hk
      · rw [← hp.keywordsExact _ hmem]
        exact column_slice hkw hk
    have hpos (g : Nat) (hlt : g < groups.val) :
        0 < (groupData db keys g).infoIdx.length ∧
        0 < (groupData db keys g).cast.length ∧ 0 < (groupData db keys g).keywords.length := by
      rw [hg'] at hlt
      have hk := List.getElem?_eq_getElem hlt
      have ha := (hp.live _).mp (List.mem_of_getElem? hk)
      rw [groupData_at db hk]
      exact ⟨payloads_positive ha.1,
        payloads_positive ha.2.2.2.2, payloads_positive ha.2.2.2.1⟩
    have hcap : (allRows groups.val (groupData db keys)).length ≤ Usize.max := by
      rw [hg']
      exact allRows_capacity db keys hnodup hanswer
    apply WP.spec_bind (count_groups_spec cols groups (groupData db keys) slices hpos hcap)
    intro len _
    have hzero : (Vec.with_capacity RowTMiMiIdxCiMk len).val = [] := rfl
    apply WP.spec_mono (emit_groups_spec cols groups (Vec.with_capacity RowTMiMiIdxCiMk len)
      (groupData db keys) slices (by simpa [hzero] using hcap))
    intro out hout row
    rw [hzero, List.nil_append, hg'] at hout
    rw [hout]
    apply allRows_membership
    intro r hr
    exact (hp.live r.t_id).mpr (witness_keys hr)

private theorem execute_rows (db : CompactDb) (hinput : InputCapacity db)
    (hanswer : AnswerCapacity db) :
    q61_compact db ⦃ out => RowsCorrect db out ⦄ := by
  rcases hinput with ⟨htcap, hmcap, hxcap, hccap, hkcap⟩
  unfold q61_compact q61.execute
  apply WP.spec_bind (info_pairs_spec db.movie_info_idxs)
  intro indices hindices
  rw [infoPair_eq_projectInfo] at hindices
  change indices.val = indexInput db at hindices
  dsimp only
  split
  next hnil =>
    exact empty_result db (fun row hr =>
      no_key_of_empty indices hnil row.t_id (by rw [hindices]; exact (witness_keys hr).1))
  next =>
    apply WP.spec_bind (index_new_spec indices)
    intro idx ⟨⟨lookup, hn, hmembership⟩, hidxle, _⟩
    have hxlen : indices.val.length < Usize.max := by
      rw [hindices]
      exact (List.length_filterMap_le _ _).trans_lt hxcap
    have hidxkey (key : I32) : key ∈ idx.keys.val ↔ hasKey (indexInput db) key := by
      rw [hmembership, hindices, hasKey_iff]
    have hz : StageInvariant idx (fun _ => 0) 0 (hasKey (indexInput db)) :=
      ⟨fun _ => Nat.le_refl _, fun key => by simpa using hidxkey key⟩
    simp only [index.KeyIndex.len, bind_tc_ok]
    apply WP.spec_bind (filled_spec idx.keys.len 0#usize)
    intro zeroes hzfill
    apply WP.spec_bind (titles_scan_spec db.title_ids ⟨idx, zeroes⟩ idx
      (stages_zero idx zeroes hzfill) lookup hn)
    rintro ⟨c1, titles⟩ ht
    let l1 := raiseStage 1#usize (screen idx (fun _ => 0) 1#usize (titleInput db)) (fun _ => 0)
    have h1 := advance_stage hz 1#usize rfl (titleInput db)
    change StageInvariant idx l1 1 _ at h1
    have hct : StagesRep c1 idx l1 := ht.stages
    change WP.spec (if titles.len = 0#usize then _ else _) _
    split
    next hnil =>
      apply empty_result
      intro row hr
      have hw := witness_keys hr
      apply no_key_of_empty titles hnil row.t_id
      rw [ht.rows_eq]
      exact hasKey_screen hz 1#usize rfl hw.1 hw.2.1
    next =>
      apply WP.spec_bind (info_scan_spec db.movie_infos c1 idx l1 hct lookup hn)
      rintro ⟨c2, info⟩ hm
      let l2 := raiseStage 2#usize (screen idx l1 2#usize (infoInput db)) l1
      have h2 := advance_stage h1 2#usize rfl (infoInput db)
      change StageInvariant idx l2 2 _ at h2
      have hcm : StagesRep c2 idx l2 := hm.stages
      change WP.spec (if info.len = 0#usize then _ else _) _
      split
      next hnil =>
        apply empty_result
        intro row hr
        have hw := witness_keys hr
        apply no_key_of_empty info hnil row.t_id
        rw [hm.rows_eq]
        exact hasKey_screen h1 2#usize rfl ⟨hw.1, hw.2.1⟩ hw.2.2.1
      next =>
        apply WP.spec_bind (pairs_scan_spec db.movie_keywords c2 idx l2 3#usize
          (by decide) hcm lookup hn)
        rintro ⟨keywords, c3⟩ hk
        let l3 := raiseStage 3#usize (screen idx l2 3#usize db.movie_keywords.val) l2
        have h3 := advance_stage h2 3#usize rfl db.movie_keywords.val
        change StageInvariant idx l3 3 _ at h3
        have hck : StagesRep c3 idx l3 := hk.stages
        change WP.spec (if keywords.len = 0#usize then _ else _) _
        split
        next hnil =>
          apply empty_result
          intro row hr
          have hw := witness_keys hr
          apply no_key_of_empty keywords hnil row.t_id
          rw [hk.rows_eq]
          exact hasKey_screen h2 3#usize rfl ⟨⟨hw.1, hw.2.1⟩, hw.2.2.1⟩ hw.2.2.2.1
        next =>
          apply WP.spec_bind (pairs_scan_spec db.cast_infos c3 idx l3 4#usize
            (by decide) hck lookup hn)
          rintro ⟨cast, c4⟩ hc
          let l4 := raiseStage 4#usize (screen idx l3 4#usize db.cast_infos.val) l3
          have h4 := advance_stage h3 4#usize rfl db.cast_infos.val
          change StageInvariant idx l4 4 _ at h4
          have hcc : StagesRep c4 idx l4 := hc.stages
          change WP.spec (if cast.len = 0#usize then _ else _) _
          split
          next hnil =>
            apply empty_result
            intro row hr
            have hw := witness_keys hr
            apply no_key_of_empty cast hnil row.t_id
            rw [hc.rows_eq]
            exact hasKey_screen h3 4#usize rfl ⟨⟨⟨hw.1, hw.2.1⟩, hw.2.2.1⟩, hw.2.2.2.1⟩
              hw.2.2.2.2
          next =>
            apply finish_spec db idx l4 c4 hcc lookup hn titles info indices cast keywords _ hanswer
            have hlive (key : I32) : key ∈ liveKeys idx l4 ↔
                (((hasKey (indexInput db) key ∧ hasKey (titleInput db) key) ∧
                  hasKey (infoInput db) key) ∧ hasKey db.movie_keywords.val key) ∧
                  hasKey db.cast_infos.val key := by
              simpa only [liveKeys, List.mem_filter, live, decide_eq_true_eq] using h4.accepted key
            refine ⟨hidxle.trans_lt hxlen, ?_, ?_, hxlen, ?_, ?_, ?_, ?_, ?_, hindices, ?_, ?_⟩
            · rw [ht.rows_eq]
              apply (screen_length_le _ _ _ _).trans_lt
              simpa only [titleInput, List.length_map] using htcap
            · rw [hm.rows_eq]
              apply (screen_length_le _ _ _ _).trans_lt
              exact (List.length_filterMap_le _ _).trans_lt hmcap
            · rw [hc.rows_eq]
              exact (screen_length_le _ _ _ _).trans_lt hccap
            · rw [hk.rows_eq]
              exact (screen_length_le _ _ _ _).trans_lt hkcap
            · intro key
              rw [hlive]
              tauto
            · intro key hmem
              rw [ht.rows_eq]
              exact payloads_screen _ _ _ _ _ ((eligible_iff hz 1#usize rfl key).mpr
                ((hlive key).mp hmem).1.1.1.1)
            · intro key hmem
              rw [hm.rows_eq]
              exact payloads_screen _ _ _ _ _ ((eligible_iff h1 2#usize rfl key).mpr
                ((hlive key).mp hmem).1.1.1)
            · intro key hmem
              rw [hc.rows_eq]
              exact payloads_screen _ _ _ _ _ ((eligible_iff h3 4#usize rfl key).mpr
                ((hlive key).mp hmem).1)
            · intro key hmem
              rw [hk.rows_eq]
              exact payloads_screen _ _ _ _ _ ((eligible_iff h2 3#usize rfl key).mpr
                ((hlive key).mp hmem).1.1)

/-- Soundness takes every emitted tuple to a FOL answer. Completeness takes every
    FOL answer to an emitted row with that abstraction. -/
theorem q61_membership (db : CompactDb) (hinput : InputCapacity db) (hanswer : AnswerCapacity db) :
    q61_compact db ⦃ out => ∀ tuple : DBTuple (sorts q61_fol),
      tuple ∈ ↟out ↔ tuple ∈ q61_fol.output ↟db ⦄ := by
  apply WP.spec_mono (execute_rows db hinput hanswer)
  intro out hout tuple
  change ∀ row, row ∈ out.val ↔ JoinWitness db row at hout
  simp only [RecordAbs.relAbs, List.mem_toFinset, List.mem_map, q61_fol_membership, hout]

/-- Total correctness of the optimized compact Q61 entry point. -/
def q61_solution : ProofContract.ExpectedSolution where
  hyp := ProofContract.expectedHyp
  refines := by
    intro db h
    obtain ⟨hinput, hanswer⟩ := h
    apply WP.spec_mono (q61_membership db hinput hanswer)
    intro out hmem
    exact Finset.ext hmem

end JoblightCompactRowQ61_optimized
