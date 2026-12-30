import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.GroupSemantics
import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.DenseCast

open Aeneas Aeneas.Std WP Result
open joblight_optimized_compact_q46 optimized.compact.q46 optimized.q46 optimized.index optimized.join

namespace JoblightCompactRowQ46_optimized

abbrev prepareCompact (db : CompactDb) : Result JoinPlan :=
  prepare 3#i32 101#i32 2008#i32 2014#i32 CompactDb.Insts.JoblightOptimizedQ46Q46Input db

private def Ready (db : CompactDb) (groups : Usize) (columns : alloc.vec.Vec GroupColumn) : Prop :=
  ∀ plan : JoinPlan, plan.groups = groups → plan.columns = columns → Prepared db plan

private theorem ready_empty (db : CompactDb) (columns : alloc.vec.Vec GroupColumn)
    (hnone : ∀ t mi mx ci, ¬ Joined db t mi mx ci) : Ready db 0#usize columns :=
  fun plan hg _ => prepared_empty db plan hg hnone

private def assembleColumns (seed : alloc.vec.Vec (I32 × I32)) (index : KeyIndex)
    (titles info : MatchedRows) (rows : alloc.vec.Vec (Usize × I32)) (counts : alloc.vec.Vec Usize) :
    Result (Usize × alloc.vec.Vec GroupColumn) := do
  let ids ← filled (alloc.vec.Vec.len index.keys) 0#usize
  let (cast, groupIds) ← group_cast rows counts ids
  let groups ← alloc.vec.Vec.len cast.offsets - 1#usize
  let columns ← if groups > 0#usize then do
      let t ← group_matched titles groupIds
      let c1 ← alloc.vec.Vec.push (alloc.vec.Vec.new GroupColumn) t
      let m ← group_matched info groupIds
      let c2 ← alloc.vec.Vec.push c1 m
      let s ← group_column seed index groupIds groups
      let c3 ← alloc.vec.Vec.push c2 s
      alloc.vec.Vec.push c3 cast
    else ok (alloc.vec.Vec.new GroupColumn)
  ok (groups, columns)

private theorem assembleColumns_spec (db : CompactDb) (seed : alloc.vec.Vec (I32 × I32))
    (index : KeyIndex) (titles info : MatchedRows) (rows : alloc.vec.Vec (Usize × I32))
    (counts : alloc.vec.Vec Usize) (hs : Q46Scans db seed index titles info rows counts)
    (hcap : counts.val.length < Usize.max) :
    assembleColumns seed index titles info rows counts ⦃ groups columns => Ready db groups columns ⦄ := by
  unfold assembleColumns
  apply spec_bind (filled_spec (alloc.vec.Vec.len index.keys) 0#usize)
  intro ids hids
  have hlen : ids.val.length = counts.val.length := by simp [hids, hs.cast_counts.length_eq]
  have hc' : RowCounts counts.val.length rows.val counts := hs.cast_counts.length_eq.symm ▸ hs.cast_counts
  apply spec_bind (group_cast_spec rows counts ids hlen hcap hc')
  rintro ⟨cast, groupIds⟩ h
  change GroupIdsFor counts groupIds ∧ ColumnFor (groupEntries counts.val).length _ cast at h
  obtain ⟨hgroupIds, hcast⟩ := h
  have hb : (1#usize).val ≤ (alloc.vec.Vec.len cast.offsets).val := by
    change 1 ≤ cast.offsets.val.length
    rw [hcast.1]
    omega
  apply spec_bind (UScalar.sub_spec hb)
  intro groups hg
  have hlg : groups.val = (groupEntries counts.val).length := by
    have hv := hg.1
    change groups.val = cast.offsets.val.length - 1 at hv
    rw [hv, hcast.1, Nat.add_sub_cancel]
  by_cases hactive : groups > 0#usize
  · simp only [if_pos hactive, Aeneas.Std.bind_assoc_eq]
    have ht := group_matched_spec titles counts groupIds hgroupIds
      (hs.cast_counts.length_eq.symm ▸ hs.titles_at) hcap
    apply spec_bind ht
    intro t htitle
    have hmax : 4 < Usize.max := by scalar_tac
    apply spec_bind (alloc.vec.Vec.push_spec (alloc.vec.Vec.new GroupColumn) t (show 0 < Usize.max by omega))
    intro c1 h1
    change c1.val = [t] at h1
    apply spec_bind (group_matched_spec info counts groupIds hgroupIds
      (hs.cast_counts.length_eq.symm ▸ hs.info_at) hcap)
    intro m hinfo
    apply spec_bind (alloc.vec.Vec.push_spec c1 m (by rw [h1]; change 1 < Usize.max; omega))
    intro c2 h2
    rw [h1] at h2
    apply spec_bind (group_seed_spec seed index counts groupIds groups hs.index_for.1 hs.index_for.2.2.1
      hs.cast_counts.length_eq hgroupIds hlg hcap)
    intro s hseed
    apply spec_bind (alloc.vec.Vec.push_spec c2 s (by rw [h2]; change 2 < Usize.max; omega))
    intro c3 h3
    rw [h2] at h3
    apply spec_bind (alloc.vec.Vec.push_spec c3 cast (by rw [h3]; change 3 < Usize.max; omega))
    intro cols h4
    rw [h3] at h4
    apply (spec_ok _).mpr
    intro plan hpg hpc
    exact prepared_grouped db seed index titles info rows counts hs plan t m s cast
      (hpg ▸ hlg) (hpc ▸ h4) (hpg ▸ (hlg.symm ▸ htitle)) (hpg ▸ (hlg.symm ▸ hinfo))
      (hpg ▸ hseed) (hpg ▸ (hlg.symm ▸ hcast))
  · simp only [if_neg hactive, bind_tc_ok]
    apply (spec_ok _).mpr
    have hz : groups = 0#usize := by
      change ¬ 0 < groups.val at hactive
      exact UScalar.eq_of_val_eq (by change groups.val = 0; omega)
    rw [hz]
    apply ready_empty
    intro t mi mx ci hj
    obtain ⟨g, hh, _⟩ := groups_cover db seed index titles info rows counts hs t mi mx ci hj
    rw [← hlg, hz] at hh
    exact (Nat.not_lt_zero _ hh).elim

private def reducePlan (db : CompactDb) (seed : alloc.vec.Vec (I32 × I32)) (index : KeyIndex)
    (survivors : alloc.vec.Vec Usize) :
    Result (alloc.vec.Vec Usize × Usize × alloc.vec.Vec GroupColumn) := do
  if alloc.vec.Vec.len index.keys > 0#usize then
    let titles ← scan_title 2008#i32 2014#i32 CompactDb.Insts.JoblightOptimizedQ46Q46Input db index
    let surv2 ← alloc.vec.Vec.push survivors titles.keys
    if titles.keys > 0#usize then
      let info ← scan_movie_info 3#i32 CompactDb.Insts.JoblightOptimizedQ46Q46Input db index titles.counts
      let surv3 ← alloc.vec.Vec.push surv2 info.keys
      let (groups, columns) ← if info.keys > 0#usize then
          let (rows, counts) ← scan_cast CompactDb.Insts.JoblightOptimizedQ46Q46Input db index info.counts seed
          assembleColumns seed index titles info rows counts
        else ok (0#usize, alloc.vec.Vec.new GroupColumn)
      ok (surv3, groups, columns)
    else ok (surv2, 0#usize, alloc.vec.Vec.new GroupColumn)
  else ok (survivors, 0#usize, alloc.vec.Vec.new GroupColumn)

private theorem reducePlan_spec (db : CompactDb) (seed : alloc.vec.Vec (I32 × I32)) (index : KeyIndex)
    (survivors : alloc.vec.Vec Usize) (hsurv : survivors.val.length = 1)
    (hseed : seed.val = db.movie_info_idxs.val.flatMap (seedRow 101#i32))
    (hidx : IndexFor seed.val index) (hcap : InputCapacity db) :
    reducePlan db seed index survivors ⦃ surv groups columns =>
      surv.val.length ≤ 3 ∧ Ready db groups columns ⦄ := by
  unfold reducePlan
  obtain ⟨_, _, hcapIdx, _⟩ := hcap
  have hseedLength : seed.val.length ≤ db.movie_info_idxs.val.length := by
    rw [hseed]
    generalize db.movie_info_idxs.val = xs
    induction xs with
    | nil => simp
    | cons row xs ih =>
      have hb : (seedRow 101#i32 row).length ≤ 1 := by unfold seedRow; split <;> simp
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  have hindexLength := hidx.2.1
  have hsmall : 4 < Usize.max := by scalar_tac
  split
  · next hkeys =>
    have hn : 0 < seed.val.length := by
      change 0 < index.keys.val.length at hkeys
      omega
    apply spec_bind (scan_title_spec db index 2008#i32 2014#i32 hidx.1 hidx.2.2.1)
    rintro titles ⟨htAt, htEq⟩
    apply spec_bind (alloc.vec.Vec.push_spec survivors titles.keys (by omega))
    intro surv2 hs2
    have hs2Len : surv2.val.length = 2 := by rw [hs2, List.length_append, List.length_singleton, hsurv]
    split
    · next htitle =>
      apply spec_bind (scan_movie_info_spec db index titles.counts 3#i32 htAt.counts_length hidx.1 hidx.2.2.1)
      rintro info ⟨hiAt, hiEq⟩
      apply spec_bind (alloc.vec.Vec.push_spec surv2 info.keys (by omega))
      intro surv3 hs3
      have hs3Len : surv3.val.length = 3 := by rw [hs3, List.length_append, List.length_singleton, hs2Len]
      by_cases hinfo : info.keys > 0#usize
      · simp only [if_pos hinfo, Aeneas.Std.bind_assoc_eq]
        apply spec_bind (scan_cast_spec db index info.counts seed hidx hn hiAt.counts_length)
        rintro ⟨rows, counts⟩ h
        change RowCounts index.keys.val.length rows.val counts ∧
          rows.val = db.cast_infos.val.filterMap (castMatch index info.counts) at h
        obtain ⟨hcounts, hcast⟩ := h
        let hs : Q46Scans db seed index titles info rows counts :=
          ⟨hseed, hidx, htAt, htEq, hiAt, hiEq, hcounts, hcast⟩
        apply spec_bind (assembleColumns_spec db seed index titles info rows counts hs (by
          rw [hcounts.length_eq]
          omega))
        rintro ⟨groups, columns⟩ hcols
        exact (spec_ok _).mpr ⟨by rw [hs3Len], hcols⟩
      · simp only [if_neg hinfo, bind_tc_ok]
        apply (spec_ok _).mpr
        refine ⟨by rw [hs3Len], ready_empty db _ ?_⟩
        intro t mi mx ci hj
        have hinfoNil := hiAt.keys_zero.mp (by change ¬ 0 < info.keys.val at hinfo; omega)
        obtain ⟨ord, ho, hpos, hmem⟩ := title_witness_retained db t mi mx ci hj index seed hseed hidx titles htEq
        have hm := info_witness_retained db t mi mx ci hj index ord ho hpos titles info htAt hmem hiEq
        rw [hinfoNil] at hm
        cases hm
    · next htitle =>
      apply (spec_ok _).mpr
      refine ⟨by rw [hs2Len]; decide, ready_empty db _ ?_⟩
      intro t mi mx ci hj
      have htitleNil := htAt.keys_zero.mp (by change ¬ 0 < titles.keys.val at htitle; omega)
      obtain ⟨ord, _, _, hm⟩ := title_witness_retained db t mi mx ci hj index seed hseed hidx titles htEq
      rw [htitleNil] at hm
      cases hm
  · next hkeys =>
    apply (spec_ok _).mpr
    refine ⟨by rw [hsurv]; decide, ready_empty db _ ?_⟩
    intro t mi mx ci hj
    obtain ⟨_, _, hx, _, _, _, _, _, htype, _, _⟩ := hj
    have hx' := seed_mem db 101#i32 mx hx (IScalar.eq_of_val_eq htype)
    rw [← hseed] at hx'
    have hk := (hidx.2.2.2 mx.movie_id).mpr ⟨(mx.movie_id, mx.id), hx', rfl⟩
    have hnil : index.keys.val = [] := List.length_eq_zero_iff.mp (by
      change ¬ 0 < index.keys.val.length at hkeys
      omega)
    rw [hnil] at hk
    cases hk

/-- The extracted planner returns a well-formed plan whose group products
represent the SQL output and fit the SQL bag count. -/
theorem prepare_compact_spec (db : CompactDb) (hcap : InputCapacity db) :
    prepareCompact db ⦃ plan => Prepared db plan ⦄ := by
  unfold prepareCompact prepare
  apply spec_bind (scan_2_spec db 101#i32)
  intro seed hseed
  apply spec_bind (new_spec seed)
  intro index hidx
  have hmax : 4 < Usize.max := by scalar_tac
  apply spec_bind (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) 2#usize (show 0 < Usize.max by omega))
  intro order h1
  change order.val = [2#usize] at h1
  apply spec_bind (alloc.vec.Vec.push_spec order 0#usize (by rw [h1]; change 1 < Usize.max; omega))
  intro order1 h2
  rw [h1] at h2
  apply spec_bind (alloc.vec.Vec.push_spec order1 1#usize (by rw [h2]; change 2 < Usize.max; omega))
  intro order2 h3
  rw [h2] at h3
  apply spec_bind (alloc.vec.Vec.push_spec order2 3#usize (by rw [h3]; change 3 < Usize.max; omega))
  intro order3 _
  unfold KeyIndex.len
  simp only [bind_tc_ok]
  apply spec_bind (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) (alloc.vec.Vec.len index.keys) (show 0 < Usize.max by omega))
  intro survivors hsurv
  change survivors.val = [alloc.vec.Vec.len index.keys] at hsurv
  apply spec_bind (reducePlan_spec db seed index survivors (by rw [hsurv]; rfl) hseed hidx hcap)
  rintro ⟨surv, groups, columns⟩ h
  change surv.val.length ≤ 3 ∧ Ready db groups columns at h
  obtain ⟨hsv, hready⟩ := h
  apply spec_bind (alloc.vec.Vec.push_spec _ _ (by omega))
  intro surv' _
  unfold KeyIndex.is_dense
  simp only [bind_tc_ok]
  exact (spec_ok _).mpr (hready _ rfl rfl)

end JoblightCompactRowQ46_optimized
