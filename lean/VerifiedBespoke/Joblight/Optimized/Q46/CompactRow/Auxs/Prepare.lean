import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Survivors

open Aeneas Aeneas.Std alloc.vec Result
open joblight_optimized_compact_q46.optimized joblight_optimized_compact_q46.schema
open joblight_optimized_compact_q46.optimized.compact.q46 (CompactDb)

namespace JoblightCompactRowQ46_optimized

set_option maxHeartbeats 3000000

/-- The groups cover every join witness, with each column preserving bag multiplicity. -/
def PlanRep (db : CompactDb) (plan : join.JoinPlan) : Prop :=
  ∃ keys : List I32, keys.Nodup ∧ plan.groups.val = keys.length ∧
    (∀ row : RowTMiMiIdxCi, JoinWitness db row → row.t_id ∈ keys) ∧
    ∀ g < plan.groups.val, GroupSlices plan g (groupData db keys g)

private def columnsPlan (groups : Usize) (columns : Vec join.GroupColumn) : join.JoinPlan :=
  ⟨columns, groups, 0#usize, false, Vec.new _, Vec.new _, Vec.new _⟩

private theorem empty_plan {db : CompactDb} (h : ∀ row, ¬ JoinWitness db row) :
    PlanRep db (columnsPlan 0#usize (Vec.new _)) := by
  refine ⟨[], List.nodup_nil, rfl, fun row hw => False.elim (h row hw), ?_⟩
  intro g hg
  exact False.elim (Nat.not_lt_zero _ hg)

private theorem replan {db groups columns seed dense distinct order surviving}
    (h : PlanRep db (columnsPlan groups columns)) :
    PlanRep db ⟨columns, groups, seed, dense, distinct, order, surviving⟩ :=
  h

private theorem assemble_spec (db : CompactDb) (seed : Vec KeyRow) (idx : index.KeyIndex)
    (hseed : seed.val = seedInput db) (hs : seed.val.length < Usize.max)
    (hidx : IndexRep idx (seedInput db)) (hn : idx.keys.val.length < Usize.max)
    (titles info : q46.MatchedRows) (ht : TitleRep db idx titles) (hi : InfoRep db idx titles info)
    (cast : Vec OrdinalRow) (counts : Vec Usize) (hc : CastRep db idx info cast counts) :
    (do
      let ids ← index.filled idx.keys.len 0#usize
      let (cc, ids') ← q46.group_cast cast counts ids
      let groups ← cc.offsets.len - 1#usize
      let columns ←
        if groups > 0#usize then do
          let ct ← q46.group_matched titles ids'
          let v ← Vec.push (Vec.new join.GroupColumn) ct
          let cm ← q46.group_matched info ids'
          let v' ← Vec.push v cm
          let cx ← join.group_column seed idx ids' groups
          let v'' ← Vec.push v' cx
          Vec.push v'' cc
        else ok (Vec.new join.GroupColumn)
      ok (groups, columns))
      ⦃ r => PlanRep db (columnsPlan r.1 r.2) ⦄ := by
  apply WP.spec_bind (filled_spec idx.keys.len 0#usize)
  intro ids hids
  have hlen : ids.val.length = idx.keys.val.length := by
    rw [hids, List.length_replicate]
    exact Vec.len_val _
  have hcast : ∀ r ∈ cast.val, (r : OrdinalRow).1.val < ids.val.length := by
    rw [hc.1, hlen]
    exact routed_ordinal_bound idx hidx.1 _ _
  apply WP.spec_bind (group_cast_spec cast counts ids (hlen.symm ▸ hc.2)
    (by rw [hlen]; exact hids) (hlen.symm ▸ hn) hcast)
  rintro ⟨cc,ids'⟩ ⟨os,hlive,hids',hcc⟩
  have hids' : OrdinalIds ids' os idx.keys.val.length := hlen ▸ hids'
  have hb (o : Usize) (ho : o ∈ os) : o.val < idx.keys.val.length :=
    hc.2.length_eq ▸ ((hlive.mem_iff o).mp ho).1
  let keys := os.map (decodeKey idx)
  have hnodup : keys.Nodup := decode_nodup idx hidx.2.1 os hlive.nodup hb
  have hlenkeys : keys.length = os.length := List.length_map _
  have hsmall : os.length < Usize.max := by
    have h := increasing_length os hlive.increasing 0 idx.keys.val.length
      (fun o ho => ⟨Nat.zero_le _, hb o ho⟩)
    omega
  have hcomplete (row : RowTMiMiIdxCi) (hr : JoinWitness db row) : row.t_id ∈ keys :=
    surviving_complete hidx ht hi hc hlive hr
  have hclen : cc.offsets.len.val = os.length + 1 := (Vec.len_val _).trans hcc.1
  step as ⟨groups,hgroups⟩
  have hg : groups.val = os.length := by omega
  apply WP.spec_bind (Pₘ := fun cols : Vec join.GroupColumn => PlanRep db (columnsPlan groups cols))
  · split
    next hpos =>
      have hid : OrdinalIds ids' os ids'.val.length := hids'.length_eq.symm ▸ hids'
      have htbound : ∀ r ∈ titles.rows.val, (r : OrdinalRow).1.val < ids'.val.length := by
        rw [ht.rows_eq, hids'.length_eq]
        exact routed_ordinal_bound idx hidx.1 _ _
      have hibound : ∀ r ∈ info.rows.val, (r : OrdinalRow).1.val < ids'.val.length := by
        rw [hi.rows_eq, hids'.length_eq]
        exact routed_ordinal_bound idx hidx.1 _ _
      have hbound : ∀ o ∈ os, (o : Usize).val < ids'.val.length :=
        fun o ho => hids'.length_eq ▸ hb o ho
      apply WP.spec_bind (group_matched_spec titles ids' os hid hlive.increasing hlive.nodup
        hbound (hids'.length_eq ▸ (ht.rows_eq.symm ▸ ht.counts)) hsmall htbound)
      intro ct hct
      step as ⟨v,hv⟩
      apply WP.spec_bind (group_matched_spec info ids' os hid hlive.increasing hlive.nodup
        hbound (hids'.length_eq ▸ (hi.rows_eq.symm ▸ hi.counts)) hsmall hibound)
      intro cm hcm
      have hvlen : v.val.length = 1 := by rw [hv]; rfl
      step as ⟨v',hv'⟩
      apply WP.spec_bind (group_column_spec seed idx ids' groups keys hnodup (fun _ => true)
        (seed_codes idx ids' os hidx.1 hidx.2.1 hids' hb) (hg.trans hlenkeys.symm) hs
        (hlenkeys.symm ▸ hsmall))
      intro cx hcx
      have hv'len : v'.val.length = 2 := by simp only [hv', List.length_append, hvlen]; rfl
      step as ⟨v'',hv''⟩
      have hv''len : v''.val.length = 3 := by simp only [hv'', List.length_append, hv'len]; rfl
      step as ⟨cols,hcols⟩
      refine ⟨keys, hnodup, hg.trans hlenkeys.symm, hcomplete, ?_⟩
      intro g hgb
      have hgo : g < os.length := hg ▸ hgb
      let o := os[g]
      have hget : os[g]? = some o := List.getElem?_eq_getElem hgo
      have hmem : o ∈ os := List.mem_of_getElem? hget
      have hdek : keys[g]? = some (decodeKey idx o) := by
        simp only [keys, List.getElem?_map, hget, Option.map_some]
      have hpayload := surviving_payloads ht hi hc hidx.1 hlive o hmem
      rw [groupData_at db hdek]
      have hvc : cols.val = [ct,cm,cx,cc] := by rw [hcols,hv'',hv',hv]; rfl
      have hxt : SliceRep cx g (payloads (seedInput db) (decodeKey idx o)) := by
        apply column_slice (rows := seedInput db) _ hdek
        simpa only [activeRows, List.filter_true, hseed] using hcx
      refine ⟨ct,cm,cx,cc, ?_, ?_, ?_, ?_, ?_, ?_, hxt, ?_⟩
      · change cols.val[0]? = some ct
        rw [hvc]
        rfl
      · change cols.val[1]? = some cm
        rw [hvc]
        rfl
      · change cols.val[2]? = some cx
        rw [hvc]
        rfl
      · change cols.val[3]? = some cc
        rw [hvc]
        rfl
      · exact ⟨hpayload.1 ▸ hct.2.2 g o hget⟩
      · exact ⟨hpayload.2.1 ▸ hcm.2.2 g o hget⟩
      · exact ⟨hpayload.2.2 ▸ hcc.2.2 g o hget⟩
    next hzero =>
      have hgz : groups = 0#usize := by
        apply UScalar.eq_of_val_eq
        change ¬ 0 < groups.val at hzero
        exact Nat.eq_zero_of_not_pos hzero
      rw [hgz]
      apply empty_plan
      intro row hr
      have h := hcomplete row hr
      have hl : keys.length = 0 := by rw [hlenkeys, ← hg, hgz]; rfl
      rw [List.length_eq_zero_iff.mp hl] at h
      exact List.not_mem_nil h
  · intro cols hcols
    exact hcols

theorem prepare_spec (db : CompactDb) (hinput : InputCapacity db) :
    q46.prepare 3#i32 101#i32 2008#i32 2014#i32 input db ⦃ plan => PlanRep db plan ⦄ := by
  unfold q46.prepare
  apply WP.spec_bind (scan_seed_spec db)
  intro seed hseed
  have hscap : seed.val.length < Usize.max := by
    rw [hseed]
    exact (List.length_filterMap_le _ _).trans_lt hinput.2.2.1
  apply WP.spec_bind (index_new_spec seed)
  intro idx ⟨hidx,hidxle,hdense⟩
  have hir : IndexRep idx (seedInput db) := hseed ▸ hidx
  have hcap := hidxle.trans_lt hscap
  step as ⟨order,horder⟩
  have hlen1 : order.val.length = 1 := by rw [horder]; rfl
  step as ⟨order',horder'⟩
  have hlen2 : order'.val.length = 2 := by simp only [horder', List.length_append, hlen1]; rfl
  step as ⟨order'',horder''⟩
  have hlen3 : order''.val.length = 3 := by simp only [horder'', List.length_append, hlen2]; rfl
  step as ⟨order''',horder'''⟩
  simp only [index.KeyIndex.len, bind_tc_ok]
  step as ⟨survivors,hsurvivors⟩
  have hsl : survivors.val.length = 1 := by rw [hsurvivors]; rfl
  apply WP.spec_bind (Pₘ := fun s : Vec Usize × Usize × Vec join.GroupColumn =>
    PlanRep db (columnsPlan s.2.1 s.2.2) ∧ s.1.val.length ≤ 3)
  · split
    next hpos =>
      apply WP.spec_bind (scan_title_spec db idx hidx.1)
      intro titles ht
      step as ⟨s1,hs1⟩
      have h1 : s1.val.length = 2 := by simp only [hs1, List.length_append, hsl]; rfl
      split
      next htpos =>
        apply WP.spec_bind (scan_info_spec db idx hidx.1 titles.counts ht.counts.length_eq)
        intro info hi
        step as ⟨s2,hs2⟩
        have h2 : s2.val.length = 3 := by simp only [hs2, List.length_append, h1]; rfl
        apply WP.spec_bind (Pₘ := fun p : Usize × Vec join.GroupColumn =>
          PlanRep db (columnsPlan p.1 p.2))
        · split
          next hipos =>
            have hseedpos : 0 < seed.val.length := by
              have h : 0 < idx.keys.val.length := by
                change 0 < idx.keys.len.val at hpos
                simpa only [Vec.len_val] using hpos
              omega
            apply WP.spec_bind (scan_cast_spec db idx seed info.counts hidx
              (fun hd r hr => (hdense hd r hr).1) hi.counts.length_eq hseedpos)
            rintro ⟨cast,counts⟩ hc
            exact assemble_spec db seed idx hseed hscap hir hcap titles info ht hi cast counts hc
          next hinfozero =>
            apply empty_plan
            intro row hw
            obtain ⟨o,ho⟩ := lookup_seed_witness db idx hir row hw
            have hsel := witness_has_info ht hi hidx.1 ho hw
            have he : info.keys.val = 0 := by
              change ¬ 0 < info.keys.val at hinfozero
              omega
            have hnil := hi.key_zero.mp he
            have hp := (selected_iff hi.counts o (List.getElem?_eq_some_iff.mp ho).1).mp hsel
            rw [hnil] at hp
            exact Nat.not_lt_zero _ hp
        · rintro ⟨groups,cols⟩ h
          exact ⟨h, by change s2.val.length ≤ 3; rw [h2]⟩
      next htitlezero =>
        refine ⟨empty_plan ?_, by change s1.val.length ≤ 3; rw [h1]; decide⟩
        intro row hw
        obtain ⟨o,ho⟩ := lookup_seed_witness db idx hir row hw
        have hsel := witness_has_title ht hidx.1 ho hw
        have he : titles.keys.val = 0 := by
          change ¬ 0 < titles.keys.val at htitlezero
          omega
        have hnil := ht.key_zero.mp he
        have hp := (selected_iff ht.counts o (List.getElem?_eq_some_iff.mp ho).1).mp hsel
        rw [hnil] at hp
        exact Nat.not_lt_zero _ hp
    next hseedzero =>
      refine ⟨empty_plan ?_, by change survivors.val.length ≤ 3; rw [hsl]; decide⟩
      intro row hw
      obtain ⟨o,ho⟩ := lookup_seed_witness db idx hir row hw
      have hp := (List.getElem?_eq_some_iff.mp ho).1
      change ¬ 0 < idx.keys.len.val at hseedzero
      rw [Vec.len_val] at hseedzero
      exact hseedzero (Nat.zero_lt_of_lt hp)
  · rintro ⟨s,groups,cols⟩ ⟨h,hlen⟩
    have hlen : s.val.length ≤ 3 := hlen
    have hs : s.val.length < Usize.max := by scalar_tac
    step as ⟨s',hs'⟩
    simpa only [index.KeyIndex.is_dense, bind_tc_ok, WP.spec_ok] using replan h

end JoblightCompactRowQ46_optimized
