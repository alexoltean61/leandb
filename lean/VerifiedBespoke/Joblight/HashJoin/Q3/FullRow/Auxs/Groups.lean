import VerifiedBespoke.Joblight.HashJoin.Q3.FullRow.Auxs.Plan

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_hash_join_q3.hash_join

namespace JoblightHashJoinQ3

set_option maxHeartbeats 2000000

private theorem matching_chain (t : table.ChainTable) (key : I32)
    (cursor : Option Usize) (entries : List table.Entry)
    (hchain : Chain t.entries.val cursor entries) (ids : Vec I32)
    (hcap : ids.val.length + entries.length ≤ Usize.max) :
    join.matching_ids_loop cursor t key ids ⦃ out =>
      out.val = ids.val ++ entries.filterMap
        (fun e => if e.key = key then some e.value else none) ⦄ := by
  unfold join.matching_ids_loop
  induction hchain generalizing ids with
  | nil =>
    rw [loop]
    simp [join.matching_ids_loop.body]
  | cons index e tail hget htail ih =>
    rw [loop]
    have he : t.entry index = ok e := by
      simp [table.ChainTable.entry, Vec.index_slice_index, Vec.index_usize, hget]
    simp only [join.matching_ids_loop.body, he, bind_tc_ok]
    by_cases hk : e.key = key
    · rw [if_pos hk]
      have hroom : ids.val.length < Usize.max := by simp at hcap; omega
      obtain ⟨ids1, hpush, hvals⟩ := WP.spec_imp_exists (Vec.push_spec ids e.value hroom)
      rw [hpush]
      apply WP.spec_mono (ih ids1 (by rw [hvals]; simp at hcap ⊢; omega))
      intro out hout
      simp [hout, hvals, hk, List.append_assoc]
    · rw [if_neg hk]
      apply WP.spec_mono (ih ids (by simp at hcap; omega))
      intro out hout
      simpa [hk] using hout

def MatchIds (ids : Vec I32) (rows : List KeyRow) (key : I32) : Prop :=
  ids.val.length ≤ rows.length ∧ ∀ id, id ∈ ids.val ↔ (key, id) ∈ rows

theorem matching_ids_spec (t : table.ChainTable) (rows : List KeyRow) (h : TableRep t rows)
    (key : I32) (hcap : rows.length ≤ Usize.max) :
    join.matching_ids t key ⦃ ids => MatchIds ids rows key ⦄ := by
  unfold join.matching_ids
  obtain ⟨cursor, hcur, xs, hc, hlen, hmem⟩ :=
    WP.spec_imp_exists (head_spec t rows h key)
  rw [hcur, bind_tc_ok]
  apply WP.spec_mono (matching_chain t key cursor xs hc (Vec.new _)
    (by simpa using hlen.trans hcap))
  intro out hout
  unfold MatchIds
  constructor
  · rw [hout]
    simpa using (List.length_filterMap_le _ xs).trans hlen
  · intro id
    rw [hout]
    simp only [List.nil_append, List.mem_filterMap]
    rw [← hmem]
    apply exists_congr
    intro e
    by_cases hk : e.key = key <;> simp [hk]

/-- The two build sides and the probe vector, in the order chosen by the planner. -/
structure ProbeLayout (inputs : Vec (Vec KeyRow)) (plan : join.JoinPlan) where
  first : Usize
  second : Usize
  firstRows : Vec KeyRow
  secondRows : Vec KeyRow
  probeRows : Vec KeyRow
  firstTable : table.ChainTable
  secondTable : table.ChainTable
  order : plan.order.val = [first, second, plan.probe]
  perm : plan.order.val.Perm slots
  firstNeSecond : first ≠ second
  firstNeProbe : first ≠ plan.probe
  secondNeProbe : second ≠ plan.probe
  firstInput : inputs.val[first.val]? = some firstRows
  secondInput : inputs.val[second.val]? = some secondRows
  probeInput : inputs.val[plan.probe.val]? = some probeRows
  firstHash : plan.tables.val[first.val]? = some firstTable
  secondHash : plan.tables.val[second.val]? = some secondTable
  firstRep : TableRep firstTable firstRows.val
  secondRep : TableRep secondTable secondRows.val

theorem ProbeLayout.first_bound {inputs plan} (l : ProbeLayout inputs plan) : l.first.val < 3 :=
  slot_bound (l.perm.mem_iff.mp (by simp [l.order]))

theorem ProbeLayout.second_bound {inputs plan} (l : ProbeLayout inputs plan) : l.second.val < 3 :=
  slot_bound (l.perm.mem_iff.mp (by simp [l.order]))

theorem ProbeLayout.probe_bound {inputs plan} (l : ProbeLayout inputs plan) : plan.probe.val < 3 :=
  slot_bound (l.perm.mem_iff.mp (by simp [l.order]))

def GroupAt (groups : Vec (Vec I32)) (slot : Usize) (rows : List KeyRow) (key : I32) : Prop :=
  ∃ ids, groups.val[slot.val]? = some ids ∧ MatchIds ids rows key

theorem GroupAt.set_other {g : Vec (Vec I32)} {slot other : Usize} {ids rows key}
    (h : GroupAt g slot rows key) (hne : other ≠ slot) :
    GroupAt (g.set other ids) slot rows key := by
  obtain ⟨v, hv, hm⟩ := h
  exact ⟨v, by rw [show (g.set other ids).val = g.val.set other.val ids from rfl,
    List.getElem?_set_ne (by scalar_tac), hv], hm⟩

theorem GroupAt.set_here (g : Vec (Vec I32)) (i : Usize) (ids : Vec I32)
    (h : i.val < g.val.length) {rows key} (hm : MatchIds ids rows key) :
    GroupAt (g.set i ids) i rows key :=
  ⟨ids, List.getElem?_set_self h, hm⟩

def GroupRep {inputs plan} (l : ProbeLayout inputs plan) (groups : Vec (Vec I32))
    (key : I32) (start stop : Nat) : Prop :=
  GroupAt groups l.first l.firstRows.val key ∧
  GroupAt groups l.second l.secondRows.val key ∧
  GroupAt groups plan.probe (slice l.probeRows.val start stop) key

def NoMatch {inputs plan} (l : ProbeLayout inputs plan) (key : I32) : Prop :=
  (∀ id, (key, id) ∉ l.firstRows.val) ∨ (∀ id, (key, id) ∉ l.secondRows.val)

private theorem empty_match {ids rows key} (h : MatchIds ids rows key)
    (he : ids.len = 0#usize) : ∀ id, (key, id) ∉ rows := by
  have hl : ids.val.length = 0 := by scalar_tac
  intro id hi
  have hm := (h.2 id).mpr hi
  simp [List.length_eq_zero_iff.mp hl] at hm

private theorem init_groups (n : Usize) :
    join.matching_groups_loop0 ⟨0#usize, n⟩ (Vec.new _) ⦃ g => g.val.length = n.val ⦄ := by
  unfold join.matching_groups_loop0
  apply loop.spec_decr_nat
    (inv := fun (iter, g) => iter.end = n ∧ iter.start ≤ iter.end ∧
      g.val.length = iter.start.val)
    (measure := fun (iter, _) => n.val - iter.start.val)
  · rintro ⟨iter, g⟩ ⟨he, hs, hg⟩
    dsimp only
    unfold join.matching_groups_loop0.body
    step
    split
    · have h : iter.start = n := by grind
      simpa [WP.spec_ok, h] using hg
    · simp at o_post1
      step as ⟨g1, hg1⟩
      refine ⟨by grind, by grind, by simp [hg1, hg, o_post1.2.2], by scalar_tac⟩
  · simp

private theorem sub_three : (3#usize - 1#usize : Result Usize) = ok 2#usize := by
  have h : (3#usize - 1#usize : Result Usize) ⦃ v => v = 2#usize ⦄ := by
    step
    scalar_tac
  obtain ⟨_, hv, rfl⟩ := WP.spec_imp_exists h
  exact hv

private theorem add_one_one : (1#usize + 1#usize : Result Usize) = ok 2#usize := by
  have h : (1#usize + 1#usize : Result Usize) ⦃ v => v = 2#usize ⦄ := by
    step
    scalar_tac
  obtain ⟨_, hv, rfl⟩ := WP.spec_imp_exists h
  exact hv

private theorem match_second {inputs plan} (l : ProbeLayout inputs plan)
    (key : I32) (groups : Vec (Vec I32)) (hg : groups.val.length = 3) :
    join.matching_groups_loop1 plan.order plan.tables key groups 1#usize true ⦃ out =>
      ∃ ids, MatchIds ids l.secondRows.val key ∧ out.1 = groups.set l.second ids ∧
        out.2 = decide (ids.len > 0#usize) ⦄ := by
  have horder : plan.order.len = 3#usize := len_eq _ _ (by simp [l.order])
  have hr := index_eq plan.order 1#usize l.second (by simp [l.order])
  have ht := index_eq plan.tables l.second l.secondTable l.secondHash
  have hbound : l.second.val < groups.val.length := hg ▸ l.second_bound
  obtain ⟨ids, hids, hm⟩ := WP.spec_imp_exists
    (matching_ids_spec l.secondTable l.secondRows.val l.secondRep key l.secondRows.property)
  have hmut : groups.index_mut_usize l.second = ok (groups.val[l.second.val], groups.set l.second) := by
    simp [Vec.index_mut_usize, index_eq _ _ _ (List.getElem?_eq_getElem hbound)]
  have hbody : join.matching_groups_loop1.body plan.order plan.tables key groups 1#usize true =
      ok (cont (groups.set l.second ids, 2#usize, decide (ids.len > 0#usize))) := by
    simp only [join.matching_groups_loop1.body, horder, sub_three, bind_tc_ok,
      Vec.index_slice_index, Vec.index_mut_slice_index, hr, ht, hids, hmut, add_one_one,
      show (1#usize < 2#usize) from by decide, if_true]
    rfl
  unfold join.matching_groups_loop1
  let body := fun (g, r, m) => join.matching_groups_loop1.body plan.order plan.tables key g r m
  change loop body (groups, 1#usize, true) ⦃ _ ⦄
  have hstep : body (groups, 1#usize, true) =
      ok (cont (groups.set l.second ids, 2#usize, decide (ids.len > 0#usize))) := hbody
  rw [loop, hstep]
  change loop body (groups.set l.second ids, 2#usize, decide (ids.len > 0#usize)) ⦃ _ ⦄
  have hdone (m : Bool) : body (groups.set l.second ids, 2#usize, m) =
      ok (done (groups.set l.second ids, m)) := by
    cases m <;> simp [body, join.matching_groups_loop1.body, horder, sub_three, bind_tc_ok]
  rw [loop, hdone]
  exact ⟨ids, hm, rfl, rfl⟩

private theorem probe_ids (rows : Vec KeyRow) (start stop : Usize)
    (hstart : start.val ≤ stop.val) (hstop : stop.val ≤ rows.val.length)
    (key : I32) (hkey : ∀ x ∈ slice rows.val start.val stop.val, x.1 = key) :
    join.matching_groups_loop2 ⟨start, stop⟩ rows (Vec.new _) ⦃ ids =>
      MatchIds ids (slice rows.val start.val stop.val) key ⦄ := by
  unfold join.matching_groups_loop2
  have hcap : (Vec.new I32).val.length + (stop.val - start.val) * 1 ≤ Usize.max := by
    have := rows.property
    simp
    omega
  have h := range_append_spec rows start stop (Vec.new I32) (fun r => [r.2]) 1
    (by simp) hstart hstop hcap (fun r ids => ids.push r.2)
    (by intro r ids h; step; assumption) (join.matching_groups_loop2.body rows) (by
      intros
      rfl)
  apply WP.spec_mono h
  intro ids hv
  unfold MatchIds
  rw [hv]
  simp only [List.nil_append, flatMap_one, List.length_map, le_refl, true_and]
  intro value
  simp only [List.mem_map]
  constructor
  · rintro ⟨row, hr, hv⟩
    have he : row = (key, value) := Prod.ext (hkey row hr) hv
    exact he ▸ hr
  · intro hr
    exact ⟨(key, value), hr, rfl⟩

theorem matching_groups_spec {inputs plan} (l : ProbeLayout inputs plan)
    (key : I32) (start stop : Usize)
    (hstart : start.val ≤ stop.val) (hstop : stop.val ≤ l.probeRows.val.length)
    (hkey : ∀ x ∈ slice l.probeRows.val start.val stop.val, x.1 = key) :
    join.matching_groups plan key l.probeRows start stop ⦃ out =>
      match out with
      | none => NoMatch l key
      | some groups => GroupRep l groups key start.val stop.val ⦄ := by
  have hfirst := index_eq plan.order 0#usize l.first (by simp [l.order])
  have ht := index_eq plan.tables l.first l.firstTable l.firstHash
  have horder : plan.order.len = 3#usize := len_eq _ _ (by simp [l.order])
  simp only [join.matching_groups, Vec.index_slice_index, hfirst, ht, bind_tc_ok]
  step with matching_ids_spec l.firstTable l.firstRows.val l.firstRep key l.firstRows.property
    as ⟨ids, hids⟩
  split
  next he =>
    exact Or.inl (empty_match hids he)
  next he =>
    rw [horder]
    step with init_groups 3#usize as ⟨groups, hg⟩
    have hf : l.first.val < groups.val.length := hg ▸ l.first_bound
    step as ⟨old, back, hold, hback⟩
    rw [hback]
    let groups1 := groups.set l.first ids
    have hg1 : groups1.val.length = 3 := by simpa [groups1] using hg
    have hm1 : GroupAt groups1 l.first l.firstRows.val key :=
      GroupAt.set_here groups l.first ids hf hids
    obtain ⟨out, hout, ids2, hm2, hgroups2, hmatched⟩ :=
      WP.spec_imp_exists (match_second l key groups1 hg1)
    change (do
      let (groups2, matched) ← join.matching_groups_loop1 plan.order plan.tables key groups1 1#usize true
      if matched then _ else _) ⦃ _ ⦄
    rw [hout, bind_tc_ok]
    rcases out with ⟨groups2, matched⟩
    dsimp only at hgroups2 hmatched ⊢
    subst groups2
    change (if matched = true then do
        let ids1 ← join.matching_groups_loop2 ⟨start,stop⟩ l.probeRows (Vec.new I32)
        let (_, back) ← (groups1.set l.second ids2).index_mut_usize plan.probe
        ok (some (back ids1))
      else ok none) ⦃ _ ⦄
    split
    next hy =>
      step with probe_ids l.probeRows start stop hstart hstop key hkey as ⟨ids3, hm3⟩
      have hp : plan.probe.val < (groups1.set l.second ids2).val.length := by
        simpa [hg1] using l.probe_bound
      step as ⟨old', back', hold', hback'⟩
      rw [hback']
      have hs : l.second.val < groups1.val.length := hg1 ▸ l.second_bound
      exact ⟨(hm1.set_other l.firstNeSecond.symm).set_other l.firstNeProbe.symm,
        (GroupAt.set_here groups1 l.second ids2 hs hm2).set_other l.secondNeProbe.symm,
        GroupAt.set_here _ _ _ hp hm3⟩
    next hn =>
      have hz : ids2.len = 0#usize := by
        by_contra h
        have hpos : ids2.len > 0#usize := by scalar_tac
        exact hn (by simp [hmatched, hpos])
      exact Or.inr (empty_match hm2 hz)

end JoblightHashJoinQ3
