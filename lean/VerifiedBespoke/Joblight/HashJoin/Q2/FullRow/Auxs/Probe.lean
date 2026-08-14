import VerifiedBespoke.Joblight.HashJoin.Q2.FullRow.Auxs.Groups

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_hash_join_q2.hash_join joblight_hash_join_q2.schema

namespace JoblightHashJoinQ2

set_option maxHeartbeats 2000000

def rowId (slot : Usize) (r : RowMcTMiIdx) : I32 :=
  if slot = 0#usize then r.mc_id else if slot = 1#usize then r.t_id else r.mi_idx_id

/-- A physical witness uses one indexed row from the given probe interval and
one matching row from each build input. -/
def ProbeWitness {inputs plan} (l : ProbeLayout inputs plan)
    (start stop : Nat) (r : RowMcTMiIdx) : Prop :=
  ∃ key, (key, rowId l.first r) ∈ l.firstRows.val ∧
    (key, rowId l.second r) ∈ l.secondRows.val ∧
    (key, rowId plan.probe r) ∈ slice l.probeRows.val start stop

theorem probeWitness_split {inputs plan} (l : ProbeLayout inputs plan)
    (start mid stop : Nat) (h₁ : start ≤ mid) (h₂ : mid ≤ stop) (r : RowMcTMiIdx) :
    ProbeWitness l start stop r ↔ ProbeWitness l start mid r ∨ ProbeWitness l mid stop r := by
  simp only [ProbeWitness, mem_slice_iff]
  constructor
  · rintro ⟨key, ha, hb, j, hstart, hstop, hj⟩
    by_cases hmid : j < mid
    · exact Or.inl ⟨key, ha, hb, j, hstart, hmid, hj⟩
    · exact Or.inr ⟨key, ha, hb, j, by omega, hstop, hj⟩
  · rintro (⟨key, ha, hb, j, hstart, hmid, hj⟩ | ⟨key, ha, hb, j, hmid, hstop, hj⟩)
    · exact ⟨key, ha, hb, j, hstart, by omega, hj⟩
    · exact ⟨key, ha, hb, j, by omega, hstop, hj⟩

private theorem probe_run_end_spec (rows : Vec KeyRow) (start : Usize)
    (key : I32) (id : I32) (hrow : rows.val[start.val]? = some (key,id)) :
    join.probe_run_end rows start ⦃ stop =>
      start.val < stop.val ∧ stop.val ≤ rows.val.length ∧
      ∀ row ∈ slice rows.val start.val stop.val, row.1 = key ⦄ := by
  have hstart := (List.getElem?_eq_some_iff.mp hrow).1
  unfold join.probe_run_end
  rw [Vec.index_slice_index, index_eq rows start (key,id) hrow, bind_tc_ok]
  step as ⟨stop, hstop⟩
  unfold join.probe_run_end_loop
  apply loop.spec_decr_nat
    (inv := fun stop => start.val < stop.val ∧ stop.val ≤ rows.val.length ∧
      ∀ row ∈ slice rows.val start.val stop.val, row.1 = key)
    (measure := fun stop => rows.val.length - stop.val)
  · intro endPos ⟨hlo, hhi, hkeys⟩
    simp only [join.probe_run_end_loop.body, Vec.index_slice_index]
    split
    next hlt =>
      step as ⟨k, v, hkv⟩
      split
      next he =>
        step as ⟨endNext, hnext⟩
        refine ⟨by omega, by scalar_tac, ?_, by scalar_tac⟩
        intro row hr
        obtain ⟨j, hj, hjnext, hget⟩ := (mem_slice_iff ..).mp hr
        by_cases hjend : j < endPos.val
        · exact hkeys row ((mem_slice_iff ..).mpr ⟨j, hj, hjend, hget⟩)
        · have hsame : row = (k,v) := by grind
          simpa [hsame] using he
      · exact ⟨hlo, hhi, hkeys⟩
    · exact ⟨hlo, hhi, hkeys⟩
  · refine ⟨by omega, by omega, ?_⟩
    intro row hr
    obtain ⟨j, hj, hjstop, hget⟩ := (mem_slice_iff ..).mp hr
    have : j = start.val := by omega
    rw [this, hrow] at hget
    cases hget
    rfl

def NoWitness {inputs plan} (l : ProbeLayout inputs plan) (start stop : Nat) : Prop :=
  ∀ r, ¬ProbeWitness l start stop r

def FoundGroup {inputs plan} (l : ProbeLayout inputs plan) (groups : Vec (Vec I32))
    (start stop : Nat) : Prop :=
  ∃ mid key, start ≤ mid ∧ mid < stop ∧ NoWitness l start mid ∧
    (∀ row ∈ slice l.probeRows.val mid stop, row.1 = key) ∧
    GroupRep l groups key mid stop

theorem next_group_spec {inputs plan} (l : ProbeLayout inputs plan) (hn : plan.empty = false)
    (start : Usize) (hstart : start.val ≤ l.probeRows.val.length) :
    join.next_group inputs plan start ⦃ out =>
      start.val ≤ out.2.val ∧ out.2.val ≤ l.probeRows.val.length ∧
        match out.1 with
        | none => out.2.val = l.probeRows.val.length ∧ NoWitness l start.val out.2.val
        | some groups => FoundGroup l groups start.val out.2.val ⦄ := by
  have heta : (⟨plan.order, plan.tables, plan.probe, false⟩ : join.JoinPlan) = plan := by
    cases plan
    simp_all
  simp only [join.next_group, hn, Bool.false_eq_true, if_false, join.next_group_loop]
  apply loop.spec_decr_nat
    (inv := fun (pos, found, searching) =>
      start.val ≤ pos.val ∧ pos.val ≤ l.probeRows.val.length ∧
      if searching then found = none ∧ NoWitness l start.val pos.val
      else ∃ g, found = some g ∧ FoundGroup l g start.val pos.val)
    (measure := fun (pos, _, _) => l.probeRows.val.length - pos.val)
  · rintro ⟨pos, found, searching⟩ ⟨hlo, hhi, hfound⟩
    dsimp only
    cases searching
    · obtain ⟨g, hfg, hg⟩ := hfound
      simpa only [join.next_group_loop.body, Bool.false_eq_true, if_false, WP.spec_ok, hfg]
        using And.intro hlo (And.intro hhi hg)
    · obtain ⟨hfn, hempty⟩ := hfound
      simp only [join.next_group_loop.body, if_true, Vec.index_slice_index, hfn,
        index_eq inputs plan.probe l.probeRows l.probeInput, bind_tc_ok]
      split
      next hlt =>
        step as ⟨row, hrow⟩
        rcases row with ⟨key, id⟩
        have hrow' : l.probeRows.val[pos.val]? = some (key,id) := by grind
        obtain ⟨stop, he, hprogress, hbound, hkeys⟩ :=
          WP.spec_imp_exists (probe_run_end_spec l.probeRows pos key id hrow')
        rw [he, bind_tc_ok, heta]
        step with matching_groups_spec l key pos stop (by omega) hbound hkeys as ⟨o, ho⟩
        cases o with
        | none =>
          simp only [WP.spec_ok, if_true]
          refine ⟨by omega, hbound, ⟨True.intro, ?_⟩, by omega⟩
          intro r hr
          rcases (probeWitness_split l start.val pos.val stop.val hlo (by omega) r).mp hr with h | h
          · exact hempty r h
          · obtain ⟨k, ha, hb, hc⟩ := h
            have hk : k = key := hkeys _ hc
            subst k
            exact ho.elim (fun hn => hn _ ha) (fun hn => hn _ hb)
        | some g =>
          simp only [WP.spec_ok, Bool.false_eq_true, if_false]
          refine ⟨by omega, hbound, ⟨g, rfl, ?_⟩, by omega⟩
          exact ⟨pos.val, key, hlo, hprogress, hempty, hkeys, ho⟩
      next hlt =>
        exact ⟨hlo, hhi, by scalar_tac, hempty⟩
  · refine ⟨by simp, hstart, rfl, ?_⟩
    simp [NoWitness, ProbeWitness, slice]

end JoblightHashJoinQ2
