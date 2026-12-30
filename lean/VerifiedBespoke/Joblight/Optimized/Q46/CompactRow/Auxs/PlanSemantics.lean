import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Execution
import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Query

open Aeneas Aeneas.Std
open joblight_optimized_compact_q46 optimized.join optimized.compact.q46
open scoped JoblightCompactRowQ46_optimized

namespace JoblightCompactRowQ46_optimized

def titleRowsFor (db : CompactDb) (key : I32) : List Title :=
  db.titles.val.filter fun t => decide (t.id = key ∧ 2008 < t.production_year.val ∧ t.production_year.val < 2014)

def infoRowsFor (db : CompactDb) (key : I32) : List MovieInfo :=
  db.movie_infos.val.filter fun r => decide (r.movie_id = key ∧ r.info_type_id.val = 3)

def idxRowsFor (db : CompactDb) (key : I32) : List MovieInfo :=
  db.movie_info_idxs.val.filter fun r => decide (r.movie_id = key ∧ r.info_type_id.val = 101)

def castRowsFor (db : CompactDb) (key : I32) : List CastInfo :=
  db.cast_infos.val.filter fun r => decide (r.movie_id = key)

/-- A prepared plan has readable group slices, the SQL membership relation,
and a capacity bound before set abstraction. -/
def Prepared (db : CompactDb) (plan : JoinPlan) : Prop :=
  ∃ columns, ValidPlan plan columns ∧
    (planOutput plan columns).length ≤ answerCount db ∧
    ∀ row, row ∈ planOutput plan columns ↔ row ∈ sqlRows db

structure GroupPayloads (db : CompactDb) (c : Nat → GroupColumn) (g : Nat) (key : I32) : Prop where
  titles : groupValues (c 0) g = (titleRowsFor db key).map Title.id
  infos : groupValues (c 1) g = (infoRowsFor db key).map MovieInfo.id
  indexes : groupValues (c 2) g = (idxRowsFor db key).map MovieInfo.id
  cast : groupValues (c 3) g = (castRowsFor db key).map CastInfo.id

private theorem indicator_sum (key : I32) (w : Nat) (keys : List I32) (h : keys.Nodup) :
    (keys.map (fun k => if key = k then w else 0)).sum ≤ w := by
  induction keys with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨hno, hn⟩ := List.nodup_cons.mp h
    by_cases he : key = k
    · subst k
      have hz : (ks.map (fun k => if key = k then w else 0)).sum = 0 := by
        have hm : ks.map (fun k => if key = k then w else 0) = ks.map (fun _ => 0) := by
          apply List.map_congr_left
          intro a ha
          have hn : key ≠ a := fun e => hno (e.symm ▸ ha)
          rw [if_neg hn]
        rw [hm]
        simp [List.map_const']
      simp [hz]
    · simpa only [List.map_cons, List.sum_cons, if_neg he, Nat.zero_add] using ih hn

private theorem grouped_title_sum (titles : List Title) (keys : List I32) (hkeys : keys.Nodup) (w : I32 → Nat) :
    (keys.map (fun key => (titles.filter fun t =>
      decide (t.id = key ∧ 2008 < t.production_year.val ∧ t.production_year.val < 2014)).length * w key)).sum ≤
    (titles.map (fun t => if 2008 < t.production_year.val ∧ t.production_year.val < 2014
      then w t.id else 0)).sum := by
  induction titles with
  | nil => simp [List.map_const']
  | cons t titles ih =>
    let eligible := 2008 < t.production_year.val ∧ t.production_year.val < 2014
    have he :
        (keys.map (fun key => ((t :: titles).filter fun r =>
          decide (r.id = key ∧ 2008 < r.production_year.val ∧ r.production_year.val < 2014)).length * w key)) =
        keys.map (fun key => (if t.id = key ∧ eligible then w key else 0) +
          (titles.filter fun r =>
            decide (r.id = key ∧ 2008 < r.production_year.val ∧ r.production_year.val < 2014)).length * w key) := by
      apply List.map_congr_left
      intro key _
      by_cases hk : t.id = key ∧ eligible
      · have hh : t.id = key ∧ 2008 < t.production_year.val ∧ t.production_year.val < 2014 := hk
        simp only [List.filter_cons, decide_eq_true hh, if_true, List.length_cons, if_pos hk,
          Nat.add_mul, Nat.one_mul, Nat.add_comm]
      · have hh : ¬ (t.id = key ∧ 2008 < t.production_year.val ∧ t.production_year.val < 2014) := hk
        simp only [List.filter_cons, decide_eq_false hh, Bool.false_eq_true, if_false, if_neg hk, Nat.zero_add]
    rw [he, List.sum_map_add, List.map_cons, List.sum_cons]
    apply Nat.add_le_add _ ih
    change _ ≤ if eligible then w t.id else 0
    by_cases h : eligible
    · rw [if_pos h]
      have hm :
          keys.map (fun key => if t.id = key ∧ eligible then w key else 0) =
          keys.map (fun key => if t.id = key then w t.id else 0) := by
        apply List.map_congr_left
        intro key _
        by_cases heq : t.id = key
        · subst key
          simp [h]
        · simp only [heq, false_and, if_false]
      rw [hm]
      exact indicator_sum _ _ _ hkeys
    · rw [if_neg h]
      simp [h, List.map_const']

theorem prepared_empty (db : CompactDb) (plan : JoinPlan) (hzero : plan.groups = 0#usize)
    (hnone : ∀ t mi mx ci, ¬ Joined db t mi mx ci) : Prepared db plan := by
  refine ⟨fun _ => ⟨alloc.vec.Vec.new Usize, alloc.vec.Vec.new I32⟩, ?_, ?_, ?_⟩
  · intro g hg
    rw [hzero] at hg
    exact (Nat.not_lt_zero _ hg).elim
  · have hlen (c : Nat → GroupColumn) : planOutput plan c = [] := by
      simp [planOutput, hzero, intervalRows]
    simpa only [hlen, List.length_nil] using (Nat.zero_le (answerCount db))
  · intro row
    constructor
    · simp [planOutput, hzero, intervalRows]
    · intro hr
      obtain ⟨t, mi, mx, ci, hj, _⟩ := (mem_sqlRows_iff db row).mp hr
      exact (hnone t mi mx ci hj).elim

/-- Groups for distinct movie keys preserve SQL membership and fit the
SQL bag count. The coverage hypothesis supplies a group for every join witness. -/
theorem prepared_of_payloads (db : CompactDb) (plan : JoinPlan) (c : Nat → GroupColumn) (key : Nat → I32)
    (hv : ValidPlan plan c) (hkeys : ((List.range plan.groups.val).map key).Nodup)
    (hpayload : ∀ g < plan.groups.val, GroupPayloads db c g (key g))
    (hcover : ∀ t mi mx ci, Joined db t mi mx ci → ∃ g < plan.groups.val, key g = t.id) :
    Prepared db plan := by
  refine ⟨c, hv, ?_, ?_⟩
  · let w := fun k => (infoRowsFor db k).length * (idxRowsFor db k).length * (castRowsFor db k).length
    have hs := grouped_title_sum db.titles.val ((List.range plan.groups.val).map key) hkeys w
    change _ ≤ answerCount db at hs
    apply Nat.le_trans _ hs
    rw [length_planOutput]
    have hr : List.range' 0 plan.groups.val = List.range plan.groups.val := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        simp only [List.getElem_range' hi, List.getElem_range hj, Nat.one_mul, Nat.zero_add]
    rw [hr, List.map_map]
    apply Nat.le_of_eq
    congr 1
    apply List.map_congr_left
    intro g hg
    obtain ⟨ht, hm, hx, hc⟩ := hpayload g (List.mem_range.mp hg)
    simp only [ht, hm, hx, hc, List.length_map, titleRowsFor, Function.comp_apply, w, Nat.mul_assoc]
  · intro row
    rw [mem_planOutput_iff, mem_sqlRows_iff]
    constructor
    · rintro ⟨g, hg, ht, hm, hx, hc⟩
      obtain ⟨ht', hm', hx', hc'⟩ := hpayload g hg
      rw [ht'] at ht
      rw [hm'] at hm
      rw [hx'] at hx
      rw [hc'] at hc
      obtain ⟨t, ht, het⟩ := List.mem_map.mp ht
      obtain ⟨mi, hm, hem⟩ := List.mem_map.mp hm
      obtain ⟨mx, hx, hex⟩ := List.mem_map.mp hx
      obtain ⟨ci, hc, hec⟩ := List.mem_map.mp hc
      simp only [titleRowsFor, List.mem_filter, decide_eq_true_eq] at ht
      simp only [infoRowsFor, List.mem_filter, decide_eq_true_eq] at hm
      simp only [idxRowsFor, List.mem_filter, decide_eq_true_eq] at hx
      simp only [castRowsFor, List.mem_filter, decide_eq_true_eq] at hc
      refine ⟨t, mi, mx, ci, ⟨ht.1, hm.1, hx.1, hc.1,
        hm.2.1.trans ht.2.1.symm, hx.2.1.trans ht.2.1.symm, hc.2.trans ht.2.1.symm,
        hm.2.2, hx.2.2, ht.2.2.1, ht.2.2.2⟩, ?_⟩
      cases row
      simp_all [joinedRow]
    · rintro ⟨t, mi, mx, ci, hj, rfl⟩
      obtain ⟨g, hg, hk⟩ := hcover t mi mx ci hj
      obtain ⟨ht', hm', hx', hc'⟩ := hpayload g hg
      obtain ⟨ht, hm, hx, hc, em, ex, ec, tm, tx, lo, hi⟩ := hj
      refine ⟨g, hg, ?_, ?_, ?_, ?_⟩
      · rw [ht']
        exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true ⟨hk.symm, lo, hi⟩⟩, rfl⟩
      · rw [hm']
        exact List.mem_map.mpr ⟨mi, List.mem_filter.mpr ⟨hm, decide_eq_true ⟨em.trans hk.symm, tm⟩⟩, rfl⟩
      · rw [hx']
        exact List.mem_map.mpr ⟨mx, List.mem_filter.mpr ⟨hx, decide_eq_true ⟨ex.trans hk.symm, tx⟩⟩, rfl⟩
      · rw [hc']
        exact List.mem_map.mpr ⟨ci, List.mem_filter.mpr ⟨hc, decide_eq_true (ec.trans hk.symm)⟩, rfl⟩

end JoblightCompactRowQ46_optimized
