import VerifiedBespoke.Joblight.SortMerge.Q1.FullRow.Auxs.Sort

open Aeneas Aeneas.Std
open joblight_sort_merge_q1.schema
open JOBLight
open scoped JOBLight

namespace JoblightSortMergeQ1

/-- Concrete witnesses for the existing FOL query, expressed through the three
filtered projections used by sort-merge. This is a logical relation, not a query evaluator. -/
def ProjectedWitness (companies titles infos : List KeyRow)
    (tuple : DBTuple (sorts q1_fol)) : Prop :=
  ∃ mc ∈ companies, ∃ t ∈ titles, ∃ mi ∈ infos,
    mc.1 = t.1 ∧ t.1 = mi.1 ∧ (mc.2.val, t.2.val, mi.2.val) = tuple

theorem projectedWitness_perm {mc mc' ts ts' mi mi' : List KeyRow}
    (hmc : mc.Perm mc') (ht : ts.Perm ts') (hmi : mi.Perm mi')
    (tuple : DBTuple (sorts q1_fol)) :
    ProjectedWitness mc ts mi tuple ↔ ProjectedWitness mc' ts' mi' tuple := by
  simp only [ProjectedWitness, hmc.mem_iff, ht.mem_iff, hmi.mem_iff]

/-- The projected-row witness relation is exactly the shared JOB-light Q1 FOL
specification already used by the nested-loop proof. -/
theorem projectedWitness_iff_fol (db : Db) (tuple : DBTuple (sorts q1_fol)) :
    ProjectedWitness
      ((db.movie_companies.val).filterMap (fun mc =>
        if mc.company_type_id = 2#i32 then some (mc.movie_id, mc.id) else none))
      ((db.titles.val).map (fun t => (t.id, t.id)))
      ((db.movie_info_idxs.val).filterMap (fun mi =>
        if mi.info_type_id = 112#i32 then some (mi.movie_id, mi.id) else none)) tuple ↔
    tuple ∈ q1_fol.output ↟db := by
  rw [mem_q1_output_iff]
  constructor
  · rintro ⟨mcrow, hmcr, trow, htr, mirow, hmir, hjoin, hjoinmi, hout⟩
    obtain ⟨mc, hmc, hmcrow⟩ := List.mem_filterMap.mp hmcr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp htr
    obtain ⟨mi, hmi, hmirow⟩ := List.mem_filterMap.mp hmir
    split at hmcrow
    next hc =>
      have hmceq := Option.some.inj hmcrow
      subst mcrow
      split at hmirow
      next hi =>
        have hmieq := Option.some.inj hmirow
        subst mirow
        exact ⟨mc, hmc, t, ht, mi, hmi, hc, hjoin.symm, hjoinmi, hi, hout⟩
      next hi => contradiction
    next hc => contradiction
  · rintro ⟨mc, hmc, t, ht, mi, hmi, hc, hj, hjmi, hi, hout⟩
    refine ⟨(mc.movie_id, mc.id), ?_, (t.id, t.id), ?_, (mi.movie_id, mi.id), ?_,
      hj.symm, hjmi, hout⟩
    · exact List.mem_filterMap.mpr ⟨mc, hmc, by simp only [hc, ↓reduceIte]⟩
    · exact List.mem_map.mpr ⟨t, ht, rfl⟩
    · exact List.mem_filterMap.mpr ⟨mi, hmi, by simp only [hi, ↓reduceIte]⟩

#print axioms projectedWitness_iff_fol

end JoblightSortMergeQ1
