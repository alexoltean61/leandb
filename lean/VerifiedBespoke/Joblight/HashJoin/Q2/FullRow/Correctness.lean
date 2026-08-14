import VerifiedBespoke.Joblight.HashJoin.Q2.FullRow.Contract
import VerifiedBespoke.Joblight.HashJoin.Q2.FullRow.Auxs.Execute
import VerifiedBespoke.Joblight.HashJoin.Q2.FullRow.Auxs.Scan
import VerifiedBespoke.Joblight.HashJoin.Q2.FullRow.Auxs.Fol

open Aeneas Aeneas.Std alloc.vec Result
open joblight_hash_join_q2.hash_join joblight_hash_join_q2.schema
open scoped JOBLight

namespace JoblightHashJoinQ2

set_option maxHeartbeats 2000000

private theorem execution_spec (db : Db)
    (hsize : db.movie_companies.val.length * db.titles.val.length *
      db.movie_info_idxs.val.length ≤ Usize.max) :
    q2.q2 db ⦃ out => ∀ row, row ∈ out.val ↔
      JoinRows (companyRows db) (titleRows db) (infoRows db) row ⦄ := by
  unfold q2.q2 q2.query
  step with scan_company_spec as ⟨a, ha⟩
  step as ⟨ins₀, hi₀⟩
  step with scan_title_spec as ⟨b, hb⟩
  step as ⟨ins₁, hi₁⟩
  step with scan_info_spec as ⟨c, hc⟩
  step as ⟨inputs, hi₂⟩
  have hins : inputs.val = [a,b,c] := by simp [hi₂, hi₁, hi₀]
  have hlen : inputs.val.length = 3 := by simp [hins]
  obtain ⟨plan, hp, hplan⟩ := WP.spec_imp_exists (build_plan_spec inputs hlen)
  rw [hp, bind_tc_ok]
  rcases hplan with ⟨hempty, rows, hrows, hrowsEmpty⟩ |
    ⟨hn, first, second, horder, hperm, htables⟩
  · rw [empty_query_loop inputs plan hempty]
    simp only [WP.spec_ok, ← ha, ← hb, ← hc]
    intro row
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨key, hm₀, hm₁, hm₂⟩
    rw [hins] at hrows
    simp at hrows
    rcases hrows with rfl | rfl | rfl
    · simp [hrowsEmpty] at hm₀
    · simp [hrowsEmpty] at hm₁
    · simp [hrowsEmpty] at hm₂
  · obtain ⟨layout⟩ := make_layout hlen horder hperm htables
    have hfiltered : a.val.length * b.val.length * c.val.length ≤ Usize.max := by
      rw [ha, hb, hc]
      exact (Nat.mul_le_mul
        (Nat.mul_le_mul (List.length_filterMap_le _ _) (List.length_filterMap_le _ _))
        (List.length_filterMap_le _ _)).trans hsize
    have hcap := (layout_capacity layout a b c hins).le.trans hfiltered
    apply WP.spec_mono (query_loop_spec layout hn hcap)
    intro out hout row
    rw [hout, layout_witness layout a b c hins row, ha, hb, hc]

private theorem company_row_iff (db : Db) (key id : I32) :
    (key,id) ∈ companyRows db ↔ ∃ mc ∈ db.movie_companies.val,
      mc.company_type_id = 2#i32 ∧ mc.movie_id = key ∧ mc.id = id := by
  simp [companyRows, List.mem_filterMap, ite_eq_iff]

private theorem title_row_iff (db : Db) (key id : I32) :
    (key,id) ∈ titleRows db ↔ ∃ t ∈ db.titles.val,
      (2005 < t.production_year.val ∧ t.production_year.val < 2010) ∧
      t.id = key ∧ t.id = id := by
  simp [titleRows, List.mem_filterMap, ite_eq_iff]

private theorem info_row_iff (db : Db) (key id : I32) :
    (key,id) ∈ infoRows db ↔ ∃ mi ∈ db.movie_info_idxs.val,
      mi.info_type_id = 113#i32 ∧ mi.movie_id = key ∧ mi.id = id := by
  simp [infoRows, List.mem_filterMap, ite_eq_iff]

private theorem join_abstraction_iff (db : Db) (tuple : DBTuple (sorts q2_fol)) :
    (∃ row, JoinRows (companyRows db) (titleRows db) (infoRows db) row ∧
      (↟row : DBTuple (sorts q2_fol)) = tuple) ↔ tuple ∈ q2_fol.output ↟db := by
  rw [mem_q2_output_iff]
  simp only [JoinRows, company_row_iff, title_row_iff, info_row_iff]
  constructor
  · rintro ⟨row, ⟨key, ⟨mc, hmc, hct, hmck, hmcid⟩,
      ⟨t, ht, ⟨hgt,hlt⟩, htk, htid⟩, ⟨mi, hmi, hit, hmik, hmiid⟩⟩, habs⟩
    refine ⟨mc, hmc, t, ht, mi, hmi, hct, htk.trans hmck.symm,
      htk.trans hmik.symm, hit, hgt, hlt, ?_⟩
    change (row.mc_id.val, row.t_id.val, row.mi_idx_id.val) = tuple at habs
    simpa only [hmcid, htid, hmiid] using habs
  · rintro ⟨mc, hmc, t, ht, mi, hmi, hct, htm, htmi, hit, hgt, hlt, habs⟩
    exact ⟨⟨mc.id,t.id,mi.id⟩, ⟨t.id, ⟨mc,hmc,hct,htm.symm,rfl⟩,
      ⟨t,ht,⟨hgt,hlt⟩,rfl,rfl⟩, ⟨mi,hmi,hit,htmi.symm,rfl⟩⟩, habs⟩

/-- Soundness maps every emitted tuple to a FOL answer. Completeness recovers
an emitted representative of every FOL answer. -/
theorem q2_membership (db : Db)
    (hsize : db.movie_companies.val.length * db.titles.val.length *
      db.movie_info_idxs.val.length ≤ Usize.max) :
    q2.q2 db ⦃ res => ∀ tuple, tuple ∈ ↟res ↔ tuple ∈ q2_fol.output ↟db ⦄ := by
  apply WP.spec_mono (execution_spec db hsize)
  intro out hout tuple
  simpa only [RecordAbs.relAbs, List.mem_toFinset, List.mem_map, hout] using
    join_abstraction_iff db tuple

/-- The extracted hash join terminates and returns exactly the FOL result. -/
def q2_solution : ProofContract.ExpectedSolution where
  hyp := ProofContract.expectedHyp
  refines := by
    intro db hsize
    exact WP.spec_mono (q2_membership db hsize) (fun _ => Finset.ext)

end JoblightHashJoinQ2
