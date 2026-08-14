import VerifiedBespoke.Joblight.HashJoin.Q1.FullRow.Contract
import VerifiedBespoke.Joblight.HashJoin.Q1.FullRow.Auxs.Probe

open Aeneas Aeneas.Std alloc.vec Result
open joblight_hash_join_q1.hash_join joblight_hash_join_q1.schema
open JOBLight
open scoped JOBLight

namespace JoblightHashJoinQ1

set_option maxHeartbeats 2000000

def companyRows (db : Db) : List KeyRow :=
  db.movie_companies.val.filterMap (fun mc =>
    if mc.company_type_id = 2#i32 then some (mc.movie_id, mc.id) else none)

def titleRows (db : Db) : List KeyRow := db.titles.val.map (fun t => (t.id, t.id))

def infoRows (db : Db) : List KeyRow :=
  db.movie_info_idxs.val.filterMap (fun mi =>
    if mi.info_type_id = 112#i32 then some (mi.movie_id, mi.id) else none)

 theorem mem_companyRows (db : Db) (key value : I32) :
    (key, value) ∈ companyRows db ↔ ∃ mc ∈ db.movie_companies.val,
      mc.company_type_id = 2#i32 ∧ mc.movie_id = key ∧ mc.id = value := by
  simp [companyRows, List.mem_filterMap, ite_eq_iff]

 theorem mem_titleRows (db : Db) (key value : I32) :
    (key, value) ∈ titleRows db ↔ ∃ t ∈ db.titles.val, t.id = key ∧ t.id = value := by
  simp [titleRows]

 theorem mem_infoRows (db : Db) (key value : I32) :
    (key, value) ∈ infoRows db ↔ ∃ mi ∈ db.movie_info_idxs.val,
      mi.info_type_id = 112#i32 ∧ mi.movie_id = key ∧ mi.id = value := by
  simp [infoRows, List.mem_filterMap, ite_eq_iff]

/-- Probing companies has exactly the existing FOL witnesses. -/
theorem companies_plan_iff (db : Db) (tuple : DBTuple (sorts q1_fol)) :
    JoinWitness .Companies (companyRows db) (titleRows db) (infoRows db) tuple ↔
      tuple ∈ q1_fol.output ↟db := by
  rw [mem_q1_output_iff]
  constructor
  · rintro ⟨⟨key, cid⟩, hc, tid, ht, iid, hi, hout⟩
    obtain ⟨mc, hmc, hct, hmck, hcid⟩ := (mem_companyRows db key cid).mp hc
    obtain ⟨t, ht, htk, htid⟩ := (mem_titleRows db key tid).mp ht
    obtain ⟨mi, hmi, hit, hmik, hiid⟩ := (mem_infoRows db key iid).mp hi
    refine ⟨mc, hmc, t, ht, mi, hmi, hct, htk.trans hmck.symm,
      htk.trans hmik.symm, hit, ?_⟩
    change (cid.val, tid.val, iid.val) = tuple at hout
    simpa only [← hcid, ← htid, ← hiid] using hout
  · rintro ⟨mc, hmc, t, ht, mi, hmi, hct, htm, htmi, hit, hout⟩
    refine ⟨(mc.movie_id, mc.id), (mem_companyRows db _ _).mpr
      ⟨mc, hmc, hct, rfl, rfl⟩, t.id, (mem_titleRows db _ _).mpr
      ⟨t, ht, htm, rfl⟩, mi.id, (mem_infoRows db _ _).mpr
      ⟨mi, hmi, hit, htmi.symm.trans htm, rfl⟩, ?_⟩
    exact hout

/-- Probing titles permutes physical inputs, without changing the FOL answers. -/
theorem titles_plan_iff (db : Db) (tuple : DBTuple (sorts q1_fol)) :
    JoinWitness .Titles (titleRows db) (companyRows db) (infoRows db) tuple ↔
      tuple ∈ q1_fol.output ↟db := by
  rw [mem_q1_output_iff]
  constructor
  · rintro ⟨⟨key, tid⟩, ht, cid, hc, iid, hi, hout⟩
    obtain ⟨t, ht, htk, htid⟩ := (mem_titleRows db key tid).mp ht
    obtain ⟨mc, hmc, hct, hmck, hcid⟩ := (mem_companyRows db key cid).mp hc
    obtain ⟨mi, hmi, hit, hmik, hiid⟩ := (mem_infoRows db key iid).mp hi
    refine ⟨mc, hmc, t, ht, mi, hmi, hct, htk.trans hmck.symm,
      htk.trans hmik.symm, hit, ?_⟩
    change (cid.val, tid.val, iid.val) = tuple at hout
    simpa only [← hcid, ← htid, ← hiid] using hout
  · rintro ⟨mc, hmc, t, ht, mi, hmi, hct, htm, htmi, hit, hout⟩
    refine ⟨(t.id, t.id), (mem_titleRows db _ _).mpr ⟨t, ht, rfl, rfl⟩,
      mc.id, (mem_companyRows db _ _).mpr ⟨mc, hmc, hct, htm.symm, rfl⟩,
      mi.id, (mem_infoRows db _ _).mpr ⟨mi, hmi, hit, htmi.symm, rfl⟩, ?_⟩
    exact hout

/-- Probing info-index rows also computes the same FOL join. -/
theorem infos_plan_iff (db : Db) (tuple : DBTuple (sorts q1_fol)) :
    JoinWitness .InfoIdx (infoRows db) (companyRows db) (titleRows db) tuple ↔
      tuple ∈ q1_fol.output ↟db := by
  rw [mem_q1_output_iff]
  constructor
  · rintro ⟨⟨key, iid⟩, hi, cid, hc, tid, ht, hout⟩
    obtain ⟨mi, hmi, hit, hmik, hiid⟩ := (mem_infoRows db key iid).mp hi
    obtain ⟨mc, hmc, hct, hmck, hcid⟩ := (mem_companyRows db key cid).mp hc
    obtain ⟨t, ht, htk, htid⟩ := (mem_titleRows db key tid).mp ht
    refine ⟨mc, hmc, t, ht, mi, hmi, hct, htk.trans hmck.symm,
      htk.trans hmik.symm, hit, ?_⟩
    change (cid.val, tid.val, iid.val) = tuple at hout
    simpa only [← hcid, ← htid, ← hiid] using hout
  · rintro ⟨mc, hmc, t, ht, mi, hmi, hct, htm, htmi, hit, hout⟩
    refine ⟨(mi.movie_id, mi.id), (mem_infoRows db _ _).mpr
      ⟨mi, hmi, hit, rfl, rfl⟩, mc.id, (mem_companyRows db _ _).mpr
      ⟨mc, hmc, hct, htm.symm.trans htmi, rfl⟩, t.id, (mem_titleRows db _ _).mpr
      ⟨t, ht, htmi, rfl⟩, ?_⟩
    exact hout

@[step]
theorem choose_probe_spec (companies titles infos : Usize) :
    q1.choose_probe companies titles infos ⦃ side => match side with
      | .Companies => titles.val ≤ companies.val ∧ infos.val ≤ companies.val
      | .Titles => companies.val ≤ titles.val ∧ infos.val ≤ titles.val
      | .InfoIdx => companies.val ≤ infos.val ∧ titles.val ≤ infos.val ⦄ := by
  unfold q1.choose_probe
  by_cases hct : companies ≥ titles <;>
    by_cases hci : companies ≥ infos <;>
    by_cases hti : titles ≥ infos <;>
    simp [hct, hci, hti] <;> scalar_tac

private theorem q1_tuple_spec (db : Db) (tuple : DBTuple (sorts q1_fol))
    (hsize : db.movie_companies.val.length * db.titles.val.length *
      db.movie_info_idxs.val.length ≤ Usize.max) :
    q1.q1 db ⦃ res => tuple ∈ ↟res ↔ tuple ∈ q1_fol.output ↟db ⦄ := by
  unfold q1.q1 q1.query
  step with collect_mc_spec db.movie_companies as ⟨companies, hcompanies⟩
  step with collect_t_spec db.titles as ⟨titles, htitles⟩
  step with collect_mi_spec db.movie_info_idxs as ⟨infos, hinfos⟩
  change companies.val = companyRows db at hcompanies
  change titles.val = titleRows db at htitles
  change infos.val = infoRows db at hinfos
  have hc : companies.val.length ≤ db.movie_companies.val.length := by
    rw [hcompanies]
    exact List.length_filterMap_le _ _
  have ht : titles.val.length = db.titles.val.length := by simp [htitles, titleRows]
  have hi : infos.val.length ≤ db.movie_info_idxs.val.length := by
    rw [hinfos]
    exact List.length_filterMap_le _ _
  have hfiltered : companies.val.length * titles.val.length * infos.val.length ≤
      Usize.max := by
    apply le_trans _ hsize
    exact Nat.mul_le_mul (Nat.mul_le_mul hc (Nat.le_of_eq ht)) hi
  obtain ⟨side, hside, hlargest⟩ :=
    WP.spec_imp_exists (choose_probe_spec companies.len titles.len infos.len)
  rw [hside, bind_tc_ok]
  cases side with
  | Companies =>
    step with build_spec titles as ⟨left, hleft⟩
    step with build_spec infos as ⟨right, hright⟩
    step with probe_spec companies left right titles.val infos.val hleft hright
      .Companies tuple hfiltered as ⟨res, hres⟩
    simpa only [hcompanies, htitles, hinfos, companies_plan_iff] using hres
  | Titles =>
    step with build_spec companies as ⟨left, hleft⟩
    step with build_spec infos as ⟨right, hright⟩
    step with probe_spec titles left right companies.val infos.val hleft hright
      .Titles tuple (by simpa [Nat.mul_comm, Nat.mul_left_comm] using hfiltered)
      as ⟨res, hres⟩
    simpa only [hcompanies, htitles, hinfos, titles_plan_iff] using hres
  | InfoIdx =>
    step with build_spec companies as ⟨left, hleft⟩
    step with build_spec titles as ⟨right, hright⟩
    step with probe_spec infos left right companies.val titles.val hleft hright
      .InfoIdx tuple
      (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hfiltered)
      as ⟨res, hres⟩
    simpa only [hcompanies, htitles, hinfos, infos_plan_iff] using hres

/-- The extracted chaining hash-join Q1 terminates and computes exactly the
existing FOL query, under a conservative output-capacity bound. All three
planner choices are covered; no primary-key or collision-freedom assumption is used.
As in the nested-loop theorem, the abstraction forgets order and multiplicity. -/
def q1_solution : ProofContract.ExpectedSolution where
  hyp := ProofContract.expectedHyp
  refines := by
    intro db hsize
    have hall := fun tuple => q1_tuple_spec db tuple hsize
    cases heq : q1.q1 db with
    | ok res =>
      simp only [heq, WP.spec_ok] at hall ⊢
      exact Finset.ext hall
    | fail e =>
      have h := hall default
      simp [heq] at h
    | div =>
      have h := hall default
      simp [heq] at h

end JoblightHashJoinQ1

#print axioms JoblightHashJoinQ1.q1_solution
