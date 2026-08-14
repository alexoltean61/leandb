import VerifiedBespoke.Joblight.NestedLoop.Q1.FullRow.Contract
import VerifiedBespoke.Joblight.NestedLoop.Q1.FullRow.Auxs.Spec
import VerifiedBespoke.ForEach

open Aeneas Aeneas.Std joblight.nested_loop joblight.schema alloc.vec Result
open JOBLight
open scoped JOBLight

namespace JoblightQ1

set_option maxHeartbeats 1000000

/-- The inner loop preserves prior tuples, emits only FOL answers, and includes
    every answer witnessed by the fixed company/title and an info-index row. -/
private theorem join_mi_idx_spec (db : Db) (mc : MovieCompanies) (t : Title)
    (acc : Vec RowMcTMiIdx) (tuple : DBTuple (sorts q1_fol))
    (hmc : mc ∈ db.movie_companies.val) (ht : t ∈ db.titles.val)
    (hc : mc.company_type_id = 2#i32) (hjoin : t.id = mc.movie_id)
    (hsound : tuple ∈ ↟acc → tuple ∈ q1_fol.output ↟db)
    (hsize : acc.val.length + db.movie_info_idxs.val.length ≤ Usize.max) :
    q1.join_mi_idx 112#i32 db mc t acc ⦃ res =>
      res.val.length ≤ acc.val.length + db.movie_info_idxs.val.length ∧
      (tuple ∈ ↟res → tuple ∈ q1_fol.output ↟db) ∧
      (tuple ∈ ↟acc → tuple ∈ ↟res) ∧
      (∀ mi ∈ db.movie_info_idxs.val, t.id = mi.movie_id →
        mi.info_type_id = 112#i32 →
        (mc.id.val, t.id.val, mi.id.val) = tuple → tuple ∈ ↟res) ⦄ := by
  have hloop := Verif.forEach_spec db.movie_info_idxs acc 1
    (fun res => tuple ∈ ↟res) (tuple ∈ q1_fol.output ↟db)
    (fun mi => t.id = mi.movie_id ∧ mi.info_type_id = 112#i32 ∧
      (mc.id.val, t.id.val, mi.id.val) = tuple)
    (q1.join_mi_idx_loop.body 112#i32 db.movie_info_idxs mc t)
    (by intros; rfl) (by simpa only [Nat.mul_one] using hsize) hsound (by
      intro iter mi hmi res hcap hs
      split
      · split
        · step as ⟨res1, hres⟩
          have hfol : (mc.id.val, t.id.val, mi.id.val) ∈ q1_fol.output ↟db :=
            (mem_q1_output_iff db _).mpr ⟨mc, hmc, t, ht, mi, hmi,
              hc, hjoin, by assumption, by assumption, rfl⟩
          have hmem : tuple ∈ ↟res1 ↔
              tuple = (mc.id.val, t.id.val, mi.id.val) ∨ tuple ∈ ↟res := by
            simp [recordAbsAppend hres, RecordAbs.abs, TypeAbs.abs]
            rfl
          refine ⟨res1, rfl, ?_, ?_, ?_, ?_⟩
          · simp [hres]
          · intro h
            rcases hmem.mp h with h | h
            · exact h ▸ hfol
            · exact hs h
          · exact fun h => hmem.mpr (Or.inr h)
          · exact fun _ _ heq => hmem.mpr (Or.inl heq.symm)
        · exact ⟨res, rfl, by omega, hs, id, by rintro ⟨_, hit, _⟩; contradiction⟩
      · exact ⟨res, rfl, by omega, hs, id, by rintro ⟨hm, _⟩; contradiction⟩)
  simpa only [q1.join_mi_idx, q1.join_mi_idx_loop, Nat.mul_one, and_imp] using hloop

/-- The title loop carries FOL soundness and accumulates all witnesses for `mc`. -/
private theorem join_t_spec (db : Db) (mc : MovieCompanies)
    (acc : Vec RowMcTMiIdx) (tuple : DBTuple (sorts q1_fol))
    (hmc : mc ∈ db.movie_companies.val) (hc : mc.company_type_id = 2#i32)
    (hsound : tuple ∈ ↟acc → tuple ∈ q1_fol.output ↟db)
    (hsize : acc.val.length + db.titles.val.length * db.movie_info_idxs.val.length ≤
      Usize.max) :
    q1.join_t 112#i32 db mc acc ⦃ res =>
      res.val.length ≤ acc.val.length + db.titles.val.length * db.movie_info_idxs.val.length ∧
      (tuple ∈ ↟res → tuple ∈ q1_fol.output ↟db) ∧
      (tuple ∈ ↟acc → tuple ∈ ↟res) ∧
      (∀ t ∈ db.titles.val, t.id = mc.movie_id →
        ∀ mi ∈ db.movie_info_idxs.val, t.id = mi.movie_id →
          mi.info_type_id = 112#i32 →
          (mc.id.val, t.id.val, mi.id.val) = tuple → tuple ∈ ↟res) ⦄ := by
  have hloop := Verif.forEach_spec db.titles acc db.movie_info_idxs.val.length
    (fun res => tuple ∈ ↟res) (tuple ∈ q1_fol.output ↟db)
    (fun t => t.id = mc.movie_id ∧ ∃ mi ∈ db.movie_info_idxs.val,
      t.id = mi.movie_id ∧ mi.info_type_id = 112#i32 ∧
      (mc.id.val, t.id.val, mi.id.val) = tuple)
    (q1.join_t_loop.body 112#i32 db.titles db.cast_infos db.movie_companies
      db.movie_infos db.movie_info_idxs db.movie_keywords mc)
    (by intros; rfl) hsize hsound (by
      intro iter t ht res hcap hs
      split
      · step with join_mi_idx_spec db mc t res tuple hmc ht hc (by assumption) hs hcap
          as ⟨res1, hlen1, hs1, hp1, hall1⟩
        exact ⟨res1, rfl, hlen1, hs1, hp1, by
          intro _ mi hmi hm hit heq
          exact hall1 mi hmi hm hit heq⟩
      · exact ⟨res, rfl, by omega, hs, id, by rintro ⟨hj, _⟩; contradiction⟩)
  simpa only [q1.join_t, q1.join_t_loop, and_imp, forall_exists_index] using hloop

/-- Direct soundness and completeness for an arbitrary tuple. No executable reference
    query is introduced: the invariant refers to FOL output and processed input witnesses. -/
private theorem q1_tuple_spec (db : Db) (tuple : DBTuple (sorts q1_fol))
    (hsize : db.movie_companies.val.length * db.titles.val.length *
      db.movie_info_idxs.val.length ≤ Usize.max) :
    q1.q1 db ⦃ res => tuple ∈ ↟res ↔ tuple ∈ q1_fol.output ↟db ⦄ := by
  have hloop := Verif.forEach_spec db.movie_companies (Vec.new RowMcTMiIdx)
    (db.titles.val.length * db.movie_info_idxs.val.length)
    (fun res => tuple ∈ ↟res) (tuple ∈ q1_fol.output ↟db)
    (fun mc => mc.company_type_id = 2#i32 ∧ ∃ t ∈ db.titles.val,
      t.id = mc.movie_id ∧ ∃ mi ∈ db.movie_info_idxs.val,
        t.id = mi.movie_id ∧ mi.info_type_id = 112#i32 ∧
        (mc.id.val, t.id.val, mi.id.val) = tuple)
    (q1.query_loop.body 112#i32 2#i32 db.titles db.cast_infos db.movie_companies
      db.movie_infos db.movie_info_idxs db.movie_keywords)
    (by intros; rfl) (by simpa [Nat.mul_assoc] using hsize)
    (by simp [RecordAbs.relAbs]) (by
      intro iter mc hmc res hcap hs
      split
      · step with join_t_spec db mc res tuple hmc (by assumption) hs hcap
          as ⟨res1, hlen1, hs1, hp1, hall1⟩
        exact ⟨res1, rfl, hlen1, hs1, hp1, by
          intro _ t ht htm mi hmi hm hit heq
          exact hall1 t ht htm mi hmi hm hit heq⟩
      · exact ⟨res, rfl, by omega, hs, id, by rintro ⟨hc, _⟩; contradiction⟩)
  unfold q1.q1 q1.query q1.query_loop
  apply WP.spec_mono hloop
  rintro res ⟨_, hs, _, hall⟩
  refine ⟨hs, ?_⟩
  intro hfol
  obtain ⟨mc, hmc, t, ht, mi, hmi, hc, htm, hm, hit, heq⟩ :=
    (mem_q1_output_iff db tuple).mp hfol
  exact hall mc hmc ⟨hc, t, ht, htm, mi, hmi, hm, hit, heq⟩

/-- JOB-light Q1 computes exactly the existing FOL query result, under a conservative
    vector-capacity bound. Order and multiplicity are abstracted away, as in `Basic.lean`. -/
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

end JoblightQ1

#print axioms JoblightQ1.q1_solution
