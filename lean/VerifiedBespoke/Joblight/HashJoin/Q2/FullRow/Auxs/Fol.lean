import VerifiedBespoke.Joblight.HashJoin.Q2.FullRow.Spec

open Aeneas Aeneas.Std joblight_hash_join_q2.schema
open JOBLight
open scoped JOBLight

namespace JoblightHashJoinQ2

private theorem evalT_congr (η ξ : Assignment) {ss : List DBSort} (ts : TermL ss)
    (h : ∀ v ∈ ts.fv, η.eval v.2 = ξ.eval v.2) : η.evalT ts = ξ.evalT ts := by
  induction ts with
  | nil => rfl
  | const => rfl
  | fvar x => exact h ⟨_, x⟩ (by simp [TermL.fv])
  | cons t ts iht ihts =>
    exact Prod.ext (iht (by intros; apply h; simp_all [TermL.fv]))
      (ihts (by intros; apply h; simp_all [TermL.fv]))

private theorem sat_congr {S : Schema} (φ : Form) (D : Database)
    (η ξ : Assignment) (dom dom' : Finset ((s : DBSort) × s.domain))
    (h : ∀ v ∈ φ.fv, η.eval v.2 = ξ.eval v.2) :
    φ.sat' D η dom ↔ φ.sat' D ξ dom' := by
  induction φ with
  | equal t u =>
    simp only [Form.sat']
    rw [evalT_congr η ξ t (by intros; apply h; simp_all [Form.fv]),
      evalT_congr η ξ u (by intros; apply h; simp_all [Form.fv])]
  | lt t u =>
    simp only [Form.sat']
    rw [evalT_congr η ξ t (by intros; apply h; simp_all [Form.fv]),
      evalT_congr η ξ u (by intros; apply h; simp_all [Form.fv])]
  | rel R ts =>
    simp only [Form.sat']
    rw [evalT_congr η ξ ts h]
  | impl φ ψ ihφ ihψ =>
    simp only [Form.sat']
    rw [ihφ (by intros; apply h; simp_all [Form.fv]),
      ihψ (by intros; apply h; simp_all [Form.fv])]
  | bot => rfl

/-- Restricting an arbitrary satisfying assignment to the formula's free variables
is valid when relational facts bind every variable. Comparisons retain their usual
integer semantics; this does not use the conjunctive-query evaluator. -/
private theorem mem_output_assignment_iff {S : Schema} (q : Query) (D : Database)
    (hfv : q.form.fv = q.form.atomVars)
    (hrel : ∀ η dom, q.form.sat' D η dom →
      ∀ a ∈ q.form.atoms, η.evalT a.terms ∈ D.fact a.rel)
    (tup : DBTuple (sorts q)) :
    tup ∈ q.output D ↔ ∃ η : Assignment, q.form.sat' D η ∅ ∧ η.evalVars q.vars = tup := by
  simp only [Query.output, Set.mem_toFinset, Query.resultSet, Set.mem_setOf_eq,
    DBTuple.satQuery, Form.sat]
  constructor
  · rintro ⟨η, hs, ht⟩
    exact ⟨η.eta, (sat_congr q.form D η.eta η.eta _ _ (by simp)).mp hs, ht⟩
  · rintro ⟨η, hs, ht⟩
    let ξ := Assignment.ofValuation η.toValuation q.form.fvList
    have heval : ∀ v ∈ q.form.fv, ξ.eval v.2 = η.eval v.2 := by
      intro v hv
      exact Assignment.eval_ofValuation (by simpa [← Form.fvListFinset] using hv)
    refine ⟨⟨ξ, ?_, ?_⟩, ?_, ?_⟩
    · exact (Assignment.domain_ofValuation _ _).trans Form.fvListFinset
    · intro v hv
      obtain ⟨a, ha, hva⟩ := Form.mem_atomVars_iff.mp (hfv ▸ hv)
      have hfact := hrel η ∅ hs a ha
      apply Finset.mem_union_right
      apply Database.asSet_subset_domain hfact
      apply (DBTuple.mem_toList_iff _ _).mp
      rw [Assignment.toList_evalT, heval v hv]
      exact List.mem_map.mpr ⟨_, TermL.var_mem_args a.terms hva, rfl⟩
    · exact (sat_congr q.form D ξ η _ _ heval).mpr hs
    · apply DBTuple.toList_inj
      rw [Assignment.toList_evalVars, ← ht, Assignment.toList_evalVars]
      apply List.map_congr_left
      intro v hv
      congr 1
      apply heval
      rw [hfv]
      exact q.vars_bound (by simpa using hv)

private theorem q2_rel_bound (D : Database) (η : Assignment) (dom)
    (hs : q2_fol.form.sat' D η dom) :
    ∀ a ∈ q2_fol.form.atoms, η.evalT a.terms ∈ D.fact a.rel := by
  simp [q2_fol, Form.and, Form.not, Form.sat'] at hs
  simp only [q2_fol, Form.atoms, List.mem_append, List.mem_singleton,
    List.not_mem_nil, or_false]
  intro a ha
  rcases ha with rfl | rfl | rfl <;> tauto

private theorem i32_eq_iff (a b : I32) : a = b ↔ a.val = b.val := by scalar_tac

/-- Soundness and completeness against the existing FOL semantics, via concrete witnesses. -/
theorem mem_q2_output_iff (db : Db) (r : DBTuple (sorts q2_fol)) :
    r ∈ q2_fol.output ↟db ↔
      ∃ mc ∈ db.movie_companies.val, ∃ t ∈ db.titles.val,
        ∃ mi ∈ db.movie_info_idxs.val,
          mc.company_type_id = 2#i32 ∧ t.id = mc.movie_id ∧
          t.id = mi.movie_id ∧ mi.info_type_id = 113#i32 ∧
          2005 < t.production_year.val ∧ t.production_year.val < 2010 ∧
          (mc.id.val, t.id.val, mi.id.val) = r := by
  rw [mem_output_assignment_iff q2_fol _ (by decide) (q2_rel_bound _)]
  simp only [q2_fol, satConj, Form.sat', Assignment.evalT]
  simp [DBAbs.abs, RecordAbs.relAbs, RecordAbs.abs, TypeAbs.abs]
  simp only [Assignment.evalVars]
  constructor
  · rintro ⟨η, ⟨mc, hmc, hmceq⟩, ⟨t, ht, hteq, mi, hmi, hmieq, hgt, hlt⟩, hout⟩
    have htid := congrArg Prod.fst hteq
    have hyear := congrArg (fun x : DBTuple (sorts Rel.title) => x.2.2.2.2.1) hteq
    have hmcid := congrArg Prod.fst hmceq
    have hmcmovie := congrArg (fun x : DBTuple (sorts Rel.movieCompanies) => x.2.1) hmceq
    have hmctype := congrArg (fun x : DBTuple (sorts Rel.movieCompanies) => x.2.2.2.1) hmceq
    have hmiid := congrArg Prod.fst hmieq
    have hmimovie := congrArg (fun x : DBTuple (sorts Rel.movie_info_idx) => x.2.1) hmieq
    have hmitype := congrArg (fun x : DBTuple (sorts Rel.movie_info_idx) => x.2.2.1) hmieq
    dsimp only at htid hyear hmcid hmcmovie hmctype hmiid hmimovie hmitype
    refine ⟨mc, hmc, t, ht, mi, hmi, (i32_eq_iff _ _).mpr hmctype,
      (i32_eq_iff _ _).mpr (htid.trans hmcmovie.symm),
      (i32_eq_iff _ _).mpr (htid.trans hmimovie.symm),
      (i32_eq_iff _ _).mpr hmitype, ?_, ?_, ?_⟩
    · rw [hyear]
      exact hgt
    · rw [hyear]
      exact hlt
    · change ((η.eval (s := .integer) "mc.id", η.eval (s := .integer) "movie",
        η.eval (s := .integer) "mi.id") : Int × Int × Int) = r at hout
      simpa only [htid, hmcid, hmiid] using hout
  · rintro ⟨mc, hmc, t, ht, mi, hmi, hct, htm, htmi, hit, hgt, hlt, rfl⟩
    let η := @Assignment.fromIm
      [⟨.integer, "mc.id"⟩, ⟨.integer, "movie"⟩, ⟨.integer, "mc.company_id"⟩,
        ⟨.integer, "t.kind_id"⟩, ⟨.integer, "t.production_year"⟩,
        ⟨.integer, "t.imdb_id"⟩, ⟨.integer, "t.episode_of_id"⟩,
        ⟨.integer, "t.season_nr"⟩, ⟨.integer, "t.episode_nr"⟩, ⟨.integer, "mi.id"⟩,
        ⟨.string, "mc.note"⟩, ⟨.string, "t.title"⟩, ⟨.string, "t.imdb_index"⟩,
        ⟨.string, "t.phonetic_code"⟩, ⟨.string, "t.series_years"⟩,
        ⟨.string, "t.md5sum"⟩, ⟨.string, "mi.info"⟩, ⟨.string, "mi.note"⟩]
      (mc.id.val, t.id.val, mc.company_id.val, t.kind_id.val, t.production_year.val,
        t.imdb_id.val, t.episode_of_id.val, t.season_nr.val, t.episode_nr.val, mi.id.val,
        mc.note, t.title, t.imdb_index, t.phonetic_code, t.series_years, t.md5sum,
        mi.info, mi.note)
    refine ⟨η, ?_, ?_, ?_⟩
    · refine ⟨mc, hmc, ?_⟩
      simp [η, Assignment.eval, Assignment.fromIm,
        ← htm, hct]
      rfl
    · refine ⟨t, ht, ?_, mi, hmi, ?_, ?_, ?_⟩
      · simp [η, Assignment.eval, Assignment.fromIm]
      · simp [η, Assignment.eval, Assignment.fromIm, ← htmi, hit]
        rfl
      · exact hgt
      · exact hlt
    · rfl

end JoblightHashJoinQ2
