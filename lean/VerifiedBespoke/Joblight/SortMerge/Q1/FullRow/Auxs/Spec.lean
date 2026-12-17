import VerifiedBespoke.Joblight.Spec
import VerifiedBespoke.Joblight.SortMerge.Q1.FullRow.Generated

open Aeneas Aeneas.Std joblight_sort_merge_q1.schema
open JOBLight
open scoped JOBLight

namespace JoblightSortMergeQ1

/- The sort-merge extraction has its own concrete record types. These full-field
abstractions interpret them in the existing JOB-light Q1 schema and FOL query.
No alternate executable evaluator or replacement logical specification is used. -/

instance : RecordAbs CastInfo Rel.castInfo where
  abs x :=
    ⟨↟x.id, ↟x.person_id, ↟x.movie_id, ↟x.person_role_id, ↟x.note, ↟x.nr_order, ↟x.role_id⟩

instance : RecordAbs MovieCompanies Rel.movieCompanies where
  abs x :=
    ⟨↟x.id, ↟x.movie_id, ↟x.company_id, ↟x.company_type_id, ↟x.note⟩

instance : RecordAbs Title Rel.title where
  abs x :=
    ⟨↟x.id, ↟x.title, ↟x.imdb_index, ↟x.kind_id, ↟x.production_year, ↟x.imdb_id,
      ↟x.phonetic_code, ↟x.episode_of_id, ↟x.season_nr, ↟x.episode_nr,
      ↟x.series_years, ↟x.md5sum⟩

instance : RecordAbs MovieInfo Rel.movie_info where
  abs x :=
    ⟨↟x.id, ↟x.movie_id, ↟x.info_type_id, ↟x.info, ↟x.note⟩

instance : RecordAbs MovieKeyword Rel.movie_keyword where
  abs x := ⟨↟x.id, ↟x.movie_id, ↟x.keyword_id⟩

instance : RecordAbs MovieInfoIdx Rel.movie_info_idx where
  abs x :=
    ⟨↟x.id, ↟x.movie_id, ↟x.info_type_id, ↟x.info, ↟x.note⟩

instance : RecordAbs RowMcTMiIdx q1_fol where
  abs r := ⟨↟r.mc_id, ↟r.t_id, ↟r.mi_idx_id⟩

instance : DBAbs Db where
  abs db := Database.mk fun R =>
    match R with
    | .castInfo => ↟db.cast_infos
    | .movieCompanies => ↟db.movie_companies
    | .title => ↟db.titles
    | .movie_info => ↟db.movie_infos
    | .movie_info_idx => ↟db.movie_info_idxs
    | .movie_keyword => ↟db.movie_keywords

private theorem q1_rel_bound (D : Database) (η : Assignment) (dom)
    (hs : q1_fol.form.sat' D η dom) :
    ∀ a ∈ q1_fol.form.atoms, η.evalT a.terms ∈ D.fact a.rel := by
  simp [q1_fol, Form.and, Form.not, Form.sat'] at hs
  simp only [q1_fol, Form.atoms, List.mem_append, List.mem_singleton,
    List.not_mem_nil, or_false]
  intro a ha
  rcases ha with rfl | rfl | rfl <;> tauto

private theorem i32_eq_iff (a b : I32) : a = b ↔ a.val = b.val := by scalar_tac


/-- Soundness and completeness against the existing FOL semantics, via concrete witnesses. -/
theorem mem_q1_output_iff (db : Db) (r : DBTuple (sorts q1_fol)) :
    r ∈ q1_fol.output ↟db ↔
      ∃ mc ∈ db.movie_companies.val, ∃ t ∈ db.titles.val,
        ∃ mi ∈ db.movie_info_idxs.val,
          mc.company_type_id = 2#i32 ∧ t.id = mc.movie_id ∧
          t.id = mi.movie_id ∧ mi.info_type_id = 112#i32 ∧
          (mc.id.val, t.id.val, mi.id.val) = r := by
  rw [Query.mem_output_assignment_iff q1_fol _ (by decide) (q1_rel_bound _)]
  simp only [q1_fol, satConj, Form.sat', Assignment.evalT]
  simp [DBAbs.abs, RecordAbs.relAbs, RecordAbs.abs, TypeAbs.abs]
  simp only [Assignment.evalVars]
  constructor
  · rintro ⟨η, ⟨mc, hmc, hmceq⟩, ⟨t, ht, hteq, mi, hmi, hmieq⟩, hout⟩
    have htid := congrArg Prod.fst hteq
    have hmcid := congrArg Prod.fst hmceq
    have hmcmovie := congrArg (fun x : DBTuple (sorts Rel.movieCompanies) => x.2.1) hmceq
    have hmctype := congrArg (fun x : DBTuple (sorts Rel.movieCompanies) => x.2.2.2.1) hmceq
    have hmiid := congrArg Prod.fst hmieq
    have hmimovie := congrArg (fun x : DBTuple (sorts Rel.movie_info_idx) => x.2.1) hmieq
    have hmitype := congrArg (fun x : DBTuple (sorts Rel.movie_info_idx) => x.2.2.1) hmieq
    dsimp only at htid hmcid hmcmovie hmctype hmiid hmimovie hmitype
    refine ⟨mc, hmc, t, ht, mi, hmi, (i32_eq_iff _ _).mpr hmctype,
      (i32_eq_iff _ _).mpr (htid.trans hmcmovie.symm),
      (i32_eq_iff _ _).mpr (htid.trans hmimovie.symm),
      (i32_eq_iff _ _).mpr hmitype, ?_⟩
    change ((η.eval (s := .integer) "mc.id", η.eval (s := .integer) "movie",
      η.eval (s := .integer) "mi.id") : Int × Int × Int) = r at hout
    simpa only [htid, hmcid, hmiid] using hout
  · rintro ⟨mc, hmc, t, ht, mi, hmi, hct, htm, htmi, hit, rfl⟩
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
      simp [η, Assignment.eval, Assignment.fromIm, ← htm, hct]
      rfl
    · refine ⟨t, ht, ?_, mi, hmi, ?_⟩
      · simp [η, Assignment.eval, Assignment.fromIm]
      · simp [η, Assignment.eval, Assignment.fromIm, ← htmi, hit]
        rfl
    · rfl

end JoblightSortMergeQ1
