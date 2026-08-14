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

private theorem i32_eq_iff (a b : I32) : a = b ↔ a.val = b.val := by scalar_tac


/-- Soundness and completeness against the existing FOL semantics, via concrete witnesses. -/
theorem mem_q1_output_iff (db : Db) (r : DBTuple (sorts q1_fol)) :
    r ∈ q1_fol.output ↟db ↔
      ∃ mc ∈ db.movie_companies.val, ∃ t ∈ db.titles.val,
        ∃ mi ∈ db.movie_info_idxs.val,
          mc.company_type_id = 2#i32 ∧ t.id = mc.movie_id ∧
          t.id = mi.movie_id ∧ mi.info_type_id = 112#i32 ∧
          (mc.id.val, t.id.val, mi.id.val) = r := by
  rw [Query.mem_output_iff q1_fol (by simp [q1_fol, Form.isConjunctive])]
  simp [q1_fol, Form.atoms, Atom.holds, DBAbs.abs, RecordAbs.relAbs,
    RecordAbs.abs, TermL.args, Arg.val, DBTuple.toList]
  constructor
  · rintro ⟨ρ, ⟨mc, hmc, hmcid, hmcmovie, hmcco, hmctype, hmcnote⟩,
      ⟨t, ht, htid, htitle⟩, ⟨mi, hmi, hmiid, hmimovie, hmitype, hminfo⟩, hout⟩
    refine ⟨mc, hmc, t, ht, mi, hmi, ?_, ?_, ?_, ?_, ?_⟩
    · exact (i32_eq_iff _ _).mpr hmctype
    · exact (i32_eq_iff _ _).mpr (htid.trans hmcmovie.symm)
    · exact (i32_eq_iff _ _).mpr (htid.trans hmimovie.symm)
    · exact (i32_eq_iff _ _).mpr hmitype
    · apply DBTuple.toList_inj (ss := [.integer, .integer, .integer])
      change DBTuple.toList (ss := [.integer, .integer, .integer]) r = _ at hout
      change mc.id.val = _ at hmcid
      change t.id.val = _ at htid
      change mi.id.val = _ at hmiid
      simpa only [DBTuple.toList, hmcid, htid, hmiid] using hout.symm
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
    refine ⟨η.toValuation, ?_, ?_, ?_, ?_⟩
    · refine ⟨mc, hmc, ?_⟩
      simp [η, Assignment.toValuation, Assignment.eval, Assignment.fromIm,
        TypeAbs.abs, ← htm, hct]
      rfl
    · exact ⟨t, ht, by
        simp [η, Assignment.toValuation, Assignment.eval, Assignment.fromIm, TypeAbs.abs]⟩
    · refine ⟨mi, hmi, ?_⟩
      simp [η, Assignment.toValuation, Assignment.eval, Assignment.fromIm,
        TypeAbs.abs, ← htmi, hit]
      rfl
    · simp [η, Assignment.toValuation, Assignment.eval, Assignment.fromIm]
      rfl


end JoblightSortMergeQ1
