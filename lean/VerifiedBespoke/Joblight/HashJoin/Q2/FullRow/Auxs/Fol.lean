import VerifiedBespoke.Joblight.HashJoin.Q2.FullRow.Spec

open Aeneas Aeneas.Std joblight_hash_join_q2.schema
open JOBLight
open scoped JOBLight

namespace JoblightHashJoinQ2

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
  rw [Query.mem_output_assignment_iff q2_fol _ (by decide) (q2_rel_bound _)]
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
