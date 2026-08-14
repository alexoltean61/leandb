import VerifiedBespoke.Joblight.Optimized.Q24.CompactRow.Spec

open Aeneas Aeneas.Std
open joblight_optimized_compact_q24.optimized.compact.q24

namespace JoblightCompactRowQ24_optimized

private theorem cast_domain (db : CompactDb) (cast : CastRow) (h : cast ∈ db.cast_infos.val) :
    (↟cast : DBTuple (sorts Rel.castInfo)).asSet ⊆ (↟db : Database).domain :=
  Database.asSet_subset_domain (R := Rel.castInfo) (by
    simp only [DBAbs.abs, RecordAbs.relAbs, List.mem_toFinset]
    exact List.mem_map_of_mem h)

private theorem company_domain (db : CompactDb) (movie id : I32)
    (h : (movie, id) ∈ db.movie_companies.val) :
    (↟(movie, id) : DBTuple (sorts Rel.movieCompanies)).asSet ⊆ (↟db : Database).domain :=
  Database.asSet_subset_domain (R := Rel.movieCompanies) (by
    simp only [DBAbs.abs, RecordAbs.relAbs, List.mem_toFinset]
    exact List.mem_map_of_mem h)

/-- The fixed FOL answer set consists exactly of the compact join witnesses. -/
theorem q24_fol_membership (db : CompactDb) (tuple : DBTuple (sorts q24_fol)) :
    tuple ∈ q24_fol.output ↟db ↔
      ∃ cast ∈ db.cast_infos.val, ∃ id : I32,
        cast.role_id = 4#i32 ∧ cast.movie_id ∈ db.title_ids.val ∧
        (cast.movie_id, id) ∈ db.movie_companies.val ∧
        (cast.id.val, cast.movie_id.val, id.val) = tuple := by
  simp only [Query.output, Set.mem_toFinset, Query.resultSet, Set.mem_setOf_eq,
    DBTuple.satQuery, Form.sat]
  simp only [q24_fol, satConj, Form.sat', Assignment.evalT, Assignment.evalVars]
  simp [DBAbs.abs, RecordAbs.relAbs, RecordAbs.abs]
  constructor
  · rintro ⟨η, ⟨cast, hcast, hceq⟩, ⟨movie, hmovie, hteq, key, id, hid, hmeq⟩, hout⟩
    change (cast.id.val, cast.movie_id.val, cast.role_id.val) = _ at hceq
    change (key.val, id.val) = _ at hmeq
    have hc := congrArg Prod.fst hceq
    have hm := congrArg (fun r : Int × Int × Int => r.2.1) hceq
    have hr := congrArg (fun r : Int × Int × Int => r.2.2) hceq
    have hk := congrArg Prod.fst hmeq
    have hi := congrArg Prod.snd hmeq
    dsimp only at hc hm hr hk hi
    have htm : movie = cast.movie_id := by scalar_tac
    have hkey : key = cast.movie_id := by scalar_tac
    refine ⟨cast, hcast, by scalar_tac, htm ▸ hmovie, id, hkey ▸ hid, ?_⟩
    change (η.eta.eval (s := .integer) "ci.id", η.eta.eval (s := .integer) "movie",
      η.eta.eval (s := .integer) "mc.id") = tuple at hout
    rw [← hc, ← hm, ← hi] at hout
    exact hout
  · rintro ⟨cast, hcast, hrole, htitle, id, hcompany, rfl⟩
    let η := @Assignment.fromIm
      [⟨.integer, "ci.id"⟩, ⟨.integer, "movie"⟩, ⟨.integer, "mc.id"⟩]
      (cast.id.val, cast.movie_id.val, id.val)
    have hdom : η.domain = q24_fol.form.fv := by
      rw [Assignment.fromImDom, ← Form.fvListFinset]
      decide
    have hadom : ∀ v ∈ q24_fol.form.fv, ⟨v.1, η.eval v.2⟩ ∈ adom q24_fol.form ↟db := by
      intro v hv
      apply Finset.mem_union_right
      have hc := cast_domain db cast hcast
      have hm := company_domain db cast.movie_id id hcompany
      simp [q24_fol] at hv
      fin_cases hv <;> simp [η, Assignment.fromIm, Assignment.eval]
      · exact hc (by simp [DBTuple.asSet, RecordAbs.abs])
      · exact hc (by simp [DBTuple.asSet, RecordAbs.abs])
      · exact hm (by simp [DBTuple.asSet, RecordAbs.abs])
    refine ⟨⟨η, hdom, hadom⟩, ⟨cast, hcast, ?_⟩, ⟨cast.movie_id, htitle, ?_, cast.movie_id, id, hcompany, ?_⟩,
      ?_⟩ <;>
      simp [η, Assignment.eval, Assignment.fromIm, hrole] <;> rfl

end JoblightCompactRowQ24_optimized
