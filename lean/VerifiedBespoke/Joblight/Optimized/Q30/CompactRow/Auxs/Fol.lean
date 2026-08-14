import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Model

open Aeneas Aeneas.Std
open joblight_optimized_compact_q30.optimized.compact.q30

namespace JoblightCompactRowQ30_optimized

private theorem title_domain (db : CompactDb) (title : TitleRow) (h : title ∈ db.titles.val) :
    (↟title : DBTuple (sorts Rel.title)).asSet ⊆ (↟db : Database).domain :=
  Database.asSet_subset_domain (R := Rel.title) (by
    simp only [DBAbs.abs, RecordAbs.relAbs, List.mem_toFinset]
    exact List.mem_map_of_mem h)

private theorem cast_domain (db : CompactDb) (cast : KeyRow) (h : cast ∈ db.cast_infos.val) :
    DBTuple.asSet (sorts := sorts Rel.castInfo) (cast.1.val, cast.2.val) ⊆ (↟db : Database).domain :=
  Database.asSet_subset_domain (R := Rel.castInfo) (by
    simp only [DBAbs.abs, List.mem_toFinset]
    exact List.mem_map_of_mem h)

private theorem company_domain (db : CompactDb) (movie id : I32)
    (h : (movie, id) ∈ db.movie_companies.val) :
    DBTuple.asSet (sorts := sorts Rel.movieCompanies) (movie.val, id.val) ⊆ (↟db : Database).domain :=
  Database.asSet_subset_domain (R := Rel.movieCompanies) (by
    simp only [DBAbs.abs, List.mem_toFinset]
    exact List.mem_map_of_mem h)

/-- FOL membership is equivalent to witnesses in the three compact input relations
that share a movie key and satisfy the strict year predicate. -/
theorem q30_fol_membership (db : CompactDb) (tuple : DBTuple (sorts q30_fol)) :
    tuple ∈ q30_fol.output ↟db ↔
      ∃ cast ∈ db.cast_infos.val, ∃ id : I32,
        (∃ title ∈ db.titles.val, title.id = cast.1 ∧ title.production_year.val > 1990) ∧
        (cast.1, id) ∈ db.movie_companies.val ∧
        (cast.1.val, cast.2.val, id.val) = tuple := by
  simp only [Query.output, Set.mem_toFinset, Query.resultSet, Set.mem_setOf_eq,
    DBTuple.satQuery, Form.sat]
  simp only [q30_fol, satConj, Form.sat', Assignment.evalT, Assignment.evalVars]
  simp [DBAbs.abs, RecordAbs.relAbs, RecordAbs.abs]
  constructor
  · rintro ⟨η, ⟨title, htitle, hteq⟩, ⟨movie, ci, hcast, hceq,
      key, mc, hcompany, hmeq, hyear⟩, hout⟩
    change (title.id.val, title.production_year.val) = _ at hteq
    change (movie.val, ci.val) = _ at hceq
    change (key.val, mc.val) = _ at hmeq
    have ht := congrArg Prod.fst hteq
    have hy := congrArg Prod.snd hteq
    have hc := congrArg Prod.fst hceq
    have hi := congrArg Prod.snd hceq
    have hk := congrArg Prod.fst hmeq
    have hm := congrArg Prod.snd hmeq
    dsimp only at ht hy hc hi hk hm
    have he : title.id = movie := by scalar_tac
    have hk' : key = movie := by scalar_tac
    change (1990 : Int) < η.eta.eval (s := .integer) "year" at hyear
    change (η.eta.eval (s := .integer) "movie", η.eta.eval (s := .integer) "ci.id",
      η.eta.eval (s := .integer) "mc.id") = tuple at hout
    rw [← hc, ← hi, ← hm] at hout
    subst movie
    subst key
    exact ⟨ci, title, hcast, htitle, hy.symm ▸ hyear, mc, hcompany, hout⟩
  · rintro ⟨ci, title, hcast, htitle, hyear, mc, hcompany, rfl⟩
    let η := @Assignment.fromIm
      [⟨.integer, "movie"⟩, ⟨.integer, "year"⟩, ⟨.integer, "ci.id"⟩, ⟨.integer, "mc.id"⟩]
      (title.id.val, title.production_year.val, ci.val, mc.val)
    have hdom : η.domain = q30_fol.form.fv := by
      rw [Assignment.fromImDom, ← Form.fvListFinset]
      decide
    have hadom : ∀ v ∈ q30_fol.form.fv, ⟨v.1, η.eval v.2⟩ ∈ adom q30_fol.form ↟db := by
      intro v hv
      apply Finset.mem_union_right
      have ht := title_domain db title htitle
      have hc := cast_domain db (title.id, ci) hcast
      have hm := company_domain db title.id mc hcompany
      simp [q30_fol] at hv
      fin_cases hv <;> simp [η, Assignment.fromIm, Assignment.eval]
      · exact hc (by simp [DBTuple.asSet])
      · exact hc (by simp [DBTuple.asSet])
      · exact hm (by simp [DBTuple.asSet])
      · exact ht (by simp [DBTuple.asSet, RecordAbs.abs])
    refine ⟨⟨η, hdom, hadom⟩, ⟨title, htitle, ?_⟩, ⟨title.id, ci, hcast, ?_,
      title.id, mc, hcompany, ?_, ?_⟩, ?_⟩ <;>
      simp [η, Assignment.eval, Assignment.fromIm] <;> try rfl
    all_goals assumption

end JoblightCompactRowQ30_optimized
