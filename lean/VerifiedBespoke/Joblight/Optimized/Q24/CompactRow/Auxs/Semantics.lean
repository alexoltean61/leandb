import VerifiedBespoke.Joblight.Optimized.Q24.CompactRow.Contract

open Aeneas Aeneas.Std
open joblight_optimized_compact_q24.schema
open joblight_optimized_compact_q24.optimized.compact.q24

namespace JoblightCompactRowQ24_optimized
open scoped JoblightCompactRowQ24_optimized

def matchingTitles (db : CompactDb) (movie : I32) : List I32 :=
  db.title_ids.val.filter fun id => decide (id = movie)

def matchingCompanies (db : CompactDb) (movie : I32) : List I32 :=
  (db.movie_companies.val.filter fun row => decide (row.1 = movie)).map Prod.snd

def joinedRow (movie cast company : I32) : RowCiTMc :=
  ⟨cast, movie, company⟩

def repeatedRows (n : Nat) (movie cast : I32) (companies : List I32) : List RowCiTMc :=
  (List.replicate n (companies.map (joinedRow movie cast))).flatten

def castAnswers (db : CompactDb) (cast : CastRow) : List RowCiTMc :=
  if cast.role_id = 4#i32 then
    repeatedRows (matchingTitles db cast.movie_id).length cast.movie_id cast.id
      (matchingCompanies db cast.movie_id)
  else []

def answers (db : CompactDb) : List RowCiTMc :=
  db.cast_infos.val.flatMap (castAnswers db)

theorem answers_length (db : CompactDb) : (answers db).length = answerCount db := by
  simp only [answers, answerCount, List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro cast _
  by_cases h : cast.role_id = 4#i32 <;>
    simp [castAnswers, repeatedRows, matchingTitles, matchingCompanies, h]

theorem mem_answers (db : CompactDb) (row : RowCiTMc) :
    row ∈ answers db ↔
      ∃ cast ∈ db.cast_infos.val, cast.role_id = 4#i32 ∧
        cast.movie_id ∈ db.title_ids.val ∧
        (cast.movie_id, row.mc_id) ∈ db.movie_companies.val ∧
        row.ci_id = cast.id ∧ row.t_id = cast.movie_id := by
  cases row
  simp [answers, castAnswers, repeatedRows, joinedRow, matchingTitles, matchingCompanies, List.mem_flatMap,
    List.mem_flatten, List.filter_eq_nil_iff, List.mem_filter]
  have eqVal (a b : I32) : a.val = b.val ↔ a = b :=
    ⟨IScalar.eq_of_val_eq, congrArg IScalar.val⟩
  simp only [eqVal]
  grind

private theorem fol_assignments (db : CompactDb) (tuple : DBTuple (sorts q24_fol)) :
    tuple ∈ q24_fol.output ↟db ↔
      ∃ η : Assignment,
        q24_fol.form.sat' ↟db η ∅ ∧ η.evalVars q24_fol.vars = tuple := by
  apply Query.mem_output_assignment_iff
  · decide
  · intro η dom hs a ha
    simp [q24_fol, Form.atoms, Form.and, Form.not] at ha
    simp [q24_fol, satConj, Form.sat'] at hs
    rcases ha with rfl | rfl | rfl
    · exact hs.1
    · exact hs.2.1
    · exact hs.2.2

theorem q24_membership (db : CompactDb) (tuple : DBTuple (sorts q24_fol)) :
    (∃ row ∈ answers db, (↟row : DBTuple (sorts q24_fol)) = tuple) ↔
      tuple ∈ q24_fol.output ↟db := by
  rw [fol_assignments]
  simp only [mem_answers]
  constructor
  · rintro ⟨row, ⟨cast, hc, hr, ht, hm, hi, hv⟩, rfl⟩
    let η := @Assignment.fromIm [⟨.integer, "ci.id"⟩, ⟨.integer, "movie"⟩,
      ⟨.integer, "mc.id"⟩] (row.ci_id.val, row.t_id.val, row.mc_id.val)
    refine ⟨η, ?_, ?_⟩
    · simp [q24_fol, satConj, Form.sat', Assignment.evalT, η, Assignment.fromIm,
        Assignment.eval, DBAbs.abs, RecordAbs.relAbs, RecordAbs.abs, hi, hv]
      exact ⟨⟨cast, hc, by rw [hr]; rfl⟩, cast.movie_id, ht, rfl,
        cast.movie_id, row.mc_id, hm, rfl⟩
    · simp [q24_fol, Assignment.evalVars, η, Assignment.fromIm, Assignment.eval, RecordAbs.abs]
  · rintro ⟨η, hs, rfl⟩
    simp [q24_fol, satConj, Form.sat', Assignment.evalT, DBAbs.abs, RecordAbs.relAbs,
      RecordAbs.abs] at hs
    obtain ⟨⟨cast, hc, he⟩, title, ht, hte, movie, company, hm, hme⟩ := hs
    change (cast.id.val, cast.movie_id.val, cast.role_id.val) =
      (η.eval (s := .integer) "ci.id", η.eval (s := .integer) "movie", (4 : Int)) at he
    change (movie.val, company.val) = (η.eval (s := .integer) "movie", η.eval (s := .integer) "mc.id") at hme
    change title.val = (η.eval (s := .integer) "movie" : Int) at hte
    have hrole : cast.role_id = 4#i32 :=
      IScalar.eq_of_val_eq (congrArg (fun p : Int × Int × Int => p.2.2) he)
    have hcast := congrArg (fun p : Int × Int × Int => p.1) he
    have hmovieId := congrArg (fun p : Int × Int × Int => p.2.1) he
    have hmMovie := congrArg (fun p : Int × Int => p.1) hme
    have hmCompany := congrArg (fun p : Int × Int => p.2) hme
    have htitle : title = cast.movie_id := IScalar.eq_of_val_eq (hte.trans hmovieId.symm)
    have hmovie : movie = cast.movie_id := IScalar.eq_of_val_eq (hmMovie.trans hmovieId.symm)
    refine ⟨⟨cast.id, cast.movie_id, company⟩, ⟨cast, hc, hrole, htitle ▸ ht, hmovie ▸ hm,
      rfl, rfl⟩, ?_⟩
    exact Prod.ext hcast (Prod.ext hmovieId hmCompany)

end JoblightCompactRowQ24_optimized
