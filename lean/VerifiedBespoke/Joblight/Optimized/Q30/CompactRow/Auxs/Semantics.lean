import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Spec

open Aeneas Aeneas.Std
open joblight_optimized_compact_q30.schema
open joblight_optimized_compact_q30.optimized.compact.q30
open scoped JoblightCompactRowQ30_optimized

namespace JoblightCompactRowQ30_optimized

/-- Each witness uses a title row, a cast row, and a company row with the same movie ID. -/
def HasWitness (db : CompactDb) (tuple : DBTuple (sorts q30_fol)) : Prop :=
  ∃ t ∈ db.titles.val, ∃ c ∈ db.cast_infos.val, ∃ m ∈ db.movie_companies.val,
    t.production_year.val > 1990 ∧ t.id = c.1 ∧ m.1 = c.1 ∧
      (c.1.val, c.2.val, m.2.val) = tuple

private theorem sat_iff (db : CompactDb) (η : Assignment)
    (dom : Finset ((s : DBSort) × s.domain)) :
    q30_fol.form.sat' (↟db) η dom ↔
      ((η.eval ("movie" : FV .integer), η.eval ("year" : FV .integer)) :
        DBTuple (sorts Rel.title)) ∈ (↟db : Database).fact Rel.title ∧
      ((η.eval ("movie" : FV .integer), η.eval ("ci.id" : FV .integer)) :
        DBTuple (sorts Rel.castInfo)) ∈ (↟db : Database).fact Rel.castInfo ∧
      ((η.eval ("movie" : FV .integer), η.eval ("mc.id" : FV .integer)) :
        DBTuple (sorts Rel.movieCompanies)) ∈ (↟db : Database).fact Rel.movieCompanies ∧
      (1990 : Int) < η.eval (s := .integer) "year" := by
  unfold q30_fol
  rw [satConj, satConj, satConj]
  rfl

private theorem atoms_sat (db : CompactDb) (η : Assignment) (dom)
    (hs : q30_fol.form.sat' (↟db) η dom) :
    ∀ a ∈ q30_fol.form.atoms, η.evalT a.terms ∈ (↟db : Database).fact a.rel := by
  obtain ⟨ht, hc, hm, _⟩ := (sat_iff db η dom).mp hs
  intro a ha
  simp [q30_fol, Form.and, Form.not, Form.atoms] at ha
  rcases ha with rfl | rfl | rfl
  · exact ht
  · exact hc
  · exact hm

theorem mem_fol_iff (db : CompactDb) (tuple : DBTuple (sorts q30_fol)) :
    tuple ∈ q30_fol.output (↟db) ↔ HasWitness db tuple := by
  rw [Query.mem_output_assignment_iff _ _ (by decide) (atoms_sat db)]
  simp only [sat_iff, HasWitness]
  change (∃ η : Assignment, _ ∧
    (η.eval (s := .integer) "movie", η.eval (s := .integer) "ci.id",
      η.eval (s := .integer) "mc.id") = tuple) ↔ _
  simp only [DBAbs.abs, RecordAbs.relAbs, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨η, ⟨⟨t, ht, hte⟩, ⟨c, hc, hce⟩, ⟨m, hm, hme⟩, hy⟩, htuple⟩
    change (t.id.val, t.production_year.val) = _ at hte
    obtain ⟨htk, hty⟩ := Prod.mk.inj hte
    obtain ⟨hck, hci⟩ := Prod.mk.inj hce
    obtain ⟨hmk, hmi⟩ := Prod.mk.inj hme
    refine ⟨t, ht, c, hc, m, hm, ?_, ?_, ?_, ?_⟩
    · simpa only [← hty] using hy
    · scalar_tac
    · scalar_tac
    · rw [← hck, ← hci, ← hmi] at htuple
      exact htuple
  · rintro ⟨t, ht, c, hc, m, hm, hy, htk, hmk, htuple⟩
    let η : Assignment := @Assignment.fromIm
      [⟨.integer, "movie"⟩, ⟨.integer, "year"⟩, ⟨.integer, "ci.id"⟩, ⟨.integer, "mc.id"⟩]
      (c.1.val, t.production_year.val, c.2.val, m.2.val)
    refine ⟨η, ⟨⟨t, ht, ?_⟩, ⟨c, hc, ?_⟩, ⟨m, hm, ?_⟩, ?_⟩, ?_⟩
    · simp only [RecordAbs.abs, htk]
      rfl
    · rfl
    · rw [hmk]
      rfl
    · exact hy
    · exact htuple

/-- SQL bag for one cast row. A qualifying title contributes a copy of the company matches. -/
def castAnswers (db : CompactDb) (cast : I32 × I32) : List RowTCiMc :=
  (db.titles.val.filter fun t => decide (t.id = cast.1 ∧ t.production_year.val > 1990)).flatMap
    fun _ => (db.movie_companies.val.filter fun m => decide (m.1 = cast.1)).map
      fun m => ⟨cast.1, cast.2, m.2⟩

def answerRows (db : CompactDb) : List RowTCiMc :=
  db.cast_infos.val.flatMap (castAnswers db)

private theorem length_flatMap_const (xs : List α) (ys : List β) :
    (xs.flatMap fun _ => ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem answerRows_length (db : CompactDb) : (answerRows db).length = answerCount db := by
  rw [answerRows, List.length_flatMap, answerCount]
  congr 1
  apply List.map_congr_left
  intro cast _
  simp only [castAnswers, length_flatMap_const, List.length_map]

/-- Membership in the abstracted SQL bag is equivalent to FOL satisfaction. -/
theorem mem_answerRows_iff (db : CompactDb) (tuple : DBTuple (sorts q30_fol)) :
    tuple ∈ (db |> answerRows |>.map (fun r => (↟r : DBTuple (sorts q30_fol)))).toFinset ↔
      tuple ∈ q30_fol.output (↟db) := by
  rw [mem_fol_iff]
  simp only [List.mem_toFinset, List.mem_map, List.mem_flatMap, answerRows, castAnswers,
    List.mem_filter, decide_eq_true_eq, HasWitness]
  constructor
  · rintro ⟨_, ⟨c, hc, t, ⟨ht, htk, hy⟩, m, ⟨hm, hmk⟩, rfl⟩, heq⟩
    exact ⟨t, ht, c, hc, m, hm, hy, htk, hmk, heq⟩
  · rintro ⟨t, ht, c, hc, m, hm, hy, htk, hmk, heq⟩
    exact ⟨_, ⟨c, hc, t, ⟨ht, htk, hy⟩, m, ⟨hm, hmk⟩, rfl⟩, heq⟩

theorem abs_eq_of_answerRows (db : CompactDb) (res : alloc.vec.Vec RowTCiMc)
    (h : res.val = answerRows db) : (↟res : Relation (sorts q30_fol)) = q30_fol.output (↟db) := by
  ext tuple
  simp only [RecordAbs.relAbs, h]
  exact mem_answerRows_iff db tuple

end JoblightCompactRowQ30_optimized
