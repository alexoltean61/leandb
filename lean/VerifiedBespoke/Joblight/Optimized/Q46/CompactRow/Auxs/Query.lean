import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Contract

open Aeneas Aeneas.Std joblight_optimized_compact_q46
open joblight_optimized_compact_q46.optimized.compact.q46
open scoped JoblightCompactRowQ46_optimized

namespace JoblightCompactRowQ46_optimized

/-- The row witnesses of the compact Q46 join, including the three join
equalities and the predicates on the input rows. -/
def Joined (db : CompactDb) (t : Title) (mi mx : MovieInfo) (ci : CastInfo) : Prop :=
  t ∈ db.titles.val ∧ mi ∈ db.movie_infos.val ∧
  mx ∈ db.movie_info_idxs.val ∧ ci ∈ db.cast_infos.val ∧
  mi.movie_id = t.id ∧ mx.movie_id = t.id ∧ ci.movie_id = t.id ∧
  mi.info_type_id.val = 3 ∧ mx.info_type_id.val = 101 ∧
  2008 < t.production_year.val ∧ t.production_year.val < 2014

def joinedRow (t : Title) (mi mx : MovieInfo) (ci : CastInfo) : schema.RowTMiMiIdxCi :=
  ⟨t.id, mi.id, mx.id, ci.id⟩

private theorem output_assignment (db : CompactDb) (tuple : DBTuple (sorts q46_fol)) :
    tuple ∈ q46_fol.output ↟db ↔
      ∃ η : Assignment, q46_fol.form.sat' ↟db η ∅ ∧ η.evalVars q46_fol.vars = tuple := by
  apply Query.mem_output_assignment_iff
  · decide
  · intro η dom hs a ha
    simp only [q46_fol, satConj] at hs
    simp only [Form.sat'] at hs
    simp [q46_fol, Form.atoms] at ha
    rcases ha with h | h | h | h <;> subst a
    · exact hs.1
    · exact hs.2.1
    · exact hs.2.2.1
    · exact hs.2.2.2.1

/-- Soundness and completeness of the row-witness characterization of the
checked-in FOL query. The witnesses are actual rows of the compact database. -/
theorem mem_output_iff_joined (db : CompactDb) (tuple : Int × Int × Int × Int) :
    tuple ∈ q46_fol.output ↟db ↔
      ∃ t mi mx ci, Joined db t mi mx ci ∧ ↟(joinedRow t mi mx ci) = tuple := by
  change tuple ∈ q46_fol.output ↟db ↔
    ∃ t mi mx ci, Joined db t mi mx ci ∧ (t.id.val, mi.id.val, mx.id.val, ci.id.val) = tuple
  erw [output_assignment db tuple]
  simp only [q46_fol, satConj]
  simp only [Form.sat', Assignment.evalT, Assignment.evalVars,
    DBAbs.abs, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨η, ⟨⟨t, ht, et⟩, ⟨mi, hm, em⟩, ⟨mx, hx, ex⟩, ⟨ci, hc, ec⟩, hgt, hlt⟩, he⟩
    change (t.id.val, t.production_year.val) = (η.eval (s := .integer) "t.id", η.eval (s := .integer) "t.production_year") at et
    change (mi.id.val, mi.movie_id.val, mi.info_type_id.val) = (η.eval (s := .integer) "mi.id", η.eval (s := .integer) "t.id", 3) at em
    change (mx.id.val, mx.movie_id.val, mx.info_type_id.val) = (η.eval (s := .integer) "mi_idx.id", η.eval (s := .integer) "t.id", 101) at ex
    change (ci.id.val, ci.movie_id.val) = (η.eval (s := .integer) "ci.id", η.eval (s := .integer) "t.id") at ec
    obtain ⟨etId, etYear⟩ := Prod.mk.inj et
    obtain ⟨emId, emRest⟩ := Prod.mk.inj em
    obtain ⟨emKey, emType⟩ := Prod.mk.inj emRest
    obtain ⟨exId, exRest⟩ := Prod.mk.inj ex
    obtain ⟨exKey, exType⟩ := Prod.mk.inj exRest
    obtain ⟨ecId, ecKey⟩ := Prod.mk.inj ec
    refine ⟨t, mi, mx, ci, ⟨ht, hm, hx, hc, ?_, ?_, ?_, emType, exType, ?_, ?_⟩, ?_⟩
    · exact IScalar.eq_of_val_eq (emKey.trans etId.symm)
    · exact IScalar.eq_of_val_eq (exKey.trans etId.symm)
    · exact IScalar.eq_of_val_eq (ecKey.trans etId.symm)
    · change (2008 : Int) < η.eval (s := .integer) "t.production_year" at hgt
      rw [etYear]
      exact hgt
    · change η.eval (s := .integer) "t.production_year" < (2014 : Int) at hlt
      rw [etYear]
      exact hlt
    · change (η.eval (s := .integer) "t.id", η.eval (s := .integer) "mi.id",
        η.eval (s := .integer) "mi_idx.id", η.eval (s := .integer) "ci.id") = tuple at he
      rw [etId, emId, exId, ecId]
      exact he
  · rintro ⟨t, mi, mx, ci, ⟨ht, hm, hx, hc, ejm, ejx, ejc, efm, efx, hgt, hlt⟩, rfl⟩
    let η := @Assignment.fromIm
      [⟨.integer, "t.id"⟩, ⟨.integer, "t.production_year"⟩, ⟨.integer, "mi.id"⟩,
        ⟨.integer, "mi_idx.id"⟩, ⟨.integer, "ci.id"⟩]
      (t.id.val, t.production_year.val, mi.id.val, mx.id.val, ci.id.val)
    refine ⟨η, ⟨⟨t, ht, ?_⟩, ⟨mi, hm, ?_⟩, ⟨mx, hx, ?_⟩, ⟨ci, hc, ?_⟩, ?_, ?_⟩, ?_⟩
    all_goals
      simp [η, Assignment.fromIm, Assignment.eval, Finmap.lookup_insert_of_ne,
        TypeAbs.abs, ejm, ejx, ejc, efm, efx] <;> first | rfl | assumption


/-- A list model of the SQL join that retains one copy for each set of input
row witnesses. -/
def sqlRows (db : CompactDb) : List schema.RowTMiMiIdxCi :=
  db.titles.val.flatMap fun t =>
    if 2008 < t.production_year.val ∧ t.production_year.val < 2014 then
      let infos := db.movie_infos.val.filter fun r => decide (r.movie_id = t.id ∧ r.info_type_id.val = 3)
      let indexes := db.movie_info_idxs.val.filter fun r => decide (r.movie_id = t.id ∧ r.info_type_id.val = 101)
      let cast := db.cast_infos.val.filter fun r => decide (r.movie_id = t.id)
      infos.flatMap fun mi => indexes.flatMap fun mx => cast.map (joinedRow t mi mx)
    else []

theorem mem_sqlRows_iff (db : CompactDb) (row : schema.RowTMiMiIdxCi) :
    row ∈ sqlRows db ↔ ∃ t mi mx ci, Joined db t mi mx ci ∧ joinedRow t mi mx ci = row := by
  simp only [sqlRows, List.mem_flatMap]
  constructor
  · rintro ⟨t, ht, h⟩
    split at h
    · next hy =>
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
      rcases h with ⟨mi, ⟨hm, hjm, htm⟩, mx, ⟨hx, hjx, htx⟩, ci, ⟨hc, hjc⟩, rfl⟩
      exact ⟨t, mi, mx, ci, ⟨ht, hm, hx, hc, hjm, hjx, hjc, htm, htx, hy.1, hy.2⟩, rfl⟩
    · cases h
  · rintro ⟨t, mi, mx, ci, ⟨ht, hm, hx, hc, hjm, hjx, hjc, htm, htx, hlo, hhi⟩, rfl⟩
    refine ⟨t, ht, ?_⟩
    rw [if_pos ⟨hlo, hhi⟩]
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨mi, ⟨hm, hjm, htm⟩, mx, ⟨hx, hjx, htx⟩, ci, ⟨hc, hjc⟩, rfl⟩

private theorem length_flatMap_const {xs : List α} {f : α → List β} {n : Nat}
    (h : ∀ x ∈ xs, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy])), Nat.add_mul]
    omega

theorem length_sqlRows (db : CompactDb) : (sqlRows db).length = answerCount db := by
  simp only [sqlRows, answerCount, List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro t _
  split
  · rw [length_flatMap_const (n :=
        (db.movie_info_idxs.val.filter fun r => decide (r.movie_id = t.id ∧ r.info_type_id.val = 101)).length *
        (db.cast_infos.val.filter fun r => decide (r.movie_id = t.id)).length)]
    · exact (Nat.mul_assoc _ _ _).symm
    · intro mi _
      apply length_flatMap_const
      simp
  · rfl

/-- Any executable join whose result has the same raw row membership as the
list model has both inclusions of the specified FOL output. -/
theorem abstract_eq_output (db : CompactDb) (out : alloc.vec.Vec schema.RowTMiMiIdxCi)
    (h : ∀ row, row ∈ out.val ↔ row ∈ sqlRows db) :
    ↟out = q46_fol.output ↟db := by
  ext tuple
  rw [RecordAbs.relAbs, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨row, hr, rfl⟩
    obtain ⟨t, mi, mx, ci, hj, rfl⟩ := (mem_sqlRows_iff db row).mp ((h row).mp hr)
    exact (mem_output_iff_joined db _).mpr ⟨t, mi, mx, ci, hj, rfl⟩
  · intro ht
    obtain ⟨t, mi, mx, ci, hj, he⟩ := (mem_output_iff_joined db _).mp ht
    exact ⟨joinedRow t mi mx ci,
      (h _).mpr ((mem_sqlRows_iff db _).mpr ⟨t, mi, mx, ci, hj, rfl⟩), he⟩

end JoblightCompactRowQ46_optimized
