import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Contract

open Aeneas Aeneas.Std joblight_optimized_compact_q61
open scoped JoblightCompactRowQ61_optimized

namespace JoblightCompactRowQ61_optimized

open optimized.compact.q61 schema

/-- A projected row has witnesses in all five compact input relations. -/
def Matches (db : CompactDb) (r : RowTMiMiIdxCiMk) : Prop :=
  r.t_id ∈ db.title_ids.val ∧
    (∃ m ∈ db.movie_infos.val,
      m.movie_id = r.t_id ∧ m.id = r.mi_id ∧ m.info_type_id = 3#i32) ∧
    (∃ m ∈ db.movie_info_idxs.val,
      m.movie_id = r.t_id ∧ m.id = r.mi_idx_id ∧ m.info_type_id = 100#i32) ∧
    (r.t_id, r.ci_id) ∈ db.cast_infos.val ∧
    (r.t_id, r.mk_id) ∈ db.movie_keywords.val

private theorem output_iff_facts (db : CompactDb) (tup : DBTuple (sorts q61_fol)) :
    tup ∈ q61_fol.output ↟db ↔
      tup.1 ∈ (↟db : Database).fact Rel.title ∧
      (tup.1, tup.2.1, 3) ∈ (↟db : Database).fact Rel.movie_info ∧
      (tup.1, tup.2.2.1, 100) ∈ (↟db : Database).fact Rel.movie_info_idx ∧
      (tup.1, tup.2.2.2.1) ∈ (↟db : Database).fact Rel.cast_info ∧
      (tup.1, tup.2.2.2.2) ∈ (↟db : Database).fact Rel.movie_keyword := by
  rw [Query.mem_output_assignment_iff q61_fol ↟db]
  · simp only [q61_fol]
    simp only [satConj]
    simp only [Form.sat', Assignment.evalT, Assignment.evalVars]
    constructor
    · rintro ⟨η, hf, rfl⟩
      exact hf
    · intro hf
      let η := @Assignment.fromIm q61_fol.vars tup
      refine ⟨η, ?_, ?_⟩
      · simp only [η, q61_fol, Assignment.fromIm, Assignment.eval]
        simp
        exact hf
      · simp [η, q61_fol, Assignment.fromIm, Assignment.eval]
  · decide
  · intro η dom h a ha
    simp only [q61_fol, satConj, Form.sat', Assignment.evalT] at h
    simp [q61_fol, Form.atoms, Form.and, Form.not] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp_all [Assignment.evalT]

/-- The FOL output consists exactly of abstractions of the matching compact rows. -/
theorem mem_output_iff_matches (db : CompactDb) (tup : DBTuple (sorts q61_fol)) :
    tup ∈ q61_fol.output ↟db ↔
      ∃ r : RowTMiMiIdxCiMk, Matches db r ∧ ↟r = tup := by
  rw [output_iff_facts]
  simp only [DBAbs.abs]
  have keywordFact (x : Int × Int) :
      x ∈ (db.movie_keywords.val.map fun row => (row.1.val, row.2.val)).toFinset ↔
        ∃ row ∈ db.movie_keywords.val, (row.1.val, row.2.val) = x := by
    rw [List.mem_toFinset, List.mem_map]
  erw [keywordFact (tup.1, tup.2.2.2.2)]
  simp only [List.mem_toFinset, List.mem_map, TypeAbs.abs]
  constructor
  · rintro ⟨⟨t, ht, et⟩, ⟨mi, hmi, emi⟩, ⟨mix, hmix, emix⟩,
      ⟨⟨ck, ci⟩, hci, eci⟩, ⟨⟨mkKey, mk⟩, hmk, emk⟩⟩
    simp only [Prod.mk.injEq] at emi emix eci emk
    have hkey1 : mi.movie_id = t := by scalar_tac
    have hkey2 : mix.movie_id = t := by scalar_tac
    have hkey3 : ck = t := by scalar_tac
    have hkey4 : mkKey = t := by scalar_tac
    refine ⟨⟨t, mi.id, mix.id, ci, mk⟩, ⟨ht, ⟨mi, hmi, hkey1, rfl, ?_⟩,
      ⟨mix, hmix, hkey2, rfl, ?_⟩, hkey3 ▸ hci, hkey4 ▸ hmk⟩, ?_⟩
    · scalar_tac
    · scalar_tac
    · change (t.val, mi.id.val, mix.id.val, ci.val, mk.val) = tup
      rw [et, emi.2.1, emix.2.1, eci.2, emk.2]
      rfl
  · rintro ⟨r, ⟨ht, ⟨mi, hmi, hy, hm, h3⟩, ⟨mix, hmix, hx, hmx, h100⟩,
      hc, hk⟩, rfl⟩
    refine ⟨⟨_, ht, rfl⟩, ⟨mi, hmi, ?_⟩, ⟨mix, hmix, ?_⟩,
      ⟨_, hc, rfl⟩, ⟨_, hk, rfl⟩⟩
    · simp [RecordAbs.abs, TypeAbs.abs, hy, hm, h3]; rfl
    · simp [RecordAbs.abs, TypeAbs.abs, hx, hmx, h100]; rfl

end JoblightCompactRowQ61_optimized
