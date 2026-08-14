import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Spec

open Aeneas Aeneas.Std
open joblight_optimized_compact_q46.schema joblight_optimized_compact_q46.optimized.compact.q46

namespace JoblightCompactRowQ46_optimized

def JoinWitness (db : CompactDb) (row : RowTMiMiIdxCi) : Prop :=
  (∃ t ∈ db.titles.val, t.id = row.t_id ∧ 2008 < t.production_year.val ∧
    t.production_year.val < 2014) ∧
  (∃ mi ∈ db.movie_infos.val,
    mi.movie_id = row.t_id ∧ mi.id = row.mi_id ∧ mi.info_type_id.val = 3) ∧
  (∃ idx ∈ db.movie_info_idxs.val,
    idx.movie_id = row.t_id ∧ idx.id = row.mi_idx_id ∧ idx.info_type_id.val = 101) ∧
  (∃ ci ∈ db.cast_infos.val, ci.movie_id = row.t_id ∧ ci.id = row.ci_id)

/-- FOL answers are exactly the abstractions of rows with four matching input witnesses. -/
theorem q46_fol_membership (db : CompactDb) (tuple : DBTuple (sorts q46_fol)) :
    tuple ∈ q46_fol.output ↟db ↔
      ∃ row : RowTMiMiIdxCi, JoinWitness db row ∧ ↟row = tuple := by
  classical
  simp only [Query.output, Set.mem_toFinset, Query.resultSet, Set.mem_setOf_eq,
    DBTuple.satQuery, Form.sat]
  simp only [q46_fol, satConj]
  simp only [Form.sat', Assignment.evalT, Assignment.evalVars]
  simp only [DBAbs.abs, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨η, ⟨⟨t, ht, hte⟩, ⟨mi, hmi, hmie⟩, ⟨idx, hidx, hidxe⟩,
      ⟨ci, hci, hcie⟩, hlo, hhi⟩, hout⟩
    change (t.id.val, t.production_year.val) =
      (η.eta.eval (s := .integer) "t.id", η.eta.eval (s := .integer) "t.production_year") at hte
    change (mi.id.val, mi.movie_id.val, mi.info_type_id.val) =
      (η.eta.eval (s := .integer) "mi.id", η.eta.eval (s := .integer) "t.id", 3) at hmie
    change (idx.id.val, idx.movie_id.val, idx.info_type_id.val) =
      (η.eta.eval (s := .integer) "mi_idx.id", η.eta.eval (s := .integer) "t.id", 101) at hidxe
    change (ci.id.val, ci.movie_id.val) =
      (η.eta.eval (s := .integer) "ci.id", η.eta.eval (s := .integer) "t.id") at hcie
    obtain ⟨ht1, ht2⟩ := Prod.mk.inj hte
    obtain ⟨hm1, hm23⟩ := Prod.mk.inj hmie
    obtain ⟨hm2, hm3⟩ := Prod.mk.inj hm23
    obtain ⟨hi1, hi23⟩ := Prod.mk.inj hidxe
    obtain ⟨hi2, hi3⟩ := Prod.mk.inj hi23
    obtain ⟨hc1, hc2⟩ := Prod.mk.inj hcie
    have hmiKey : mi.movie_id = t.id := by scalar_tac
    have hidxKey : idx.movie_id = t.id := by scalar_tac
    have hciKey : ci.movie_id = t.id := by scalar_tac
    refine ⟨⟨t.id, mi.id, idx.id, ci.id⟩, ⟨⟨t, ht, rfl, ?_, ?_⟩,
      ⟨mi, hmi, hmiKey, rfl, hm3⟩, ⟨idx, hidx, hidxKey, rfl, hi3⟩,
      ⟨ci, hci, hciKey, rfl⟩⟩, ?_⟩
    · rw [ht2]
      exact hlo
    · rw [ht2]
      exact hhi
    · change (t.id.val, mi.id.val, idx.id.val, ci.id.val) = tuple
      rw [ht1, hm1, hi1, hc1]
      exact hout
  · rintro ⟨row, ⟨⟨t, ht, htId, hlo, hhi⟩, ⟨mi, hmi, hmiKey, hmiId, hmiType⟩,
      ⟨idx, hidx, hidxKey, hidxId, hidxType⟩, ⟨ci, hci, hciKey, hciId⟩⟩, rfl⟩
    let η := @Assignment.fromIm
      [⟨.integer, "t.id"⟩, ⟨.integer, "t.production_year"⟩, ⟨.integer, "mi.id"⟩,
        ⟨.integer, "mi_idx.id"⟩, ⟨.integer, "ci.id"⟩]
      (row.t_id.val, t.production_year.val, row.mi_id.val, row.mi_idx_id.val, row.ci_id.val)
    have hdom : η.domain = q46_fol.form.fv := by
      rw [Assignment.fromImDom, ← Form.fvListFinset]
      decide
    have tFact : (⟨t.id.val, t.production_year.val⟩ : DBTuple (sorts Rel.title)) ∈
        (↟db : Database).fact .title :=
      List.mem_toFinset.mpr (List.mem_map_of_mem ht)
    have miFact : (⟨mi.id.val, mi.movie_id.val, mi.info_type_id.val⟩ :
        DBTuple (sorts Rel.movie_info)) ∈ (↟db : Database).fact .movie_info :=
      List.mem_toFinset.mpr (List.mem_map_of_mem hmi)
    have idxFact : (⟨idx.id.val, idx.movie_id.val, idx.info_type_id.val⟩ :
        DBTuple (sorts Rel.movie_info_idx)) ∈ (↟db : Database).fact .movie_info_idx :=
      List.mem_toFinset.mpr (List.mem_map_of_mem hidx)
    have ciFact : (⟨ci.id.val, ci.movie_id.val⟩ :
        DBTuple (sorts Rel.cast_info)) ∈ (↟db : Database).fact .cast_info :=
      List.mem_toFinset.mpr (List.mem_map_of_mem hci)
    have hadom : ∀ v ∈ q46_fol.form.fv, ⟨v.1, η.eval v.2⟩ ∈ adom q46_fol.form ↟db := by
      intro v hv
      apply Finset.mem_union_right
      have hdT := Database.asSet_subset_domain (R := Rel.title) tFact
      have hdMi := Database.asSet_subset_domain (R := Rel.movie_info) miFact
      have hdIdx := Database.asSet_subset_domain (R := Rel.movie_info_idx) idxFact
      have hdCi := Database.asSet_subset_domain (R := Rel.cast_info) ciFact
      simp [q46_fol] at hv
      fin_cases hv <;> simp [η, Assignment.fromIm, Assignment.eval]
      · exact hdMi (by simp [DBTuple.asSet, hmiId])
      · exact hdIdx (by simp [DBTuple.asSet, hidxId])
      · exact hdCi (by simp [DBTuple.asSet, hciId])
      · exact hdT (by simp [DBTuple.asSet, htId])
      · exact hdT (by simp [DBTuple.asSet])
    refine ⟨⟨η, hdom, hadom⟩, ⟨⟨t, ht, ?_⟩, ⟨mi, hmi, ?_⟩,
      ⟨idx, hidx, ?_⟩, ⟨ci, hci, ?_⟩, ?_, ?_⟩, ?_⟩ <;>
      simp [η, Assignment.eval, Assignment.fromIm, TypeAbs.abs, RecordAbs.abs,
        htId, hmiKey, hmiId, hmiType, hidxKey, hidxId, hidxType, hciKey, hciId] <;> first | exact hlo | exact hhi | rfl

end JoblightCompactRowQ46_optimized
