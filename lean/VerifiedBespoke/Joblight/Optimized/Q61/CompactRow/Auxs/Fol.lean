import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Spec

open Aeneas Aeneas.Std
open joblight_optimized_compact_q61.schema joblight_optimized_compact_q61.optimized.compact.q61

namespace JoblightCompactRowQ61_optimized

/-- The five input witnesses for a compact result row. -/
def JoinWitness (db : CompactDb) (row : RowTMiMiIdxCiMk) : Prop :=
  row.t_id ∈ db.title_ids.val ∧
  (∃ mi ∈ db.movie_infos.val,
    mi.movie_id = row.t_id ∧ mi.id = row.mi_id ∧ mi.info_type_id.val = 3) ∧
  (∃ mi ∈ db.movie_info_idxs.val,
    mi.movie_id = row.t_id ∧ mi.id = row.mi_idx_id ∧ mi.info_type_id.val = 100) ∧
  (row.t_id, row.ci_id) ∈ db.cast_infos.val ∧
  (row.t_id, row.mk_id) ∈ db.movie_keywords.val

/-- Compact join witnesses and the fixed FOL answers determine the same tuples. -/
theorem q61_fol_membership (db : CompactDb) (tuple : DBTuple (sorts q61_fol)) :
    tuple ∈ q61_fol.output ↟db ↔
      ∃ row : RowTMiMiIdxCiMk, JoinWitness db row ∧ ↟row = tuple := by
  simp only [Query.output, Set.mem_toFinset, Query.resultSet, Set.mem_setOf_eq,
    DBTuple.satQuery, Form.sat]
  simp only [q61_fol, satConj]
  simp only [Form.sat', Assignment.evalT, Assignment.evalVars]
  simp only [DBAbs.abs, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨η, ⟨⟨t, ht, hte⟩, ⟨mi, hmi, hmie⟩, ⟨idx, hidx, hidxe⟩,
      ⟨ci, hci, hcie⟩, ⟨mk, hmk, hmke⟩⟩, hout⟩
    change t.val = _ at hte
    change (mi.movie_id.val, mi.id.val, mi.info_type_id.val) =
      (η.eta.eval (s := .integer) "t.id", η.eta.eval (s := .integer) "mi.id", 3) at hmie
    change (idx.movie_id.val, idx.id.val, idx.info_type_id.val) =
      (η.eta.eval (s := .integer) "t.id", η.eta.eval (s := .integer) "mi_idx.id", 100) at hidxe
    change (ci.1.val, ci.2.val) =
      (η.eta.eval (s := .integer) "t.id", η.eta.eval (s := .integer) "ci.id") at hcie
    change (mk.1.val, mk.2.val) =
      (η.eta.eval (s := .integer) "t.id", η.eta.eval (s := .integer) "mk.id") at hmke
    obtain ⟨hm1, hm23⟩ := Prod.mk.inj hmie
    obtain ⟨hm2, hm3⟩ := Prod.mk.inj hm23
    obtain ⟨hi1, hi23⟩ := Prod.mk.inj hidxe
    obtain ⟨hi2, hi3⟩ := Prod.mk.inj hi23
    obtain ⟨hc1, hc2⟩ := Prod.mk.inj hcie
    obtain ⟨hk1, hk2⟩ := Prod.mk.inj hmke
    have hmiKey : mi.movie_id = t := by scalar_tac
    have hidxKey : idx.movie_id = t := by scalar_tac
    have hciKey : ci.1 = t := by scalar_tac
    have hmkKey : mk.1 = t := by scalar_tac
    refine ⟨⟨t, mi.id, idx.id, ci.2, mk.2⟩, ⟨ht, ⟨mi, hmi, hmiKey, rfl, hm3⟩,
      ⟨idx, hidx, hidxKey, rfl, hi3⟩, ?_, ?_⟩, ?_⟩
    · rw [← hciKey, Prod.eta]
      exact hci
    · rw [← hmkKey, Prod.eta]
      exact hmk
    · change (t.val, mi.id.val, idx.id.val, ci.2.val, mk.2.val) = tuple
      rw [hte, hm2, hi2, hc2, hk2]
      exact hout
  · rintro ⟨row, ⟨ht, ⟨mi, hmi, hmiKey, hmiId, hmiType⟩,
      ⟨idx, hidx, hidxKey, hidxId, hidxType⟩, hci, hmk⟩, rfl⟩
    let η := @Assignment.fromIm
      [⟨.integer, "t.id"⟩, ⟨.integer, "mi.id"⟩, ⟨.integer, "mi_idx.id"⟩,
        ⟨.integer, "ci.id"⟩, ⟨.integer, "mk.id"⟩]
      (row.t_id.val, row.mi_id.val, row.mi_idx_id.val, row.ci_id.val, row.mk_id.val)
    have hdom : η.domain = q61_fol.form.fv := by
      rw [Assignment.fromImDom, ← Form.fvListFinset]
      decide
    have tFact : (row.t_id.val : DBTuple (sorts Rel.title)) ∈ (↟db : Database).fact .title := by
      exact List.mem_toFinset.mpr (List.mem_map_of_mem ht)
    have miFact : (⟨mi.movie_id.val, mi.id.val, mi.info_type_id.val⟩ :
        DBTuple (sorts Rel.movie_info)) ∈ (↟db : Database).fact .movie_info := by
      exact List.mem_toFinset.mpr (List.mem_map_of_mem hmi)
    have idxFact : (⟨idx.movie_id.val, idx.id.val, idx.info_type_id.val⟩ :
        DBTuple (sorts Rel.movie_info_idx)) ∈ (↟db : Database).fact .movie_info_idx := by
      exact List.mem_toFinset.mpr (List.mem_map_of_mem hidx)
    have ciFact : (⟨row.t_id.val, row.ci_id.val⟩ :
        DBTuple (sorts Rel.cast_info)) ∈ (↟db : Database).fact .cast_info := by
      exact List.mem_toFinset.mpr (List.mem_map_of_mem hci)
    have mkFact : (⟨row.t_id.val, row.mk_id.val⟩ :
        DBTuple (sorts Rel.movie_keyword)) ∈ (↟db : Database).fact .movie_keyword := by
      exact List.mem_toFinset.mpr (List.mem_map_of_mem hmk)
    have hadom : ∀ v ∈ q61_fol.form.fv, ⟨v.1, η.eval v.2⟩ ∈ adom q61_fol.form ↟db := by
      intro v hv
      apply Finset.mem_union_right
      have hdT := Database.asSet_subset_domain (R := Rel.title) tFact
      have hdMi := Database.asSet_subset_domain (R := Rel.movie_info) miFact
      have hdIdx := Database.asSet_subset_domain (R := Rel.movie_info_idx) idxFact
      have hdCi := Database.asSet_subset_domain (R := Rel.cast_info) ciFact
      have hdMk := Database.asSet_subset_domain (R := Rel.movie_keyword) mkFact
      simp [q61_fol] at hv
      fin_cases hv <;> simp [η, Assignment.fromIm, Assignment.eval]
      · exact hdMi (by simp [DBTuple.asSet, hmiId])
      · exact hdIdx (by simp [DBTuple.asSet, hidxId])
      · exact hdCi (by simp [DBTuple.asSet])
      · apply hdT
        exact Finset.mem_singleton_self _
      · exact hdMk (by simp [DBTuple.asSet])
    refine ⟨⟨η, hdom, hadom⟩, ⟨⟨row.t_id, ht, ?_⟩, ⟨mi, hmi, ?_⟩,
      ⟨idx, hidx, ?_⟩, ⟨(row.t_id, row.ci_id), hci, ?_⟩,
      ⟨(row.t_id, row.mk_id), hmk, ?_⟩⟩, ?_⟩ <;>
      simp [η, Assignment.eval, Assignment.fromIm, TypeAbs.abs, RecordAbs.abs,
        hmiKey, hmiId, hmiType, hidxKey, hidxId, hidxType] <;> rfl

end JoblightCompactRowQ61_optimized
