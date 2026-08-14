-- Generated from src/joblight/joblight_no_agg.sql and the extracted compact schema.
import VerifiedBespoke.Abstraction
import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Generated

open Aeneas Aeneas.Std joblight_optimized_compact_q61.schema

namespace JoblightCompactRowQ61_optimized

inductive Rel where
  | title
  | movie_info
  | movie_info_idx
  | cast_info
  | movie_keyword
deriving DecidableEq, Fintype

scoped instance : Schema where
  Rel := Rel
  attrs
    | .title =>
      [⟨"id", .integer⟩]
    | .movie_info =>
      [⟨"movie_id", .integer⟩, ⟨"id", .integer⟩, ⟨"info_type_id", .integer⟩]
    | .movie_info_idx =>
      [⟨"movie_id", .integer⟩, ⟨"id", .integer⟩, ⟨"info_type_id", .integer⟩]
    | .cast_info =>
      [⟨"movie_id", .integer⟩, ⟨"id", .integer⟩]
    | .movie_keyword =>
      [⟨"movie_id", .integer⟩, ⟨"id", .integer⟩]

scoped instance : HasSorts Rel where
  sorts R := Schema.sorts R

def q61_fol : Query :=
  {{ (t.id: int, mi.id: int, mi_idx.id: int, ci.id: int, mk.id: int) |
    Rel.title(t.id) ∧
    Rel.movie_info(t.id, mi.id, 3) ∧
    Rel.movie_info_idx(t.id, mi_idx.id, 100) ∧
    Rel.cast_info(t.id, ci.id) ∧
    Rel.movie_keyword(t.id, mk.id) }}

instance instRecordAbsRowTMiMiIdxCiMkQueryQ61_fol : RecordAbs RowTMiMiIdxCiMk q61_fol where
  abs r := ⟨↟r.t_id, ↟r.mi_id, ↟r.mi_idx_id, ↟r.ci_id, ↟r.mk_id⟩

instance instDBAbsDb : DBAbs joblight_optimized_compact_q61.optimized.compact.q61.CompactDb where
  abs db := Database.mk fun
    | .title => List.toFinset (db.title_ids.val.map fun row => ↟row)
    | .movie_info => List.toFinset (db.movie_infos.val.map fun row => ⟨↟row.movie_id, ↟row.id, ↟row.info_type_id⟩)
    | .movie_info_idx => List.toFinset (db.movie_info_idxs.val.map fun row => ⟨↟row.movie_id, ↟row.id, ↟row.info_type_id⟩)
    | .cast_info => List.toFinset (db.cast_infos.val.map fun row => ⟨↟row.1, ↟row.2⟩)
    | .movie_keyword => List.toFinset (db.movie_keywords.val.map fun row => ⟨↟row.1, ↟row.2⟩)

def InputCapacity (db : joblight_optimized_compact_q61.optimized.compact.q61.CompactDb) : Prop :=
  db.title_ids.val.length < Usize.max ∧
  db.movie_infos.val.length < Usize.max ∧
  db.movie_info_idxs.val.length < Usize.max ∧
  db.cast_infos.val.length < Usize.max ∧
  db.movie_keywords.val.length < Usize.max

/-- Count matching rows with SQL bag multiplicities before abstraction to a set. -/
def answerCount (db : joblight_optimized_compact_q61.optimized.compact.q61.CompactDb) : Nat :=
  (db.title_ids.val.map fun titleRow =>
    (db.movie_infos.val.filter fun row => decide (row.movie_id = titleRow ∧ (row.info_type_id).val = (3))).length *
    (db.movie_info_idxs.val.filter fun row => decide (row.movie_id = titleRow ∧ (row.info_type_id).val = (100))).length *
    (db.cast_infos.val.filter fun row => decide (row.1 = titleRow)).length *
    (db.movie_keywords.val.filter fun row => decide (row.1 = titleRow)).length).sum

def AnswerCapacity (db : joblight_optimized_compact_q61.optimized.compact.q61.CompactDb) : Prop :=
  answerCount db ≤ Usize.max

end JoblightCompactRowQ61_optimized
