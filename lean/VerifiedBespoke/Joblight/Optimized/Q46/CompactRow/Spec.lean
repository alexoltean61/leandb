-- Generated from src/joblight/joblight_no_agg.sql and the extracted compact schema.
import VerifiedBespoke.Abstraction
import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Generated

open Aeneas Aeneas.Std joblight_optimized_compact_q46.schema

namespace JoblightCompactRowQ46_optimized

inductive Rel where
  | title
  | movie_info
  | movie_info_idx
  | cast_info
deriving DecidableEq, Fintype

scoped instance : Schema where
  Rel := Rel
  attrs
    | .title =>
      [⟨"id", .integer⟩, ⟨"production_year", .integer⟩]
    | .movie_info =>
      [⟨"id", .integer⟩, ⟨"movie_id", .integer⟩, ⟨"info_type_id", .integer⟩]
    | .movie_info_idx =>
      [⟨"id", .integer⟩, ⟨"movie_id", .integer⟩, ⟨"info_type_id", .integer⟩]
    | .cast_info =>
      [⟨"id", .integer⟩, ⟨"movie_id", .integer⟩]

scoped instance : HasSorts Rel where
  sorts R := Schema.sorts R

def q46_fol : Query :=
  {{ (t.id: int, mi.id: int, mi_idx.id: int, ci.id: int) |
    Rel.title(t.id, t.production_year) ∧
    Rel.movie_info(mi.id, t.id, 3) ∧
    Rel.movie_info_idx(mi_idx.id, t.id, 101) ∧
    Rel.cast_info(ci.id, t.id) ∧
    t.production_year: int > 2008 ∧
    t.production_year: int < 2014 }}

instance instRecordAbsRowTMiMiIdxCiQueryQ46_fol : RecordAbs RowTMiMiIdxCi q46_fol where
  abs r := ⟨↟r.t_id, ↟r.mi_id, ↟r.mi_idx_id, ↟r.ci_id⟩

instance instDBAbsDb : DBAbs joblight_optimized_compact_q46.optimized.compact.q46.CompactDb where
  abs db := Database.mk fun
    | .title => List.toFinset (db.titles.val.map fun row => ⟨↟row.id, ↟row.production_year⟩)
    | .movie_info => List.toFinset (db.movie_infos.val.map fun row => ⟨↟row.id, ↟row.movie_id, ↟row.info_type_id⟩)
    | .movie_info_idx => List.toFinset (db.movie_info_idxs.val.map fun row => ⟨↟row.id, ↟row.movie_id, ↟row.info_type_id⟩)
    | .cast_info => List.toFinset (db.cast_infos.val.map fun row => ⟨↟row.id, ↟row.movie_id⟩)

def InputCapacity (db : joblight_optimized_compact_q46.optimized.compact.q46.CompactDb) : Prop :=
  db.titles.val.length < Usize.max ∧
  db.movie_infos.val.length < Usize.max ∧
  db.movie_info_idxs.val.length < Usize.max ∧
  db.cast_infos.val.length < Usize.max

/-- Count matching rows with SQL bag multiplicities before abstraction to a set. -/
def answerCount (db : joblight_optimized_compact_q46.optimized.compact.q46.CompactDb) : Nat :=
  (db.titles.val.map fun titleRow =>
    if (titleRow.production_year).val > (2008) ∧ (titleRow.production_year).val < (2014) then
      (db.movie_infos.val.filter fun row => decide (row.movie_id = titleRow.id ∧ (row.info_type_id).val = (3))).length *
      (db.movie_info_idxs.val.filter fun row => decide (row.movie_id = titleRow.id ∧ (row.info_type_id).val = (101))).length *
      (db.cast_infos.val.filter fun row => decide (row.movie_id = titleRow.id)).length
    else 0).sum

def AnswerCapacity (db : joblight_optimized_compact_q46.optimized.compact.q46.CompactDb) : Prop :=
  answerCount db ≤ Usize.max

end JoblightCompactRowQ46_optimized
