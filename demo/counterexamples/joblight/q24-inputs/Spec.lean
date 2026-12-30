import VerifiedBespoke.Abstraction
import VerifiedBespoke.Joblight.Optimized.Q24.CompactRow.Generated

open Aeneas Aeneas.Std
open joblight_optimized_compact_q24.schema joblight_optimized_compact_q24.optimized.compact.q24

namespace JoblightCompactRowQ24_optimized

inductive Rel where
  | castInfo
  | title
  | movieCompanies
deriving DecidableEq, Fintype

scoped instance : Schema where
  Rel := Rel
  attrs
    | .castInfo => [⟨"id", .integer⟩, ⟨"movie_id", .integer⟩, ⟨"role_id", .integer⟩]
    | .title => [⟨"id", .integer⟩]
    | .movieCompanies => [⟨"movie_id", .integer⟩, ⟨"id", .integer⟩]

scoped instance : HasSorts Rel where
  sorts R := Schema.sorts R

/-- JOB-light Q24 over precisely the columns used by its SELECT and WHERE clauses. -/
def q24_fol : Query :=
  {{ (ci.id: int, movie: int, mc.id: int) |
    Rel.castInfo(ci.id, movie, 4) ∧ Rel.title(movie) ∧ Rel.movieCompanies(movie, mc.id) }}

instance : RecordAbs CastRow Rel.castInfo where
  abs row := ⟨row.id.val, row.movie_id.val, row.role_id.val⟩

instance : RecordAbs I32 Rel.title where
  abs id := id.val

instance : RecordAbs (I32 × I32) Rel.movieCompanies where
  abs row := ⟨row.1.val, row.2.val⟩

instance : RecordAbs RowCiTMc q24_fol where
  abs row := ⟨row.ci_id.val, row.t_id.val, row.mc_id.val⟩

instance : DBAbs CompactDb where
  abs db := Database.mk fun R =>
    match R with
    | .castInfo => ↟db.cast_infos
    | .title => ↟db.title_ids
    | .movieCompanies => ↟db.movie_companies

def InputCapacity (db : CompactDb) : Prop :=
  db.title_ids.val.length < Usize.max ∧
  db.cast_infos.val.length < Usize.max ∧
  db.movie_companies.val.length < Usize.max

/-- Count output rows with their SQL bag multiplicities, before taking the abstract answer set. -/
def answerCount (db : CompactDb) : Nat :=
  (db.cast_infos.val.map fun cast =>
    if cast.role_id = 4#i32 then
      (db.title_ids.val.filter fun id => decide (id = cast.movie_id)).length *
        (db.movie_companies.val.filter fun row => decide (row.1 = cast.movie_id)).length
    else 0).sum

def AnswerCapacity (db : CompactDb) : Prop :=
  answerCount db ≤ Usize.max

end JoblightCompactRowQ24_optimized
