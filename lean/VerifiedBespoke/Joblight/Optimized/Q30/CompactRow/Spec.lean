import VerifiedBespoke.Abstraction
import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Generated

open Aeneas Aeneas.Std
open joblight_optimized_compact_q30.schema joblight_optimized_compact_q30.optimized.compact.q30

namespace JoblightCompactRowQ30_optimized

inductive Rel where
  | title
  | castInfo
  | movieCompanies
deriving DecidableEq, Fintype

scoped instance : Schema where
  Rel := Rel
  attrs
    | .title => [⟨"id", .integer⟩, ⟨"production_year", .integer⟩]
    | .castInfo => [⟨"movie_id", .integer⟩, ⟨"id", .integer⟩]
    | .movieCompanies => [⟨"movie_id", .integer⟩, ⟨"id", .integer⟩]

scoped instance : HasSorts Rel where
  sorts R := Schema.sorts R

/-- JOB-light Q30 over its projected title, cast, and company columns. -/
def q30_fol : Query :=
  {{ (movie: int, ci.id: int, mc.id: int) |
    Rel.title(movie, year) ∧ Rel.castInfo(movie, ci.id) ∧
      Rel.movieCompanies(movie, mc.id) ∧ year: int > 1990 }}

instance : RecordAbs TitleRow Rel.title where
  abs row := ⟨row.id.val, row.production_year.val⟩

instance : RecordAbs RowTCiMc q30_fol where
  abs row := ⟨row.t_id.val, row.ci_id.val, row.mc_id.val⟩

instance : DBAbs CompactDb where
  abs db := Database.mk fun R =>
    match R with
    | .title => ↟db.titles
    | .castInfo => List.toFinset (db.cast_infos.val.map fun row => ⟨row.1.val, row.2.val⟩)
    | .movieCompanies => List.toFinset (db.movie_companies.val.map fun row => ⟨row.1.val, row.2.val⟩)

def InputCapacity (db : CompactDb) : Prop :=
  db.titles.val.length < Usize.max ∧
  db.cast_infos.val.length < Usize.max ∧
  db.movie_companies.val.length < Usize.max

/-- Count the SQL bag cardinality, including duplicate qualifying titles and company rows. -/
def answerCount (db : CompactDb) : Nat :=
  (db.cast_infos.val.map fun cast =>
    (db.titles.val.filter fun title =>
      decide (title.id = cast.1 ∧ title.production_year.val > 1990)).length *
      (db.movie_companies.val.filter fun company => decide (company.1 = cast.1)).length).sum

def AnswerCapacity (db : CompactDb) : Prop :=
  answerCount db ≤ Usize.max

end JoblightCompactRowQ30_optimized
