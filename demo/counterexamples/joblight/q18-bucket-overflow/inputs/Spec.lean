-- Generated from src/joblight/joblight_no_agg.sql and the demo's integer column layout.
import VerifiedBespoke.GenericRows
import VerifiedBespoke.Joblight.Demo.Q18.FullRow.Generated

open Aeneas Aeneas.Std VerifiedBespoke.GenericRows

namespace JoblightDemoQ18

inductive Rel where
  | movie_keyword
  | title
  | cast_info
deriving DecidableEq, Fintype

scoped instance : Schema where
  Rel := Rel
  attrs
    | .movie_keyword => [⟨"id", .integer⟩, ⟨"movie_id", .integer⟩, ⟨"keyword_id", .integer⟩]
    | .title => [⟨"id", .integer⟩, ⟨"production_year", .integer⟩]
    | .cast_info => [⟨"id", .integer⟩, ⟨"movie_id", .integer⟩]

scoped instance : HasSorts Rel where
  sorts R := Schema.sorts R

def q18_fol : Query :=
  {{ (mk.id: int, t.id: int, ci.id: int) |
    Rel.movie_keyword(mk.id, t.id, 8200) ∧
    Rel.title(t.id, t.production_year) ∧
    Rel.cast_info(ci.id, t.id) ∧
    t.production_year: int > 2000 }}

def cellInt : DemoQuery.Cell → Option Int
  | .Int value => some value.val
  | _ => none

/-- A NULL in a join or filter column cannot satisfy its SQL comparison. -/
instance : DBAbs DemoQuery.Db where
  abs db := Database.mk fun
    | .movie_keyword => (db.movie_keyword.val.filterMap fun row => project cellInt row.val [0, 1, 2]).toFinset
    | .title => (db.title.val.filterMap fun row => project cellInt row.val [0, 2]).toFinset
    | .cast_info => (db.cast_info.val.filterMap fun row => project cellInt row.val [0, 2]).toFinset

def validCell : DemoQuery.Cell → Prop
  | .Null => True
  | .Int value => -(2 ^ 31 : Int) ≤ value.val ∧ value.val < (2 ^ 31 : Int)
  | _ => False

def validTable (width idColumn : Nat) (table : alloc.vec.Vec (alloc.vec.Vec DemoQuery.Cell)) : Prop :=
  table.val.length < Usize.max ∧
    ∀ row ∈ table.val, row.val.length = width ∧
      (∀ cell ∈ row.val, validCell cell) ∧ (intAt cellInt row.val idColumn).isSome = true

def wellFormed (db : DemoQuery.Db) : Prop :=
  validTable 3 0 db.movie_keyword ∧
  validTable 7 0 db.title ∧
  validTable 6 0 db.cast_info

def answerCount (db : DemoQuery.Db) : Nat :=
  (db.title.val.map fun titleRow =>
    match intAt cellInt titleRow.val 0 with
    | none => 0
    | some key =>
      if (intAt cellInt titleRow.val 2).any (fun value => decide (value > (2000))) then
        (db.movie_keyword.val.filter fun row => (intAt cellInt row.val 1 == some key) && (intAt cellInt row.val 2).any (fun value => decide (value = (8200)))).length *
        (db.cast_info.val.filter fun row => (intAt cellInt row.val 2 == some key)).length
      else 0).sum

instance : RecordAbs (DBTuple (sorts q18_fol)) q18_fol where
  abs := id

/-- Accept the actual Rust result only if every row decodes at the SQL projection's arity. -/
def checkedRun (db : DemoQuery.Db) : Result (alloc.vec.Vec (DBTuple (sorts q18_fol))) := do
  let rows ← DemoQuery.run db
  decodeOutput cellInt (List.range 3) rows

end JoblightDemoQ18
