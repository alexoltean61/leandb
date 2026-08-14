import Aeneas
import VerifiedBespoke.Relational

open Aeneas Aeneas.Std

/-- `TypeAbs` is the class of types that can be abstracted to the domain of some
    database sort.
    Canonical instances:
    - `Std.I32` can be abstracted to `DBSort.integer`;
    - `String` can be abstracted to `DBSort.string`.
-/
class TypeAbs (α : Type) (s : outParam DBSort) where
  abs : α → s.domain

/-- `RecordAbs` is the class of types that can be abstracted to database tuples, whose
    sorts match a given term `b : β`.
    Canonical instances:
    - If `R[s₁, ... sₙ]` is a relation in a FOL database schema, and `Record` is the
    (Aeneas extractred) Rust struct implementing it, then `Record` can be abstracted to `R`.

      That is: any term of type `Record` can be seen as a DBTuple of sorts `s₁, ... sₙ`.
-/
class RecordAbs (α : Type) {β : outParam Type} [HasSorts β] (b : outParam β) where
  abs : α → DBTuple (sorts b)

class DBAbs [Schema] (α : Type) where
  abs : α → Database

/-- Given a `RecordAbs` instance, this function allows abstracting a *vector* of record elements
    to a *relation instance*; i.e., to a multiset of database tuples of the right sorts.
-/
def RecordAbs.relAbs {α : Type} [HasSorts β] {b : β} [RecordAbs α b]
  (vec : alloc.vec.Vec α) : Relation (sorts b) :=
    List.toFinset <| vec.1.map RecordAbs.abs

/-- Given a `RecordAbs` instance and a heterogenous list of variables of the right sorts,
    (??? who gives you the variables? how do you decide which record element to map to which variable?)
    this function allows abstracting a *record element* to an *assignment*: i.e., a finite map
    between the variables in the list, and the abstracted record contents.
-/
def RecordAbs.etaAbs {α : Type} [HasSorts β] {b : β} [RecordAbs α b]
  (vec : alloc.vec.Vec α) : Relation (sorts b) :=
    List.toFinset <| vec.1.map RecordAbs.abs

prefix:max "↟" => TypeAbs.abs
prefix:max "↟" => RecordAbs.abs
prefix:max "↟" => RecordAbs.relAbs
prefix:max "↟" => DBAbs.abs

@[grind]
instance : TypeAbs Std.I32 DBSort.integer where
  abs i := i.val
@[grind]
instance : TypeAbs String .string where
  abs := id

lemma recordAbsAppend {b : β} [HasSorts β] [RecordAbs α b]
  {vec vec' : alloc.vec.Vec α} (h : vec.1 = vec'.1 ++ [ el ]) :
    ↟vec = { (↟el : DBTuple _) } ∪ ↟vec' := by
  simp [RecordAbs.relAbs, h]
