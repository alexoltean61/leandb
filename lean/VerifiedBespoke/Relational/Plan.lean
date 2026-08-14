import VerifiedBespoke.Relational.Tuple

/-! # Query plans

    A plan is a function from database instances to relations. Plans are shallow: they are
    ordinary Lean functions, built from the combinators below, and two plans are equal when
    they return the same relation on every database.

    * `Plan.scan`: read a relation of the database;
    * `Plan.select`, `Plan.project`, `Plan.map`: selection, projection and generalised projection;
    * `Plan.product`, `Plan.join`: cartesian product and (theta-)join.
-/

/-- A query plan producing a relation of sorts `ss`. -/
abbrev Plan [Schema] (ss : List DBSort) := Database → Relation ss

namespace Plan

variable [S : Schema] {ss ss₁ ss₂ : List DBSort}

/-- Reads the relation `R` of the database. -/
def scan (R : S.Rel) : Plan (S.sorts R) :=
  fun D => D.fact R

/-- Selection `σ_p`: keeps the tuples produced by `P` that satisfy `p`. -/
def select (p : DBTuple ss → Prop) [DecidablePred p] (P : Plan ss) : Plan ss :=
  fun D => Relation.select p (P D)

/-- Projection `π_cols`: keeps the columns `cols` of the tuples produced by `P`, in that order. -/
def project (cols : List (Fin ss.length)) (P : Plan ss) : Plan (cols.map ss.get) :=
  fun D => Relation.project cols (P D)

/-- Generalised projection: applies `f` to every tuple produced by `P`. -/
def map (f : DBTuple ss₁ → DBTuple ss₂) (P : Plan ss₁) : Plan ss₂ :=
  fun D => (P D).image f

/-- Cartesian product of the results of `P` and `Q`. -/
def product (P : Plan ss₁) (Q : Plan ss₂) : Plan (ss₁ ++ ss₂) :=
  fun D => Relation.product (P D) (Q D)

/-- Theta-join of the results of `P` and `Q` on the condition `p`. -/
def join (p : DBTuple ss₁ → DBTuple ss₂ → Prop) [∀ t u, Decidable (p t u)]
    (P : Plan ss₁) (Q : Plan ss₂) : Plan (ss₁ ++ ss₂) :=
  fun D => Relation.join p (P D) (Q D)

end Plan

section Tests

private inductive PlanTestRel where
  | cast
  | title
deriving DecidableEq, Fintype

private local instance : Schema where
  Rel := PlanTestRel
  attrs
    | .cast  => [⟨"id", .integer⟩, ⟨"person_id", .integer⟩, ⟨"movie_id", .integer⟩]
    | .title => [⟨"id", .integer⟩, ⟨"title", .string⟩]

private def testDB : Database where
  fact
    | PlanTestRel.cast  => {(1, 10, 100), (2, 20, 200), (3, 30, 100), (4, 40, 999)}
    | PlanTestRel.title => {(100, "Alien"), (200, "Brazil")}

private def emptyDB : Database where
  fact
    | PlanTestRel.cast  => ∅
    | PlanTestRel.title => {(100, "Alien")}

private def castPlan : Plan [.integer, .integer, .integer] := Plan.scan PlanTestRel.cast
private def titlePlan : Plan [.integer, .string] := Plan.scan PlanTestRel.title

private def castRows : Relation [.integer, .integer, .integer] :=
  {(1, 10, 100), (2, 20, 200), (3, 30, 100), (4, 40, 999)}

example : castPlan testDB = castRows := by decide

private def ofAlien : Relation [.integer, .integer, .integer] := {(1, 10, 100), (3, 30, 100)}

example :
    Plan.select (fun c : DBTuple [.integer, .integer, .integer] => c.get 2 = (100 : ℤ)) castPlan testDB
      = ofAlien := by decide

/-- `SELECT t.id, ci.person_id, t.id FROM cast ci, title t WHERE t.id = ci.movie_id`.
    The join's sort list is `_ ++ _`; numeric column indices need it written out. -/
private def q1Plan :=
  Plan.project [3, 1, 3] <|
    Plan.join (fun ci t => ci.get 2 = t.get 0)
      castPlan titlePlan

private def q1Rows : Relation [.integer, .integer, .integer] :=
  {(100, 10, 100), (200, 20, 200), (100, 30, 100)}

example : q1Plan testDB = q1Rows := by decide
example : q1Plan emptyDB = ∅ := by decide
example : (Plan.product castPlan titlePlan testDB).card = 8 := by decide

end Tests
