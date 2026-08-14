import VerifiedBespoke.Relational.Basic

/-! # Typed column access, concatenation and joins

    * `DBTuple.get`: read column `i` of a tuple, at the type of that column;
    * `DBTuple.append`: concatenation of tuples;
    * `Relation.select`, `Relation.project`, `Relation.product`, `Relation.join`: selection,
      projection, cartesian product and (theta-)join.
-/

namespace DBTuple

/-- Column `i` (0-based) of a tuple. The result has the type of that column's sort. -/
def get : {ss : List DBSort} → DBTuple ss → (i : Fin ss.length) → (ss.get i).domain
  | [_],          v,   ⟨0, _⟩   => v
  | _ :: _ :: _,  tup, ⟨0, _⟩   => tup.1
  | _ :: _ :: _,  tup, ⟨n+1, h⟩ => get tup.2 ⟨n, Nat.lt_of_succ_lt_succ h⟩

/-- Concatenation of two tuples. -/
def append : {ss₁ ss₂ : List DBSort} → DBTuple ss₁ → DBTuple ss₂ → DBTuple (ss₁ ++ ss₂)
  | [],            _,      _, u => u
  | [_],           [],     t, _ => t
  | [_],           _ :: _, t, u => (t, u)
  | _ :: _ :: _,   _,      t, u => (t.1, append t.2 u)

/-- The first `ss₁.length` columns of a concatenated tuple. -/
def takeLeft : {ss₁ ss₂ : List DBSort} → DBTuple (ss₁ ++ ss₂) → DBTuple ss₁
  | [],            _,      _ => ()
  | [_],           [],     w => w
  | [_],           _ :: _, w => w.1
  | _ :: _ :: _,   _,      w => (w.1, takeLeft w.2)

/-- The remaining columns of a concatenated tuple. -/
def takeRight : {ss₁ ss₂ : List DBSort} → DBTuple (ss₁ ++ ss₂) → DBTuple ss₂
  | [],            _,      w => w
  | [_],           [],     _ => ()
  | [_],           _ :: _, w => w.2
  | _ :: _ :: _,   _,      w => takeRight w.2

/-- The tuple made of the columns `cols` of `t`, in that order.
    Columns may be repeated or reordered. -/
def project {ss : List DBSort} (t : DBTuple ss) :
    (cols : List (Fin ss.length)) → DBTuple (cols.map ss.get)
  | []             => ()
  | [i]            => t.get i
  | i :: j :: cols => ⟨t.get i, project t <| j :: cols⟩

end DBTuple

namespace Relation

variable {ss₁ ss₂ : List DBSort}

/-- Selection `σ_p`: the tuples of `R` satisfying `p`.
    For instance, `select (fun t => t.get 0 = t.get 3) R`. -/
def select {ss : List DBSort} (p : DBTuple ss → Prop) [DecidablePred p] (R : Relation ss) :
    Relation ss :=
  R.filter p

/-- Projection `π_cols`: keeps the columns `cols` of every tuple of `R`, in that order.
    For instance, `project [5, 1, 5] R`. Tuples that become equal are merged. -/
def project {ss : List DBSort} (cols : List (Fin ss.length)) (R : Relation ss) :
    Relation (cols.map ss.get) :=
  R.image fun t => t.project cols

/-- Cartesian product: all concatenations of a tuple of `R` with a tuple of `S`. -/
def product (R : Relation ss₁) (S : Relation ss₂) : Relation (ss₁ ++ ss₂) :=
  (R ×ˢ S).image fun p => DBTuple.append p.1 p.2

/-- Theta-join: concatenations of the pairs of tuples related by `p`.
    For instance, `join (fun ci t => ci.get 2 = t.get 0) castInfo title`. -/
def join (p : DBTuple ss₁ → DBTuple ss₂ → Prop) [∀ t u, Decidable (p t u)]
    (R : Relation ss₁) (S : Relation ss₂) : Relation (ss₁ ++ ss₂) :=
  ((R ×ˢ S).filter fun q => p q.1 q.2).image fun q => DBTuple.append q.1 q.2

end Relation

section Tests

private def castRows : Relation [.integer, .integer, .integer] :=
  {(1, 10, 100), (2, 20, 200), (3, 30, 100), (4, 40, 999)}   -- id, person_id, movie_id
private def titles : Relation [.integer, .string] :=
  {(100, "Alien"), (200, "Brazil")}                           -- id, title

private def row : DBTuple [.integer, .string, .integer] := (1, "a", 3)

example : row.get 0 = (1 : ℤ) := by decide
example : row.get 1 = "a" := by decide
example : row.get 2 = (3 : ℤ) := by decide
example : row.get 0 ≠ row.get 2 := by decide
example : DBTuple.append row row = (1, "a", 3, 1, "a", 3) := by decide
example : DBTuple.append (ss₂ := []) row () = row := by decide
example : DBTuple.takeRight (ss₁ := [.integer]) row = ("a", 3) := by decide

-- `castRows ⋈ titles` on `movie_id = id`; the unmatched cast row is dropped.
private def joined : Relation [.integer, .integer, .integer, .integer, .string] :=
  {(1, 10, 100, 100, "Alien"), (2, 20, 200, 200, "Brazil"), (3, 30, 100, 100, "Alien")}

example : Relation.join (fun c t => c.get 2 = t.get 0) castRows titles = joined := by decide

example : (Relation.product castRows titles).card = 8 := by decide

private def selected : Relation [.integer, .integer, .integer] := {(1, 10, 100), (3, 30, 100)}

-- Comparing a column with a literal needs the types of the tuple and of the literal spelled out.
example :
    Relation.select (fun c : DBTuple [.integer, .integer, .integer] => c.get 2 = (100 : ℤ)) castRows
      = selected := by decide
example : Relation.select (fun c => c.get 0 = c.get 1) castRows = ∅ := by decide

example : row.project [2, 0] = ((3, 1) : ℤ × ℤ) := by decide
example : row.project [1] = "a" := by decide
example : row.project [1, 1, 0] = (("a", "a", 1) : String × String × ℤ) := by decide

private def projected : Relation [.integer, .integer] := {(100, 10), (200, 20), (100, 30), (999, 40)}
private def movieIds : Relation [.integer] := {100, 200, 999}

example : Relation.project [2, 1] castRows = projected := by decide
-- Two cast rows share `movie_id = 100`; set semantics merges them.
example : Relation.project [2] castRows = movieIds := by decide

-- Q1's shape: join, then project (title.id, cast.person_id, title.id).
private def q1Shape : Relation [.integer, .integer, .integer] :=
  {(100, 10, 100), (200, 20, 200), (100, 30, 100)}

-- The join's sort list is `_ ++ _`; numeric column indices need it written out as a literal.
private def joinedRows : Relation [.integer, .integer, .integer, .integer, .string] :=
  Relation.join (fun c t => c.get 2 = t.get 0) castRows titles

example : Relation.project [3, 1, 3] joinedRows = q1Shape := by decide

example : Relation.select (fun c => c.get 5 = c.get 2) castRows = castRows := by decide

end Tests


/-! Numerals as column indices. `Fin 0` is empty, so a numeral can only denote an index into
    a list that is known to be non-empty; the instances below establish that for the shapes
    of sort lists that plans produce (literals, `++` from joins, `map` from projections). -/

instance {a : α} {l : List α} : NeZero (a :: l).length :=
  ⟨Nat.succ_ne_zero _⟩

instance {l₁ l₂ : List α} [NeZero l₁.length] : NeZero (l₁ ++ l₂).length :=
  ⟨by have := NeZero.ne l₁.length; simp only [List.length_append]; omega⟩

instance (priority := low) {l₁ l₂ : List α} [NeZero l₂.length] : NeZero (l₁ ++ l₂).length :=
  ⟨by have := NeZero.ne l₂.length; simp only [List.length_append]; omega⟩

instance {f : α → β} {l : List α} [NeZero l.length] : NeZero (l.map f).length :=
  ⟨by simpa using NeZero.ne l.length⟩
