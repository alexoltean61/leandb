import VerifiedBespoke.Relational.Plan
import VerifiedBespoke.Relational.FOLSemantics
import VerifiedBespoke.Relational.FOLNotation

/-! # Evaluating conjunctive queries to plans

    `Query.eval` turns a conjunctive query into a select-project-join plan, of the shape one
    would write by hand:

    1. the relational atoms `R(t₁, …, tₙ)` are scanned and joined left to right
       (`Plan.join`); the condition of each join says that the columns of the new atom
       agree with what is already bound: shared variables, constants and repeated
       variables;
    2. the result is projected (`Plan.project`) on the columns of the output variables.

    For instance, the query
    `{{ (m, ci.person_id, m) | Cast(ci.id, ci.person_id, m) ∧ Title(m, t.title) }}`
    evaluates to
    `Plan.project [2, 1, 2] (Plan.join (fun ci t => ci.get 2 = t.get 0) cast title)`,
    by unfolding definitions (see `q1Plan_eq_eval`).

    Queries are assumed to be conjunctive (`Form.isConjunctive`): built from relational
    atoms and `∧` only. Everything else in the formula is ignored, so on other queries
    `Query.eval` need not agree with `Query.output`. Queries with equalities are first
    translated to conjunctive ones, see `Query.toConjunctive?`.

    Note: comparisons (`Form.lt`, written `<` and `>`) are not conjunctive, and there is no
    translation for them. `Query.eval` ignores them, so `Query.eval_eq_output` does not
    apply to a query with a comparison.
-/

section Defs

variable [S : Schema]

/-! ## Arguments and column references -/

/-- An argument of an atom: a variable or a constant. -/
inductive Arg where
  | var   {s : DBSort} (x : FV s)
  | const {s : DBSort} (c : s.domain)
deriving DecidableEq

/-- The arguments of a list of terms, left to right. -/
def TermL.args : TermL ss → List Arg
  | .nil       => []
  | .const c   => [.const c]
  | .fvar x    => [.var x]
  | .cons t ts => t.args ++ ts.args

/-- The arguments of all relational atoms: the columns of the join of the atoms. -/
def Form.args (φ : Form) : List Arg :=
  φ.atoms.flatMap (·.terms.args)

/-- A value available when joining a relation (the "left" one) with a new atom (the
    "right" one): a column of either, or a constant. -/
inductive ColRef where
  | left  (i : ℕ)
  | right (j : ℕ)
  | const {s : DBSort} (c : s.domain)

/-- A join condition: two references that must hold the same value. -/
structure JoinCond where
  lhs : ColRef
  rhs : ColRef

/-- Equality of two values, which holds only if they have the same sort. -/
def DBSort.eqv : (s s' : DBSort) → s.domain → s'.domain → Prop
  | .integer, .integer, x, y => x = y
  | .string,  .string,  x, y => x = y
  | _,        _,        _, _ => False

instance DBSort.instDecidableEqv :
    (s s' : DBSort) → (x : s.domain) → (y : s'.domain) → Decidable (DBSort.eqv s s' x y)
  | .integer, .integer, x, y => DBSort.instDecidableEqDomain .integer x y
  | .string,  .string,  x, y => DBSort.instDecidableEqDomain .string x y
  | .integer, .string,  _, _ => isFalse id
  | .string,  .integer, _, _ => isFalse id

/-- `DBSort.eqv` on optional values; a missing value equals nothing. -/
def DBSort.eqvOpt : Option (Σ s : DBSort, s.domain) → Option (Σ s : DBSort, s.domain) → Prop
  | some ⟨s, x⟩, some ⟨s', y⟩ => DBSort.eqv s s' x y
  | _,           _            => False

instance DBSort.instDecidableEqvOpt :
    (a b : Option (Σ s : DBSort, s.domain)) → Decidable (DBSort.eqvOpt a b)
  | some ⟨s, x⟩, some ⟨s', y⟩ => DBSort.instDecidableEqv s s' x y
  | none,        _            => isFalse id
  | some _,      none         => isFalse id

variable {L R : List DBSort}

/-- The value a reference denotes, given a tuple of each side. -/
def ColRef.val? (l : DBTuple L) (r : DBTuple R) : ColRef → Option (Σ s : DBSort, s.domain)
  | .left i  => if h : i < L.length then some ⟨_, l.get ⟨i, h⟩⟩ else none
  | .right j => if h : j < R.length then some ⟨_, r.get ⟨j, h⟩⟩ else none
  | .const c => some ⟨_, c⟩

/-- The pair of tuples `(l, r)` satisfies the condition. -/
def JoinCond.holds (c : JoinCond) (l : DBTuple L) (r : DBTuple R) : Prop :=
  DBSort.eqvOpt (c.lhs.val? l r) (c.rhs.val? l r)

instance {c : JoinCond} {l : DBTuple L} {r : DBTuple R} : Decidable (c.holds l r) :=
  DBSort.instDecidableEqvOpt _ _

/-- The pair of tuples `(l, r)` satisfies all the conditions. -/
def JoinCond.holdsAll : List JoinCond → DBTuple L → DBTuple R → Prop
  | [],      _, _ => True
  | [c],     l, r => c.holds l r
  | c :: cs, l, r => c.holds l r ∧ JoinCond.holdsAll cs l r

instance JoinCond.instDecidableHoldsAll :
    (cs : List JoinCond) → (l : DBTuple L) → (r : DBTuple R) →
      Decidable (JoinCond.holdsAll cs l r)
  | [],            _, _ => isTrue True.intro
  | [c],           l, r => (inferInstance : Decidable (c.holds l r))
  | _ :: c' :: cs, l, r =>
      have := JoinCond.instDecidableHoldsAll (c' :: cs) l r
      inferInstanceAs (Decidable (_ ∧ _))

/-- The tuple `r` alone satisfies all the conditions (which may not refer to the left). -/
def JoinCond.holdsAllRight (cs : List JoinCond) (r : DBTuple R) : Prop :=
  JoinCond.holdsAll (L := []) cs () r

instance {cs : List JoinCond} : DecidablePred (JoinCond.holdsAllRight (R := R) cs) :=
  fun r => JoinCond.instDecidableHoldsAll (L := []) cs () r

/-! ## Join conditions of an atom -/

/-- What the arguments of a new atom impose: a variable bound on the left, or earlier in the
    atom, must agree with its first occurrence, and a constant must match. -/
def Arg.atomConds (left args : List Arg) : List JoinCond :=
  args.zipIdx.flatMap fun (a, j) =>
    match a with
    | .const c => [⟨.right j, .const c⟩]
    | .var _ =>
        if left.idxOf a < left.length then [⟨.left (left.idxOf a), .right j⟩]
        else if args.idxOf a < j then [⟨.right (args.idxOf a), .right j⟩]
        else []

/-! ## The plan -/

/-- Joins the plan `P`, whose columns are the arguments `left`, with the remaining atoms. -/
def Atom.joinAll :
    {L : List DBSort} → Plan L → List Arg → List Atom → (Σ ss : List DBSort, Plan ss)
  | L, P, _,    []        => ⟨L, P⟩
  | _, P, left, a :: rest =>
      Atom.joinAll
        (match Arg.atomConds left a.terms.args with
          | [] => Plan.product P (Plan.scan a.rel)
          | cs => Plan.join (JoinCond.holdsAll cs) P (Plan.scan a.rel))
        (left ++ a.terms.args) rest

/-- The join of the relational atoms of `φ`. Its columns are `φ.args`. -/
def Form.join (φ : Form) : Σ ss : List DBSort, Plan ss :=
  match φ.atoms with
  | []        => ⟨[], fun _ => {()}⟩
  | a :: rest =>
      Atom.joinAll
        (match Arg.atomConds [] a.terms.args with
          | []      => Plan.scan a.rel
          | c :: cs => Plan.select (JoinCond.holdsAllRight (c :: cs)) (Plan.scan a.rel))
        a.terms.args rest

/-- The sorts of the columns of `q.form.join`. -/
abbrev Query.joinSorts (q : Query) : List DBSort := q.form.join.1

/-- The plan of `q.form.join`. -/
abbrev Query.joinPlan (q : Query) : Plan q.joinSorts := q.form.join.2

/-- The columns of `q.form.join` holding the output variables. -/
def Query.cols (q : Query) : List (Fin q.joinSorts.length) :=
  q.vars.filterMap fun v =>
    if h : q.form.args.idxOf (.var v.2) < q.joinSorts.length then some ⟨_, h⟩ else none

/-- The sorts of the columns `q.cols`. -/
abbrev Query.colSorts (q : Query) : List DBSort :=
  q.cols.map q.joinSorts.get

/-! ## The projected columns have the sorts of the output variables -/

/-- The sort of an argument. -/
def Arg.sort : Arg → DBSort
  | @Arg.var s _   => s
  | @Arg.const s _ => s

omit S in
theorem TermL.args_sorts : (ts : TermL ss) → ts.args.map Arg.sort = ss
  | .nil       => rfl
  | .const _   => rfl
  | .fvar _    => rfl
  | .cons t ts => by simp [TermL.args, TermL.args_sorts t, TermL.args_sorts ts]

omit S in
theorem TermL.var_mem_args {v : Σ s, FV s} :
    (ts : TermL ss) → v ∈ ts.fv → Arg.var v.2 ∈ ts.args
  | .nil,       h => by simp [TermL.fv] at h
  | .const _,   h => by simp [TermL.fv] at h
  | .fvar x,    h => by simp [TermL.fv] at h; subst h; simp [TermL.args]
  | .cons t ts, h => by
      simp only [TermL.fv, Finset.mem_union] at h
      simp only [TermL.args, List.mem_append]
      exact h.imp (var_mem_args t) (var_mem_args ts)

theorem Form.var_mem_args {φ : Form} {v : Σ s, FV s} (h : v ∈ φ.atomVars) :
    Arg.var v.2 ∈ φ.args := by
  unfold Form.atomVars at h; unfold Form.args
  generalize φ.atoms = atoms at h ⊢
  induction atoms with
  | nil => simp at h
  | cons a rest ih =>
    simp only [List.foldr_cons, Finset.mem_union] at h
    simp only [List.flatMap_cons, List.mem_append]
    exact h.imp (TermL.var_mem_args _) ih

theorem Atom.joinAll_fst : ∀ (atoms : List Atom) {L : List DBSort} (P : Plan L) (left : List Arg),
    (Atom.joinAll P left atoms).1 = L ++ atoms.flatMap (S.sorts ·.rel)
  | [],        _, _, _ => by simp [Atom.joinAll]
  | a :: rest, _, _, _ => by simp [Atom.joinAll, Atom.joinAll_fst rest]

/-- The columns of `φ.join` have the sorts of `φ.args`. -/
theorem Form.args_sorts (φ : Form) : φ.args.map Arg.sort = φ.join.1 := by
  have : φ.join.1 = φ.atoms.flatMap (S.sorts ·.rel) := by
    unfold Form.join; split <;> simp [*, Atom.joinAll_fst]
  simp [this, Form.args, List.map_flatMap, TermL.args_sorts]

/-- Projecting `q.form.join` on `q.cols` gives a relation of the sorts of `q`. -/
theorem Query.colSorts_eq (q : Query) : q.colSorts = sorts q := by
  have key : ∀ vars : List (Σ s, FV s), (∀ v ∈ vars, Arg.var v.2 ∈ q.form.args) →
      (vars.filterMap fun v =>
        if h : q.form.args.idxOf (.var v.2) < q.joinSorts.length then
          some (⟨_, h⟩ : Fin q.joinSorts.length) else none).map q.joinSorts.get
        = sorts vars := by
    intro vars
    induction vars with
    | nil => intro _; rfl
    | cons v vars ih =>
      intro hv
      have hmem := hv v (by simp)
      have hlt : q.form.args.idxOf (.var v.2) < q.joinSorts.length := by
        show _ < q.form.join.1.length
        rw [← Form.args_sorts, List.length_map]; exact List.idxOf_lt_length_of_mem hmem
      have hget : q.joinSorts[q.form.args.idxOf (.var v.2)] = v.1 := by
        rw [List.getElem_of_eq (Form.args_sorts q.form).symm hlt, List.getElem_map,
          List.getElem_idxOf]
        rfl
      rw [List.filterMap_cons, dif_pos hlt]
      simp only [List.map_cons, List.get_eq_getElem, hget]
      rw [ih fun w hw => hv w (by simp [hw])]
      rfl
  exact key q.vars fun v hv => Form.var_mem_args (q.vars_bound (by simpa using hv))

/-! ## The plan of a query -/

/-- The select-project-join plan of a conjunctive query. The projection has sorts
    `q.colSorts`, which are the sorts of `q` by `Query.colSorts_eq`. -/
def Query.eval (q : Query) : Plan (sorts q) :=
  q.colSorts_eq ▸ Plan.project q.cols q.joinPlan

end Defs

section Tests

private inductive EvalTestRel where
  | edge
  | node
deriving DecidableEq, Fintype

private local instance : Schema where
  Rel := EvalTestRel
  attrs
    | .edge => [⟨"src", .integer⟩, ⟨"dst", .integer⟩]
    | .node => [⟨"id", .integer⟩, ⟨"label", .string⟩]

private abbrev Edge : EvalTestRel := .edge
private abbrev Node : EvalTestRel := .node

private def evalDB : Database where
  fact
    | EvalTestRel.edge => {(1, 2), (2, 3), (3, 3)}
    | EvalTestRel.node => {(1, "a"), (2, "b"), (3, "c")}

/-! Each query is checked against its expected rows, and against the model-theoretic
    semantics `Query.output`. -/

/-- Join on a shared variable. -/
private def qPath : Query := {{ (x, z) | Edge(x, y) ∧ Edge(y, z) }}
#guard qPath.eval evalDB = ({(1, 3), (2, 3), (3, 3)} : Relation [.integer, .integer])
#guard qPath.eval evalDB = qPath.output evalDB

/-- A constant in an atom. -/
private def qInto3 : Query := {{ (x) | Edge(x, 3) }}
#guard qInto3.eval evalDB = ({2, 3} : Relation [.integer])
#guard qInto3.eval evalDB = qInto3.output evalDB

/-- A repeated variable in an atom. -/
private def qLoop : Query := {{ (x) | Edge(x, x) }}
#guard qLoop.eval evalDB = ({3} : Relation [.integer])
#guard qLoop.eval evalDB = qLoop.output evalDB

/-- Three atoms, two sorts. -/
private def qLabels : Query :=
  {{ (n: string, m: string) | Edge(x, y) ∧ Node(x, n) ∧ Node(y, m) }}
#guard qLabels.eval evalDB = ({("a", "b"), ("b", "c"), ("c", "c")} : Relation [.string, .string])
#guard qLabels.eval evalDB = qLabels.output evalDB

/-- A repeated output variable, as in Q1. -/
private def qTwice : Query := {{ (y, x, y) | Edge(x, y) }}
#guard qTwice.eval evalDB = ({(2, 1, 2), (3, 2, 3), (3, 3, 3)} : Relation [.integer, .integer, .integer])
#guard qTwice.eval evalDB = qTwice.output evalDB

end Tests

section Q1

/-! # A hand-written plan agrees with the evaluator

    For a Q1-shaped query over a two-table schema, the hand-written plan "join `cast` and
    `title` on `movie_id = id`, then project columns `[2, 1, 2]`" is the same plan as
    `Query.eval` of the query: they return the same relation on every database.
-/

private inductive EvalQ1Rel where
  | cast
  | title
deriving DecidableEq, Fintype

private local instance : Schema where
  Rel := EvalQ1Rel
  attrs
    | .cast  => [⟨"id", .integer⟩, ⟨"person_id", .integer⟩, ⟨"movie_id", .integer⟩]
    | .title => [⟨"id", .integer⟩, ⟨"title", .string⟩]

private abbrev QCast : EvalQ1Rel := .cast
private abbrev QTitle : EvalQ1Rel := .title

/-- `SELECT ci.movie_id, ci.person_id, ci.movie_id FROM cast ci, title t
    WHERE ci.movie_id = t.id`,
    as a hand-written plan. -/
private def q1Plan : Plan [.integer, .integer, .integer] :=
  Plan.project [2, 1, 2] <|
    Plan.join (fun ci t => ci.get 2 = t.get 0)
      (Plan.scan EvalQ1Rel.cast)
      (Plan.scan EvalQ1Rel.title)

/-- The same query, in first-order syntax: the join is expressed by the shared variable. -/
private def q1Query : Query :=
  {{ (ci.movie_id, ci.person_id, ci.movie_id) |
      QCast(ci.id, ci.person_id, ci.movie_id) ∧ QTitle(ci.movie_id, t.title) }}

/-- The hand-written plan is the evaluation of the query, by unfolding definitions. -/
private theorem q1Plan_eq_eval : q1Plan = q1Query.eval := rfl

/- The proof is `rfl`, so it adds no axiom of its own: the three standard axioms below are
   those of the plans themselves (`Finset` operations), as the second command shows. -/
#print axioms q1Plan_eq_eval
#print axioms q1Plan

end Q1
