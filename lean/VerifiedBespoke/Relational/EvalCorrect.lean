import VerifiedBespoke.Relational.Eval

/-! # `Query.eval` is correct on conjunctive queries

    `Query.eval_eq_output`: on a conjunctive query, the select-project-join plan `q.eval`
    returns, on every database, the model-theoretic output `q.output`.

    The projection inside `q.eval` produces tuples of sorts `q.colSorts`, which `Query.eval`
    casts to `sorts q` (`Query.colSorts_eq`). Tuples are therefore compared through
    their untyped view `DBTuple.toList`, the list of their values. Both sides are shown to
    be the tuples `ρ(vars)` for the valuations `ρ` that send every atom to a fact:

    * `Query.mem_project_iff` for the plan, from the invariant of the left-to-right join
      (`Atom.joinAll_spec`, `Form.join_spec`);
    * `Query.mem_output_iff` for the semantics.
-/

/-- A value, with its sort. -/
abbrev Val := Σ s : DBSort, s.domain

/-- A valuation of the variables, as a function. -/
abbrev Valuation := (s : DBSort) → FV s → s.domain

/-- The value of an argument. -/
def Arg.val (ρ : Valuation) : Arg → Val
  | @Arg.var s x   => ⟨s, ρ s x⟩
  | @Arg.const s c => ⟨s, c⟩

theorem Arg.val_fst (ρ : Valuation) (a : Arg) : (a.val ρ).1 = a.sort := by
  cases a <;> rfl

/-- Reads a value at sort `s`. -/
def Val.get (s : DBSort) (v : Val) : s.domain :=
  if h : v.1 = s then h ▸ v.2 else default

theorem Val.mk_get {s : DBSort} {v : Val} (h : v.1 = s) : (⟨s, Val.get s v⟩ : Val) = v := by
  obtain ⟨s', x⟩ := v
  cases h
  simp [Val.get]

/-! ## Tuples as lists of values -/

namespace DBTuple

/-- The values of a tuple, left to right. -/
def toList : {ss : List DBSort} → DBTuple ss → List Val
  | [],          _ => []
  | [s],         v => [⟨s, v⟩]
  | s :: _ :: _, t => ⟨s, t.1⟩ :: toList t.2

theorem toList_map_fst : {ss : List DBSort} → (t : DBTuple ss) → (toList t).map Sigma.fst = ss
  | [],          _ => rfl
  | [_],         _ => rfl
  | _ :: _ :: _, t => by simp [toList, toList_map_fst t.2]

theorem toList_length {ss : List DBSort} (t : DBTuple ss) : (toList t).length = ss.length := by
  simpa using congrArg List.length (toList_map_fst t)

theorem toList_inj : {ss : List DBSort} → {t u : DBTuple ss} → toList t = toList u → t = u
  | [],          _, _, _ => rfl
  | [_],         _, _, h => by simpa [toList] using h
  | _ :: _ :: _, _, _, h => by
      simp only [toList, List.cons.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
      exact Prod.ext h.1 (toList_inj h.2)

theorem toList_append : {ss₁ ss₂ : List DBSort} → (t : DBTuple ss₁) → (u : DBTuple ss₂) →
    toList (append t u) = toList t ++ toList u
  | [],          _,      _, _ => rfl
  | [_],         [],     _, _ => rfl
  | [_],         _ :: _, _, _ => rfl
  | _ :: _ :: _, _,      t, u => by
      show _ :: toList (append t.2 u) = _
      rw [toList_append t.2 u]; rfl

/-- Every tuple of a concatenation is a concatenation. -/
theorem exists_append : {ss₁ ss₂ : List DBSort} → (w : DBTuple (ss₁ ++ ss₂)) →
    ∃ (l : DBTuple ss₁) (r : DBTuple ss₂), append l r = w
  | [],          _,      w => ⟨(), w, rfl⟩
  | [_],         [],     w => ⟨w, (), rfl⟩
  | [_],         _ :: _, w => ⟨w.1, w.2, rfl⟩
  | _ :: _ :: _, _,      w => by
      obtain ⟨l, r, h⟩ := exists_append w.2
      exact ⟨(w.1, l), r, Prod.ext rfl h⟩

/-- Every well-sorted list of values is a tuple. -/
theorem exists_toList : (vals : List Val) → ∃ t : DBTuple (vals.map Sigma.fst), toList t = vals
  | []                  => ⟨(), rfl⟩
  | [⟨_, v⟩]            => ⟨v, rfl⟩
  | ⟨_, v⟩ :: v' :: vals => by
      obtain ⟨t, h⟩ := exists_toList (v' :: vals)
      exact ⟨(v, t), by show _ :: toList t = _; rw [h]⟩

theorem toList_getElem? : {ss : List DBSort} → (t : DBTuple ss) → (i : Fin ss.length) →
    (toList t)[i.val]? = some ⟨ss.get i, t.get i⟩
  | [],          _, i        => i.elim0
  | [_],         _, ⟨0, _⟩   => rfl
  | _ :: _ :: _, _, ⟨0, _⟩   => rfl
  | _ :: _ :: _, t, ⟨n+1, h⟩ => by
      show (_ :: toList t.2)[n+1]? = _
      rw [List.getElem?_cons_succ]
      exact toList_getElem? t.2 ⟨n, Nat.lt_of_succ_lt_succ h⟩

theorem toList_project {ss : List DBSort} (t : DBTuple ss) : (cols : List (Fin ss.length)) →
    (toList (t.project cols)).map some = cols.map fun i => (toList t)[i.val]?
  | []             => rfl
  | [i]            => by
      show [some (⟨ss.get i, t.get i⟩ : Val)] = _
      simp [toList_getElem?]
  | i :: j :: cols => by
      show some (⟨ss.get i, t.get i⟩ : Val) :: (toList (t.project (j :: cols))).map some = _
      rw [toList_project t (j :: cols)]
      simp [toList_getElem?]

theorem mem_toList_iff : {ss : List DBSort} → (t : DBTuple ss) → (v : Val) →
    (v ∈ toList t ↔ v ∈ t.asSet)
  | [],          _, _ => by simp [toList, asSet]
  | [_],         _, _ => by simp [toList, asSet]
  | _ :: _ :: _, t, v => by simp [toList, asSet, mem_toList_iff t.2 v]

end DBTuple

open DBTuple (toList)

/-- Membership in a relation transported along an equality of sorts. -/
theorem Relation.mem_cast {ss ss' : List DBSort} (h : ss = ss') (R : Relation ss)
    (t : DBTuple ss') : t ∈ (h ▸ R : Relation ss') ↔ ∃ u ∈ R, toList u = toList t := by
  subst h
  constructor
  · exact fun ht => ⟨t, ht, rfl⟩
  · rintro ⟨u, hu, hut⟩
    exact DBTuple.toList_inj hut ▸ hu

theorem List.idxOf_le_of_getElem? {α : Type _} [DecidableEq α] {a : α} :
    ∀ {l : List α} {j : ℕ}, l[j]? = some a → l.idxOf a ≤ j
  | [],     _,   h => by simp at h
  | _ :: _, 0,   h => by simp at h; simp [h]
  | b :: l, j+1, h => by
      rw [List.getElem?_cons_succ] at h
      have := List.idxOf_le_of_getElem? h
      rw [List.idxOf_cons]
      cases b == a <;> simp; omega

theorem List.getElem?_map_idxOf {α β : Type _} [DecidableEq α] {f : α → β} {l : List α} {a : α}
    (h : a ∈ l) : (l.map f)[l.idxOf a]? = some (f a) := by
  have hlt := List.idxOf_lt_length_iff.mpr h
  simp [List.getElem?_eq_getElem hlt, List.getElem_idxOf]

/-! ## Join conditions -/

section Conds

variable {L R : List DBSort}

theorem DBSort.eqv_iff {s s' : DBSort} {x : s.domain} {y : s'.domain} :
    DBSort.eqv s s' x y ↔ (⟨s, x⟩ : Val) = ⟨s', y⟩ := by
  cases s <;> cases s' <;> simp [DBSort.eqv]

theorem DBSort.eqvOpt_iff {a b : Option Val} :
    DBSort.eqvOpt a b ↔ ∃ v, a = some v ∧ b = some v := by
  rcases a with _ | ⟨s, x⟩ <;> rcases b with _ | ⟨s', y⟩ <;>
    simp [DBSort.eqvOpt, DBSort.eqv_iff, eq_comm]

theorem ColRef.val?_left (l : DBTuple L) (r : DBTuple R) (i : ℕ) :
    (ColRef.left i).val? l r = (toList l)[i]? := by
  show (if h : i < L.length then some (⟨_, l.get ⟨i, h⟩⟩ : Val) else none) = _
  split
  next h => exact (DBTuple.toList_getElem? l ⟨i, h⟩).symm
  next h => exact (List.getElem?_eq_none (by rw [DBTuple.toList_length]; omega)).symm

theorem ColRef.val?_right (l : DBTuple L) (r : DBTuple R) (j : ℕ) :
    (ColRef.right j).val? l r = (toList r)[j]? := by
  show (if h : j < R.length then some (⟨_, r.get ⟨j, h⟩⟩ : Val) else none) = _
  split
  next h => exact (DBTuple.toList_getElem? r ⟨j, h⟩).symm
  next h => exact (List.getElem?_eq_none (by rw [DBTuple.toList_length]; omega)).symm

theorem JoinCond.holds_iff {c : JoinCond} {l : DBTuple L} {r : DBTuple R} :
    c.holds l r ↔ ∃ v, c.lhs.val? l r = some v ∧ c.rhs.val? l r = some v :=
  DBSort.eqvOpt_iff

theorem JoinCond.holdsAll_iff (cs : List JoinCond) (l : DBTuple L) (r : DBTuple R) :
    JoinCond.holdsAll cs l r ↔ ∀ c ∈ cs, c.holds l r := by
  induction cs with
  | nil => simp [JoinCond.holdsAll]
  | cons c cs ih =>
    cases cs with
    | nil => simp [JoinCond.holdsAll]
    | cons c' cs => simp only [JoinCond.holdsAll, ih, List.mem_cons, forall_eq_or_imp]

/-- Tuples that are the values of their arguments under one valuation satisfy the join
    conditions. -/
theorem Arg.atomConds_holdsAll {left args : List Arg} {ρ : Valuation}
    {l : DBTuple L} {r : DBTuple R}
    (hl : toList l = left.map (Arg.val ρ)) (hr : toList r = args.map (Arg.val ρ)) :
    JoinCond.holdsAll (Arg.atomConds left args) l r := by
  rw [JoinCond.holdsAll_iff]
  intro c hc
  simp only [Arg.atomConds, List.mem_flatMap] at hc
  obtain ⟨⟨a, j⟩, hj, hc⟩ := hc
  have hj' : args[j]? = some a := List.mem_zipIdx_iff_getElem?.mp hj
  have hrj : (toList r)[j]? = some (a.val ρ) := by simp [hr, hj']
  rw [JoinCond.holds_iff]
  refine ⟨a.val ρ, ?_, ?_⟩ <;> cases a with
  | const c' =>
    simp only [List.mem_singleton] at hc
    subst hc
    first
      | exact (ColRef.val?_right l r j).trans hrj
      | rfl
  | var x =>
    simp only at hc
    split_ifs at hc with h₁ h₂
    · simp only [List.mem_singleton] at hc
      subst hc
      first
        | exact (ColRef.val?_right l r j).trans hrj
        | (rw [ColRef.val?_left, hl]
           exact List.getElem?_map_idxOf (List.idxOf_lt_length_iff.mp h₁))
    · simp only [List.mem_singleton] at hc
      subst hc
      first
        | exact (ColRef.val?_right l r j).trans hrj
        | (rw [ColRef.val?_right, hr]
           exact List.getElem?_map_idxOf (List.mem_of_getElem? hj'))
    · simp at hc

/-- If the join conditions hold, the valuation of the left tuple extends to the right one. -/
theorem Arg.exists_val_of_holdsAll {left args : List Arg} {ρ : Valuation}
    {l : DBTuple L} {r : DBTuple R} (hsort : args.map Arg.sort = R)
    (hl : toList l = left.map (Arg.val ρ))
    (hc : JoinCond.holdsAll (Arg.atomConds left args) l r) :
    ∃ ρ' : Valuation, (∀ a ∈ left, a.val ρ' = a.val ρ) ∧ toList r = args.map (Arg.val ρ') := by
  rw [JoinCond.holdsAll_iff] at hc
  let ρ' : Valuation := fun s x =>
    if (@Arg.var s x) ∈ left then ρ s x
    else Val.get s ((toList r)[args.idxOf (@Arg.var s x)]?.getD ⟨s, default⟩)
  have hlen : (toList r).length = args.length := by
    rw [DBTuple.toList_length, ← hsort, List.length_map]
  have hleft : ∀ a ∈ left, a.val ρ' = a.val ρ := by
    intro a ha
    cases a with
    | const c => rfl
    | var x => simp [Arg.val, ρ', ha]
  refine ⟨ρ', hleft, ?_⟩
  apply List.ext_getElem (by simpa using hlen)
  intro j h₁ h₂
  have hj : j < args.length := by simpa using h₂
  rw [List.getElem_map]
  have hfst : ((toList r)[j]).1 = (args[j]).sort := by
    have := congrArg (·[j]?) ((DBTuple.toList_map_fst r).trans hsort.symm)
    simpa [h₁, hj] using this
  have hmem : ∀ c, c ∈ (match args[j] with
        | .const c => [(⟨.right j, .const c⟩ : JoinCond)]
        | .var _ =>
            if left.idxOf args[j] < left.length then [⟨.left (left.idxOf args[j]), .right j⟩]
            else if args.idxOf args[j] < j then [⟨.right (args.idxOf args[j]), .right j⟩]
            else []) → c.holds l r := by
    intro c hcm
    apply hc
    simp only [Arg.atomConds, List.mem_flatMap]
    exact ⟨(args[j], j), List.mem_zipIdx_iff_getElem?.mpr (by simp [hj]), hcm⟩
  have hjle : args.idxOf args[j] ≤ j := List.idxOf_le_of_getElem? (by simp [hj])
  generalize args[j] = a at hfst hmem hjle
  cases a with
  | const c =>
    obtain ⟨v, hv₁, hv₂⟩ := JoinCond.holds_iff.mp (hmem ⟨.right j, .const c⟩ (by simp))
    rw [ColRef.val?_right, List.getElem?_eq_getElem h₁] at hv₁
    simp only [ColRef.val?] at hv₂
    exact (Option.some.inj hv₁).trans (Option.some.inj hv₂).symm
  | @var s x =>
    by_cases hx : (@Arg.var s x) ∈ left
    · have hlt := List.idxOf_lt_length_iff.mpr hx
      obtain ⟨v, hv₁, hv₂⟩ := JoinCond.holds_iff.mp
        (hmem ⟨.left (left.idxOf (@Arg.var s x)), .right j⟩ (by simp [hlt]))
      rw [ColRef.val?_left, hl, List.getElem?_map_idxOf hx] at hv₁
      rw [ColRef.val?_right, List.getElem?_eq_getElem h₁] at hv₂
      rw [Option.some.inj hv₂, ← Option.some.inj hv₁]
      exact (hleft _ hx).symm
    · have hnlt : ¬ left.idxOf (@Arg.var s x) < left.length :=
        fun h => hx (List.idxOf_lt_length_iff.mp h)
      have heq : (toList r)[args.idxOf (@Arg.var s x)]? = some (toList r)[j] := by
        rcases Nat.lt_or_eq_of_le hjle with hlt | heq
        · obtain ⟨v, hv₁, hv₂⟩ := JoinCond.holds_iff.mp
            (hmem ⟨.right (args.idxOf (@Arg.var s x)), .right j⟩ (by simp [hnlt, hlt]))
          rw [ColRef.val?_right] at hv₁ hv₂
          rw [hv₁, ← hv₂, List.getElem?_eq_getElem h₁]
        · rw [heq, List.getElem?_eq_getElem h₁]
      show (toList r)[j] = ⟨s, ρ' s x⟩
      simp only [ρ', hx, if_false, heq, Option.getD_some]
      exact (Val.mk_get hfst).symm

end Conds

/-! ## The join -/

section Join

variable [S : Schema]

/-- The valuation sends the atom to a fact of the database. -/
def Atom.holds (D : Database) (ρ : Valuation) (a : Atom) : Prop :=
  ∃ t ∈ D.fact a.rel, toList t = a.terms.args.map (Arg.val ρ)

/-- `P` returns the tuples of values of `left`, under the valuations that send the atoms
    `done` to facts. -/
def Plan.Joins {L : List DBSort} (P : Plan L) (left : List Arg) (done : List Atom) : Prop :=
  ∀ (D : Database) (w : DBTuple L),
    w ∈ P D ↔ ∃ ρ : Valuation, toList w = left.map (Arg.val ρ) ∧ ∀ a ∈ done, a.holds D ρ

theorem Atom.holds_congr {D : Database} {ρ ρ' : Valuation} {a : Atom}
    (h : ∀ x ∈ a.terms.args, x.val ρ' = x.val ρ) : a.holds D ρ → a.holds D ρ' := by
  rintro ⟨t, ht, hρ⟩
  exact ⟨t, ht, hρ.trans (List.map_congr_left fun x hx => (h x hx).symm)⟩

/-- Joining one more atom preserves the invariant. -/
theorem Plan.Joins.step {L : List DBSort} {P : Plan L} {left : List Arg} {done : List Atom}
    (hP : P.Joins left done) (hsub : ∀ a ∈ done, ∀ x ∈ a.terms.args, x ∈ left) (a : Atom) :
    Plan.Joins
      (match Arg.atomConds left a.terms.args with
        | [] => Plan.product P (Plan.scan a.rel)
        | cs => Plan.join (JoinCond.holdsAll cs) P (Plan.scan a.rel))
      (left ++ a.terms.args) (done ++ [a]) := by
  intro D w
  have hmem : ∀ cs : List JoinCond, w ∈ (match cs with
        | [] => Plan.product P (Plan.scan a.rel)
        | cs => Plan.join (JoinCond.holdsAll cs) P (Plan.scan a.rel)) D ↔
      ∃ l ∈ P D, ∃ r ∈ D.fact a.rel, JoinCond.holdsAll cs l r ∧ DBTuple.append l r = w := by
    intro cs
    cases cs with
    | nil =>
      simp only [Plan.product, Plan.scan, Relation.product, Finset.mem_image, Finset.mem_product,
        Prod.exists, JoinCond.holdsAll, true_and]
      constructor
      · rintro ⟨l, r, ⟨hl, hr⟩, rfl⟩; exact ⟨l, hl, r, hr, rfl⟩
      · rintro ⟨l, hl, r, hr, rfl⟩; exact ⟨l, r, ⟨hl, hr⟩, rfl⟩
    | cons c cs =>
      simp only [Plan.join, Plan.scan, Relation.join, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨l, r, ⟨⟨hl, hr⟩, hc⟩, rfl⟩; exact ⟨l, hl, r, hr, hc, rfl⟩
      · rintro ⟨l, hl, r, hr, hc, rfl⟩; exact ⟨l, r, ⟨⟨hl, hr⟩, hc⟩, rfl⟩
  rw [hmem]
  constructor
  · rintro ⟨l, hl, r, hr, hc, rfl⟩
    obtain ⟨ρ, hlρ, hdone⟩ := (hP D l).mp hl
    obtain ⟨ρ', hleft, hrρ'⟩ := Arg.exists_val_of_holdsAll (TermL.args_sorts a.terms) hlρ hc
    refine ⟨ρ', ?_, ?_⟩
    · rw [DBTuple.toList_append, hlρ, hrρ', List.map_append]
      congr 1
      exact List.map_congr_left fun x hx => (hleft x hx).symm
    · intro a' ha'
      rcases List.mem_append.mp ha' with ha' | ha'
      · exact Atom.holds_congr (fun x hx => hleft x (hsub a' ha' x hx)) (hdone a' ha')
      · rw [List.mem_singleton.mp ha']
        exact ⟨r, hr, hrρ'⟩
  · rintro ⟨ρ, hw, hall⟩
    obtain ⟨l, r, rfl⟩ := DBTuple.exists_append w
    obtain ⟨t, ht, htρ⟩ := hall a (by simp)
    rw [DBTuple.toList_append, List.map_append] at hw
    obtain ⟨hlρ, hrρ⟩ := List.append_inj' hw (by
      rw [DBTuple.toList_length, List.length_map]
      simpa using (congrArg List.length (TermL.args_sorts a.terms)).symm)
    have hrt : r = t := DBTuple.toList_inj (hrρ.trans htρ.symm)
    refine ⟨l, (hP D l).mpr ⟨ρ, hlρ, fun a' ha' => hall a' (by simp [ha'])⟩, r, hrt ▸ ht,
      Arg.atomConds_holdsAll hlρ hrρ, rfl⟩

theorem Atom.joinAll_spec : ∀ (rest : List Atom) {L : List DBSort} (P : Plan L) (left : List Arg)
    (done : List Atom), P.Joins left done → (∀ a ∈ done, ∀ x ∈ a.terms.args, x ∈ left) →
    (Atom.joinAll P left rest).2.Joins (left ++ rest.flatMap (·.terms.args)) (done ++ rest)
  | [],        _, P, left, done, hP, _    => by simpa [Atom.joinAll] using hP
  | a :: rest, _, P, left, done, hP, hsub => by
      have := Atom.joinAll_spec rest _ (left ++ a.terms.args) (done ++ [a]) (hP.step hsub a)
        (by
          intro a' ha' x hx
          rcases List.mem_append.mp ha' with ha' | ha'
          · exact List.mem_append_left _ (hsub a' ha' x hx)
          · rw [List.mem_singleton.mp ha'] at hx
            exact List.mem_append_right _ hx)
      have e₁ : left ++ (a :: rest).flatMap (·.terms.args)
          = (left ++ a.terms.args) ++ rest.flatMap (·.terms.args) := by simp
      have e₂ : done ++ a :: rest = (done ++ [a]) ++ rest := by simp
      rw [e₁, e₂]
      exact this

/-- The join of the atoms of `φ` returns the tuples of values of `φ.args`, under the
    valuations that send every atom to a fact. -/
theorem Form.join_spec (φ : Form) : φ.join.2.Joins φ.args φ.atoms := by
  unfold Form.join Form.args
  generalize φ.atoms = atoms
  cases atoms with
  | nil =>
    intro D w
    exact ⟨fun _ => ⟨fun _ _ => default, rfl, by simp⟩, fun _ => Finset.mem_singleton.mpr rfl⟩
  | cons a rest =>
    have hfirst : Plan.Joins
        (match Arg.atomConds [] a.terms.args with
          | []      => Plan.scan a.rel
          | c :: cs => Plan.select (JoinCond.holdsAllRight (c :: cs)) (Plan.scan a.rel))
        a.terms.args [a] := by
      intro D w
      have hmem : ∀ cs : List JoinCond, w ∈ (match cs with
            | []      => Plan.scan a.rel
            | c :: cs => Plan.select (JoinCond.holdsAllRight (c :: cs)) (Plan.scan a.rel)) D ↔
          w ∈ D.fact a.rel ∧ JoinCond.holdsAll (L := []) cs () w := by
        intro cs
        cases cs with
        | nil => simp [Plan.scan, JoinCond.holdsAll]
        | cons c cs => simp [Plan.select, Plan.scan, Relation.select, JoinCond.holdsAllRight]
      rw [hmem]
      constructor
      · rintro ⟨hw, hc⟩
        obtain ⟨ρ', -, hρ'⟩ := Arg.exists_val_of_holdsAll (L := []) (l := ()) (left := [])
          (ρ := fun _ _ => default) (TermL.args_sorts a.terms) rfl hc
        exact ⟨ρ', hρ', by simpa using ⟨w, hw, hρ'⟩⟩
      · rintro ⟨ρ, hw, hall⟩
        obtain ⟨t, ht, htρ⟩ := hall a (by simp)
        have hwt : w = t := DBTuple.toList_inj (hw.trans htρ.symm)
        exact ⟨hwt ▸ ht, Arg.atomConds_holdsAll (L := []) (l := ()) (left := []) rfl hw⟩
    exact Atom.joinAll_spec rest _ a.terms.args [a] hfirst (by simp)

end Join

/-! ## The plan of a query -/

section Eval

variable [S : Schema]

/-- The columns `q.cols` are the positions of the output variables in `q.form.args`. -/
theorem Query.cols_val (q : Query) :
    q.cols.map Fin.val = q.vars.map fun v => q.form.args.idxOf (Arg.var v.2) := by
  have key : ∀ vars : List (Σ s, FV s), (∀ v ∈ vars, Arg.var v.2 ∈ q.form.args) →
      (vars.filterMap fun v =>
        if h : q.form.args.idxOf (.var v.2) < q.joinSorts.length then
          some (⟨_, h⟩ : Fin q.joinSorts.length) else none).map Fin.val
        = vars.map fun v => q.form.args.idxOf (Arg.var v.2) := by
    intro vars
    induction vars with
    | nil => intro _; rfl
    | cons v vars ih =>
      intro hv
      have hmem := hv v (by simp)
      have hlt : q.form.args.idxOf (.var v.2) < q.joinSorts.length := by
        show _ < q.form.join.1.length
        rw [← Form.args_sorts, List.length_map]; exact List.idxOf_lt_length_of_mem hmem
      rw [List.filterMap_cons, dif_pos hlt, List.map_cons, List.map_cons,
        ih fun w hw => hv w (by simp [hw])]
  exact key q.vars fun v hv => Form.var_mem_args (q.vars_bound (by simpa using hv))

/-- The plan returns the values of the output variables, under the valuations that send
    every atom to a fact. -/
theorem Query.mem_project_iff (q : Query) (D : Database) (u : DBTuple q.colSorts) :
    u ∈ Plan.project q.cols q.joinPlan D ↔ ∃ ρ : Valuation, (∀ a ∈ q.form.atoms, a.holds D ρ) ∧
      toList u = q.vars.map fun v => (⟨v.1, ρ v.1 v.2⟩ : Val) := by
  have hproj : ∀ (w : DBTuple q.joinSorts) (ρ : Valuation),
      toList w = q.form.args.map (Arg.val ρ) →
      toList (w.project q.cols) = q.vars.map fun v => (⟨v.1, ρ v.1 v.2⟩ : Val) := by
    intro w ρ hw
    apply List.map_injective_iff.mpr (Option.some_injective _)
    have e : q.cols.map (fun i => (toList w)[i.val]?)
        = (q.cols.map Fin.val).map (fun i => (toList w)[i]?) := by rw [List.map_map]; rfl
    rw [DBTuple.toList_project, e, q.cols_val, hw, List.map_map, List.map_map]
    apply List.map_congr_left
    intro v hv
    have := Form.var_mem_args (q.vars_bound (by simpa using hv))
    simp only [Function.comp_apply]
    rw [List.getElem?_map_idxOf this]
    rfl
  simp only [Plan.project, Relation.project, Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨ρ, hwρ, hall⟩ := (q.form.join_spec D w).mp hw
    exact ⟨ρ, hall, hproj w ρ hwρ⟩
  · rintro ⟨ρ, hall, hu⟩
    have hs : (q.form.args.map (Arg.val ρ)).map Sigma.fst = q.joinSorts := by
      rw [List.map_map]
      exact (List.map_congr_left fun a _ => Arg.val_fst ρ a).trans (Form.args_sorts q.form)
    have hex := DBTuple.exists_toList (q.form.args.map (Arg.val ρ))
    rw [hs] at hex
    obtain ⟨w, hw⟩ := hex
    exact ⟨w, (q.form.join_spec D w).mpr ⟨ρ, hw, hall⟩,
      DBTuple.toList_inj ((hproj w ρ hw).trans hu.symm)⟩

end Eval

/-! ## The semantics of a conjunctive query -/

section Semantics

variable [S : Schema]

/-- The valuation of an assignment. -/
def Assignment.toValuation (η : Assignment) : Valuation := fun _ x => η.eval x

omit S in
theorem Assignment.toList_evalT (η : Assignment) {ss : List DBSort} (ts : TermL ss) :
    toList (η.evalT ts) = ts.args.map (Arg.val η.toValuation) := by
  induction ts with
  | nil => rfl
  | const c => rfl
  | fvar x => rfl
  | cons t ts iht ihts =>
    show _ :: toList (η.evalT ts) = _
    rw [ihts, TermL.args, List.map_append, ← iht]
    rfl

omit S in
theorem Assignment.toList_evalVars (η : Assignment) : (vars : List (Σ s, FV s)) →
    toList (η.evalVars vars) = vars.map fun v => (⟨v.1, η.eval v.2⟩ : Val)
  | []                         => rfl
  | [⟨_, _⟩]                   => rfl
  | ⟨_, _⟩ :: ⟨s, x⟩ :: vars => by
      show _ :: toList (η.evalVars (⟨s, x⟩ :: vars)) = _
      rw [Assignment.toList_evalVars η (⟨s, x⟩ :: vars)]
      rfl

/-- The assignment defined on `vars` by a valuation. -/
def Assignment.ofValuation (ρ : Valuation) : List (Σ s, FV s) → Assignment
  | []           => ∅
  | ⟨s, x⟩ :: vs => Finmap.insert ⟨s, x⟩ (ρ s x) (Assignment.ofValuation ρ vs)

omit S in
theorem Assignment.lookup_ofValuation (ρ : Valuation) (vars : List (Σ s, FV s))
    (v : Σ s, FV s) :
    (Assignment.ofValuation ρ vars).lookup v = if v ∈ vars then some (ρ v.1 v.2) else none := by
  induction vars with
  | nil => simp [Assignment.ofValuation]
  | cons w vars ih =>
    obtain ⟨s, x⟩ := w
    by_cases hv : v = ⟨s, x⟩
    · subst hv; simp [Assignment.ofValuation, Finmap.lookup_insert]
    · rw [Assignment.ofValuation, Finmap.lookup_insert_of_ne _ hv, ih]
      simp [hv]

omit S in
theorem Assignment.eval_ofValuation {ρ : Valuation} {vars : List (Σ s, FV s)} {s : DBSort}
    {x : FV s} (h : (⟨s, x⟩ : Σ s, FV s) ∈ vars) :
    (Assignment.ofValuation ρ vars).eval x = ρ s x := by
  simp [Assignment.eval, Assignment.lookup_ofValuation, h]

omit S in
theorem Assignment.domain_ofValuation (ρ : Valuation) (vars : List (Σ s, FV s)) :
    (Assignment.ofValuation ρ vars).domain = vars.toFinset := by
  ext v
  rw [Assignment.domain, Finmap.mem_keys, Finmap.mem_iff, List.mem_toFinset]
  rw [Assignment.lookup_ofValuation]
  by_cases hv : v ∈ vars <;> simp [hv]

omit S in
theorem TermL.mem_fv_of_mem_args {s : DBSort} {x : FV s} {ss : List DBSort} :
    (ts : TermL ss) → Arg.var x ∈ ts.args → (⟨s, x⟩ : Σ s, FV s) ∈ ts.fv
  | .nil,       h => by simp [TermL.args] at h
  | .const _,   h => by simp [TermL.args] at h
  | .fvar y,    h => by
      simp only [TermL.args, List.mem_singleton, Arg.var.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [TermL.fv]
  | .cons t ts, h => by
      simp only [TermL.args, List.mem_append] at h
      simp only [TermL.fv, Finset.mem_union]
      exact h.imp (mem_fv_of_mem_args t) (mem_fv_of_mem_args ts)

theorem Form.mem_atomVars_iff {φ : Form} {v : Σ s, FV s} :
    v ∈ φ.atomVars ↔ ∃ a ∈ φ.atoms, v ∈ a.terms.fv := by
  unfold Form.atomVars
  generalize φ.atoms = atoms
  induction atoms with
  | nil => simp
  | cons a rest ih => simp [ih]

theorem Form.atoms_and (φ ψ : Form) : (Form.and φ ψ).atoms = φ.atoms ++ ψ.atoms := by
  simp [Form.atoms]

/-- The variables of a conjunctive formula are those of its atoms. -/
theorem Form.mem_fv_iff {v : Σ s, FV s} : (φ : Form) → φ.isConjunctive →
    (v ∈ φ.fv ↔ ∃ a ∈ φ.atoms, v ∈ a.terms.fv) := by
  intro φ
  fun_induction Form.isConjunctive φ with
  | case1 R ts => simp [Form.fv, Form.atoms]
  | case2 φ ψ ihφ ihψ =>
    rintro ⟨hφ, hψ⟩
    change v ∈ (Form.and φ ψ).fv ↔ ∃ a ∈ (Form.and φ ψ).atoms, _
    rw [Form.atoms_and]
    simp [Form.fv, ihφ hφ, ihψ hψ, or_and_right, exists_or]
  | case3 => exact False.elim

/-- A conjunctive formula holds when all its atoms are facts. -/
theorem Form.sat'_iff {D : Database} {η : Assignment} {dom : Finset ((s : DBSort) × s.domain)} :
    (φ : Form) → φ.isConjunctive →
    (φ.sat' D η dom ↔ ∀ a ∈ φ.atoms, η.evalT a.terms ∈ D.fact a.rel) := by
  intro φ
  fun_induction Form.isConjunctive φ with
  | case1 R ts => simp [Form.sat', Form.atoms]
  | case2 φ ψ ihφ ihψ =>
    rintro ⟨hφ, hψ⟩
    change Form.sat' D η dom (Form.and φ ψ) ↔ ∀ a ∈ (Form.and φ ψ).atoms, _
    rw [satConj, Form.atoms_and, ihφ hφ, ihψ hψ]
    simp [or_imp, forall_and]
  | case3 => exact False.elim

/-- The output of a conjunctive query: the values of the output variables, under the
    valuations that send every atom to a fact. -/
theorem Query.mem_output_iff (q : Query) (hq : q.form.isConjunctive) (D : Database)
    (tup : DBTuple (sorts q)) :
    tup ∈ q.output D ↔ ∃ ρ : Valuation, (∀ a ∈ q.form.atoms, a.holds D ρ) ∧
      toList tup = q.vars.map fun v => (⟨v.1, ρ v.1 v.2⟩ : Val) := by
  simp only [Query.output, Set.mem_toFinset, Query.resultSet, Set.mem_setOf_eq,
    DBTuple.satQuery, Form.sat, Form.sat'_iff q.form hq]
  constructor
  · rintro ⟨η, hsat, rfl⟩
    exact ⟨η.eta.toValuation,
      fun a ha => ⟨_, hsat a ha, Assignment.toList_evalT η.eta a.terms⟩,
      Assignment.toList_evalVars η.eta q.vars⟩
  · rintro ⟨ρ, hall, htup⟩
    let η := Assignment.ofValuation ρ q.form.fvList
    have heval : ∀ {s : DBSort} {x : FV s}, (⟨s, x⟩ : Σ s, FV s) ∈ q.form.fv → η.eval x = ρ s x :=
      fun h => Assignment.eval_ofValuation (by simpa [← Form.fvListFinset] using h)
    have hfv : ∀ {a : Atom}, a ∈ q.form.atoms → ∀ {s : DBSort} {x : FV s},
        Arg.var x ∈ a.terms.args → (⟨s, x⟩ : Σ s, FV s) ∈ q.form.fv :=
      fun ha _ _ hx => (Form.mem_fv_iff q.form hq).mpr ⟨_, ha, TermL.mem_fv_of_mem_args _ hx⟩
    have hargs : ∀ a ∈ q.form.atoms, ∀ x ∈ a.terms.args, x.val η.toValuation = x.val ρ := by
      intro a ha x hx
      cases x with
      | const c => rfl
      | var x => simp [Arg.val, Assignment.toValuation, heval (hfv ha hx)]
    refine ⟨⟨η, ?_, ?_⟩, ?_, ?_⟩
    · rw [Assignment.domain_ofValuation, Form.fvListFinset]
    · rintro ⟨s, x⟩ hx
      obtain ⟨a, ha, hxa⟩ := (Form.mem_fv_iff q.form hq).mp hx
      obtain ⟨t, ht, htρ⟩ := hall a ha
      have : (⟨s, η.eval x⟩ : Val) ∈ toList t := by
        rw [htρ, heval hx]
        exact List.mem_map.mpr ⟨_, TermL.var_mem_args a.terms hxa, rfl⟩
      exact Finset.mem_union_right _
        (Database.asSet_subset_domain ht ((DBTuple.mem_toList_iff t _).mp this))
    · intro a ha
      obtain ⟨t, ht, htρ⟩ := hall a ha
      have : η.evalT a.terms = t := DBTuple.toList_inj <| by
        rw [Assignment.toList_evalT, htρ]
        exact List.map_congr_left (hargs a ha)
      exact this ▸ ht
    · apply DBTuple.toList_inj
      rw [Assignment.toList_evalVars, htup]
      apply List.map_congr_left
      rintro ⟨s, x⟩ hv
      have : (⟨s, x⟩ : Σ s, FV s) ∈ q.form.fv := by
        obtain ⟨a, ha, hxa⟩ := Form.mem_atomVars_iff.mp (q.vars_bound (by simpa using hv))
        exact (Form.mem_fv_iff q.form hq).mpr ⟨a, ha, hxa⟩
      simp [heval this]

end Semantics

/-! ## Correctness -/

section Correct

variable [S : Schema]

/-- On a conjunctive query, the plan `q.eval` returns the output of the query. -/
theorem Query.eval_eq_output (q : Query) (hq : q.form.isConjunctive) (D : Database) :
    q.eval D = q.output D := by
  have hcast : ∀ {ss ss' : List DBSort} (e : ss = ss') (P : Plan ss),
      (e ▸ P : Plan ss') D = (e ▸ P D : Relation ss') := by
    rintro ss _ rfl P; rfl
  unfold Query.eval
  rw [hcast]
  ext tup
  rw [Relation.mem_cast, Query.mem_output_iff q hq]
  constructor
  · rintro ⟨u, hu, hut⟩
    obtain ⟨ρ, hall, huρ⟩ := (q.mem_project_iff D u).mp hu
    exact ⟨ρ, hall, hut ▸ huρ⟩
  · rintro ⟨ρ, hall, htup⟩
    obtain ⟨u, hu⟩ : ∃ u : DBTuple q.colSorts, toList u = toList tup := by
      rw [q.colSorts_eq]; exact ⟨tup, rfl⟩
    exact ⟨u, (q.mem_project_iff D u).mpr ⟨ρ, hall, hu.trans htup⟩, hu⟩

/-- The same statement, as an equality of plans. -/
theorem Query.eval_eq_output' (q : Query) (hq : q.form.isConjunctive) : q.eval = q.output :=
  funext (q.eval_eq_output hq)

end Correct
