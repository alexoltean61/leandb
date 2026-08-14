import VerifiedBespoke.Joblight.HashJoin.Q1.FullRow.Auxs.Table
import VerifiedBespoke.Joblight.HashJoin.Q1.FullRow.Auxs.Collect

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_hash_join_q1.hash_join joblight_hash_join_q1.schema

namespace JoblightHashJoinQ1

set_option maxHeartbeats 2000000

/-- A finite concrete chain can be traversed safely and completely. The induction
is on its representation proof, so no hash-distribution assumption is needed. -/
theorem chain_fold_spec {β : Type} (t : table.ChainTable)
    (member : Vec β → Prop) (witness : table.Entry → Prop) (cost : Nat)
    {visit : table.Entry → Vec β → Result (ControlFlow (Option Usize × Vec β) (Vec β))}
    (body : Option Usize × Vec β → Result (ControlFlow (Option Usize × Vec β) (Vec β)))
    (hbody : ∀ cursor acc, body (cursor, acc) = match cursor with
      | none => ok (done acc)
      | some i => do
        let e ← table.ChainTable.entry t i
        visit e acc)
    (hvisit : ∀ e acc, acc.val.length + cost ≤ Usize.max → visit e acc ⦃ r =>
      ∃ acc1, r = cont (e.next, acc1) ∧ acc1.val.length ≤ acc.val.length + cost ∧
        (member acc1 ↔ member acc ∨ witness e) ⦄)
    (cursor : Option Usize) (xs : List table.Entry) (hchain : Chain t.entries.val cursor xs)
    (acc : Vec β) (hcap : acc.val.length + xs.length * cost ≤ Usize.max) :
    loop body (cursor, acc) ⦃ res =>
      res.val.length ≤ acc.val.length + xs.length * cost ∧
      (member res ↔ member acc ∨ ∃ e ∈ xs, witness e) ⦄ := by
  induction hchain generalizing acc with
  | nil =>
    rw [loop, hbody]
    simp
  | cons index e rest hget htail ih =>
    have hcap1 : acc.val.length + cost ≤ Usize.max := by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hcap
      omega
    obtain ⟨out, hout, acc1, hout1, hlen1, hmem1⟩ :=
      WP.spec_imp_exists (hvisit e acc hcap1)
    subst out
    have hindex : table.ChainTable.entry t index = ok e := by
      simp [table.ChainTable.entry, Vec.index_usize, hget]
    rw [loop, hbody]
    simp only [hindex, bind_tc_ok, hout]
    change loop body (e.next, acc1) ⦃ _ ⦄
    have hcaprest : acc1.val.length + rest.length * cost ≤ Usize.max := by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hcap
      omega
    apply WP.spec_mono (ih acc1 hcaprest)
    rintro res ⟨hlen, hmem⟩
    constructor
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · rw [hmem, hmem1]
      simp only [List.mem_cons, exists_eq_or_imp]
      tauto

/-- Column order of Q1 is independent of which relation is probed. -/
def emitted (side : q1.ProbeSide) (p l r : I32) : RowMcTMiIdx :=
  match side with
  | .Companies => ⟨p, l, r⟩
  | .Titles => ⟨l, p, r⟩
  | .InfoIdx => ⟨l, r, p⟩

 theorem abs_emitted (side : q1.ProbeSide) (p l r : I32) :
    (↟(emitted side p l r) : DBTuple (sorts q1_fol)) =
      match side with
      | .Companies => (p.val, l.val, r.val)
      | .Titles => (l.val, p.val, r.val)
      | .InfoIdx => (l.val, r.val, p.val) := by
  cases side <;> rfl

/-- The inner chain emits exactly its equal-key right-hand witnesses. -/
theorem right_spec (right : table.ChainTable) (cursor : Option Usize)
    (xs : List table.Entry) (hc : Chain right.entries.val cursor xs)
    (side : q1.ProbeSide) (key p l : I32) (acc : Vec RowMcTMiIdx)
    (tuple : DBTuple (sorts q1_fol))
    (hcap : acc.val.length + xs.length ≤ Usize.max) :
    q1.probe_loop0_loop0_loop0 cursor right side acc key p l ⦃ res =>
      res.val.length ≤ acc.val.length + xs.length ∧
      (tuple ∈ ↟res ↔ tuple ∈ ↟acc ∨
        ∃ e ∈ xs, e.key = key ∧ ↟(emitted side p l e.value) = tuple) ⦄ := by
  have h := chain_fold_spec
    (visit := fun e res => if e.key = key then do
      let res1 ← Vec.push res (emitted side p l e.value)
      ok (cont (e.next, res1))
      else ok (cont (e.next, res))) right (fun res => tuple ∈ ↟res)
    (fun e => e.key = key ∧ ↟(emitted side p l e.value) = tuple) 1
    (fun (cur, res) => q1.probe_loop0_loop0_loop0.body right side key p l cur res)
    (by intro cur res; cases side <;> rfl) (by
      intro e res hsize
      split
      next heq =>
        step as ⟨res1, hres1⟩
        refine ⟨res1, rfl, ?_, ?_⟩
        · simp [hres1]
        · simp [recordAbsAppend hres1, heq, or_comm, eq_comm]
      next heq =>
        exact ⟨res, rfl, by omega, by simp [heq]⟩)
    cursor xs hc acc (by simpa using hcap)
  simpa only [q1.probe_loop0_loop0_loop0, Nat.mul_one] using h

theorem chain_witness_iff (xs : List table.Entry) (rows : List KeyRow) (key : I32)
    (h : ∀ value, (∃ e ∈ xs, e.key = key ∧ e.value = value) ↔ (key, value) ∈ rows)
    (P : I32 → Prop) :
    (∃ e ∈ xs, e.key = key ∧ P e.value) ↔ ∃ value, (key, value) ∈ rows ∧ P value := by
  constructor
  · rintro ⟨e, he, hk, hp⟩
    exact ⟨e.value, (h _).mp ⟨e, he, hk, rfl⟩, hp⟩
  · rintro ⟨value, hv, hp⟩
    obtain ⟨e, he, hk, hev⟩ := (h value).mpr hv
    exact ⟨e, he, hk, hev ▸ hp⟩

/-- The left chain enumerates all matching pairs with the right build input. -/
theorem left_spec (left right : table.ChainTable) (rightRows : List KeyRow)
    (hr : TableRep right rightRows) (cursor : Option Usize) (xs : List table.Entry)
    (hc : Chain left.entries.val cursor xs) (side : q1.ProbeSide) (key p : I32)
    (acc : Vec RowMcTMiIdx) (tuple : DBTuple (sorts q1_fol))
    (hcap : acc.val.length + xs.length * rightRows.length ≤ Usize.max) :
    q1.probe_loop0_loop0 cursor left right side acc key p ⦃ res =>
      res.val.length ≤ acc.val.length + xs.length * rightRows.length ∧
      (tuple ∈ ↟res ↔ tuple ∈ ↟acc ∨ ∃ e ∈ xs, e.key = key ∧
        ∃ value, (key, value) ∈ rightRows ∧ ↟(emitted side p e.value value) = tuple) ⦄ := by
  have h := chain_fold_spec left (fun res => tuple ∈ ↟res)
    (fun e => e.key = key ∧ ∃ value, (key, value) ∈ rightRows ∧
      ↟(emitted side p e.value value) = tuple) rightRows.length
    (fun (cur, res) => q1.probe_loop0_loop0.body left right side key p cur res)
    (by intros; rfl) (by
      intro e res hsize
      split
      next heq =>
        obtain ⟨cur, hcur, ys, hcy, hly, hmy⟩ :=
          WP.spec_imp_exists (head_spec right rightRows hr key)
        rw [hcur, bind_tc_ok]
        step with right_spec right cur ys hcy side key p e.value res tuple
          (by omega) as ⟨res1, hlen1, hmem1⟩
        refine ⟨res1, rfl, by omega, ?_⟩
        rw [hmem1, chain_witness_iff ys rightRows key hmy
          (fun value => ↟(emitted side p e.value value) = tuple)]
        simp [heq]
      next heq =>
        exact ⟨res, rfl, by omega, by simp [heq]⟩)
    cursor xs hc acc hcap
  exact h

/-- A witness in the projected inputs, with the selected physical column layout. -/
def JoinWitness (side : q1.ProbeSide) (probes leftRows rightRows : List KeyRow)
    (tuple : DBTuple (sorts q1_fol)) : Prop :=
  ∃ row ∈ probes, ∃ l, (row.1, l) ∈ leftRows ∧
    ∃ r, (row.1, r) ∈ rightRows ∧ ↟(emitted side row.2 l r) = tuple

@[step]
theorem probe_spec (rows : Vec KeyRow) (left right : table.ChainTable)
    (leftRows rightRows : List KeyRow) (hl : TableRep left leftRows)
    (hr : TableRep right rightRows) (side : q1.ProbeSide)
    (tuple : DBTuple (sorts q1_fol))
    (hsize : rows.val.length * leftRows.length * rightRows.length ≤ Usize.max) :
    q1.probe rows left right side ⦃ res =>
      tuple ∈ ↟res ↔ JoinWitness side rows.val leftRows rightRows tuple ⦄ := by
  let witness := fun row : KeyRow => ∃ l, (row.1, l) ∈ leftRows ∧
    ∃ r, (row.1, r) ∈ rightRows ∧ ↟(emitted side row.2 l r) = tuple
  have hloop := Verif.forEach_spec
    (visit := fun iter row res => do
      let cur ← table.ChainTable.head left row.1
      let res1 ← q1.probe_loop0_loop0 cur left right side res row.1 row.2
      ok (cont (iter, res1))) rows (Vec.new RowMcTMiIdx)
    (leftRows.length * rightRows.length)
    (fun res => tuple ∈ ↟res) (JoinWitness side rows.val leftRows rightRows tuple)
    witness (q1.probe_loop0.body rows left right side)
    (by intros; rfl) (by simpa [Nat.mul_assoc] using hsize)
    (by simp [RecordAbs.relAbs]) (by
      intro iter row hrow res hcap hs
      rcases row with ⟨key, p⟩
      obtain ⟨cur, hcur, xs, hcx, hlx, hmx⟩ :=
        WP.spec_imp_exists (head_spec left leftRows hl key)
      rw [hcur, bind_tc_ok]
      have hmul := Nat.mul_le_mul_right rightRows.length hlx
      step with left_spec left right rightRows hr cur xs hcx side key p res tuple
        (by omega) as ⟨res1, hlen1, hmem1⟩
      have hiff : tuple ∈ ↟res1 ↔ tuple ∈ ↟res ∨ witness (key, p) := by
        rw [hmem1, chain_witness_iff xs leftRows key hmx
          (fun l => ∃ r, (key, r) ∈ rightRows ∧ ↟(emitted side p l r) = tuple)]
      refine ⟨res1, rfl, by omega, ?_, ?_, ?_⟩
      · intro h
        rcases hiff.mp h with hold | hnew
        · exact hs hold
        · exact ⟨(key, p), hrow, hnew⟩
      · exact fun h => hiff.mpr (Or.inl h)
      · exact fun h => hiff.mpr (Or.inr h))
  unfold q1.probe q1.probe_loop0
  apply WP.spec_mono hloop
  rintro res ⟨_, hs, _, hall⟩
  refine ⟨hs, ?_⟩
  rintro ⟨row, hrow, hw⟩
  exact hall row hrow hw

end JoblightHashJoinQ1
