import VerifiedBespoke.Joblight.HashJoin.Q1.FullRow.Generated

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_hash_join_q1.hash_join.table

namespace JoblightHashJoinQ1

set_option maxHeartbeats 2000000

abbrev KeyRow := I32 × I32

/-- A finite chain of actual nodes in the extracted entry vector. -/
inductive Chain (entries : List Entry) : Option Usize → List Entry → Prop where
  | nil : Chain entries none []
  | cons (index : Usize) (entry : Entry) (rest : List Entry)
      (get : entries[index.val]? = some entry)
      (tail : Chain entries entry.next rest) :
      Chain entries (some index) (entry :: rest)

 theorem Chain.bound {es : List Entry} {cursor : Option Usize} {xs : List Entry}
    (h : Chain es cursor xs) : ∀ i, cursor = some i → i.val < es.length := by
  cases h with
  | nil => simp
  | cons index entry rest get tail =>
    intro i hi
    cases hi
    exact (List.getElem?_eq_some_iff.mp get).1

 theorem Chain.append {es : List Entry} {cursor : Option Usize} {xs : List Entry}
    (h : Chain es cursor xs) (extra : List Entry) : Chain (es ++ extra) cursor xs := by
  induction h with
  | nil => exact .nil
  | cons index entry rest get tail ih =>
    apply Chain.cons index entry rest _ ih
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).1]
    exact get

/-- The exact deterministic hash operation, shared by insertion and probing. -/
def hashKey (count : Usize) (key : I32) : Result Usize :=
  (UScalar.cast .Usize (IScalar.hcast .U32 key)) % count

 theorem bucket_eq (t : ChainTable) (key : I32) :
    ChainTable.bucket t key = hashKey t.buckets.len key := by rfl

 theorem hashKey_spec (count : Usize) (key : I32) (h : 0 < count.val) :
    hashKey count key ⦃ b => b.val < count.val ⦄ := by
  unfold hashKey
  step
  scalar_tac

/-- Each queried bucket has a finite concrete chain, bounded by the input length,
and its equal-key nodes represent exactly the corresponding build rows. -/
def TableRep (t : ChainTable) (rows : List KeyRow) : Prop :=
  0 < t.buckets.val.length ∧ t.entries.val.length = rows.length ∧
  ∀ key, ∃ b cursor xs,
    hashKey t.buckets.len key = ok b ∧
    t.buckets.val[b.val]? = some cursor ∧
    Chain t.entries.val cursor xs ∧ xs.length ≤ rows.length ∧
    ∀ value, (∃ e ∈ xs, e.key = key ∧ e.value = value) ↔ (key, value) ∈ rows

@[step]
theorem head_spec (t : ChainTable) (rows : List KeyRow) (h : TableRep t rows)
    (key : I32) :
    ChainTable.head t key ⦃ cursor => ∃ xs,
      Chain t.entries.val cursor xs ∧ xs.length ≤ rows.length ∧
      ∀ value, (∃ e ∈ xs, e.key = key ∧ e.value = value) ↔ (key, value) ∈ rows ⦄ := by
  obtain ⟨b, cursor, xs, hb, hget, hc, hlen, hmem⟩ := h.2.2 key
  unfold ChainTable.head
  rw [bucket_eq, hb, bind_tc_ok]
  have hi : Vec.index (core.slice.index.SliceIndexUsizeSlice (Option Usize))
      t.buckets b = ok cursor := by
    simp [Vec.index_usize, hget]
  rw [hi]
  exact ⟨xs, hc, hlen, hmem⟩

@[step]
theorem entry_spec (t : ChainTable) (index : Usize) (e : Entry)
    (h : t.entries.val[index.val]? = some e) :
    ChainTable.entry t index ⦃ r => r = e ⦄ := by
  simp [ChainTable.entry, Vec.index_slice_index, Vec.index_usize, h]

@[step]
theorem new_loop_spec (count : Usize) :
    ChainTable.new_loop { start := 0#usize, «end» := count } (Vec.new _) ⦃ buckets =>
      buckets.val = List.replicate count.val none ⦄ := by
  unfold ChainTable.new_loop
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, buckets⟩ => iter.end = count ∧ iter.start ≤ count ∧
      buckets.val = List.replicate iter.start.val none)
    (measure := fun (iter, _) => count.val - iter.start.val)
  · rintro ⟨iter, buckets⟩ ⟨hend, hstart, hvals⟩
    dsimp only
    unfold ChainTable.new_loop.body
    step
    split
    · simp only [WP.spec_ok]
      have he : iter.start = count := by grind
      simpa [he] using hvals
    next i =>
      simp at o_post1
      have hcap : buckets.val.length < Usize.max := by
        simp only [hvals, List.length_replicate]
        scalar_tac
      step as ⟨buckets1, hbuckets1⟩
      refine ⟨by grind, by grind, ?_, by grind⟩
      rw [hbuckets1, hvals, o_post1.2.2]
      exact List.replicate_succ'.symm
  · simp

@[step]
theorem new_spec (count : Usize) :
    ChainTable.new count ⦃ t => TableRep t [] ⦄ := by
  unfold ChainTable.new
  split <;> step as ⟨buckets, hbuckets⟩
  all_goals
    refine ⟨?_, by simp, ?_⟩
    · simp only [hbuckets, List.length_replicate]
      scalar_tac
    · intro key
      have hpos : 0 < buckets.len.val := by
        simp only [Vec.len, hbuckets, List.length_replicate]
        scalar_tac
      obtain ⟨b, hb, hbound⟩ := WP.spec_imp_exists (hashKey_spec buckets.len key hpos)
      refine ⟨b, none, [], hb, ?_, Chain.nil, by simp, by simp⟩
      change b.val < buckets.val.length at hbound
      rw [hbuckets, List.length_replicate] at hbound
      simp only [hbuckets, List.getElem?_replicate, if_pos hbound]

@[step]
theorem insert_spec (t : ChainTable) (rows : List KeyRow) (h : TableRep t rows)
    (key value : I32) (hcap : rows.length < Usize.max) :
    ChainTable.insert t key value ⦃ t1 => TableRep t1 ((key, value) :: rows) ⦄ := by
  obtain ⟨b, cursor, xs, hb, hget, hc, hlen, hmem⟩ := h.2.2 key
  have hbnd : b.val < t.buckets.val.length := (List.getElem?_eq_some_iff.mp hget).1
  have hecap : t.entries.val.length < Usize.max := by
    rw [h.2.1]
    exact hcap
  unfold ChainTable.insert
  rw [bucket_eq, hb, bind_tc_ok]
  step as ⟨next, hnext⟩
  have hn : next = cursor := by grind
  subst next
  step as ⟨entries1, he⟩
  step as ⟨old, back, hold, hback⟩
  rw [hback]
  refine ⟨?_, ?_, ?_⟩
  · simpa using h.1
  · simp [he, h.2.1]
  · intro k
    obtain ⟨bq, cq, ys, hq, hgq, hcy, hly, hmy⟩ := h.2.2 k
    have hhash : hashKey (t.buckets.set b (some t.entries.len)).len k = ok bq := by
      simpa using hq
    by_cases heq : bq = b
    · subst bq
      have hcursor : cq = cursor := by grind
      subst cq
      refine ⟨b, some t.entries.len, { key, value, next := cursor } :: ys,
        hhash, ?_, ?_, ?_, ?_⟩
      · exact List.getElem?_set_self hbnd
      · apply Chain.cons
        · simp [he, hn]
        · rw [he]
          exact hcy.append _
      · simp only [List.length_cons]
        omega
      · intro v
        simp only [List.mem_cons, exists_eq_or_imp]
        change (key = k ∧ value = v ∨ ∃ e ∈ ys, e.key = k ∧ e.value = v) ↔ _
        rw [hmy]
        simp only [Prod.mk.injEq]
        tauto
    · refine ⟨bq, cq, ys, hhash, ?_, ?_, by simp only [List.length_cons]; omega, ?_⟩
      · change (t.buckets.val.set b.val (some t.entries.len))[bq.val]? = some cq
        rw [List.getElem?_set_ne (by intro he; apply heq; scalar_tac)]
        exact hgq
      · rw [he]
        exact hcy.append _
      · intro v
        rw [hmy]
        simp only [List.mem_cons, Prod.mk.injEq]
        have hk : k ≠ key := by
          intro hk
          subst k
          have : bq = b := by grind
          contradiction
        simp [hk]

@[step]
theorem build_spec (rows : Vec KeyRow) :
    build rows ⦃ t => TableRep t rows.val ⦄ := by
  unfold build
  step as ⟨initial, hinitial⟩
  unfold build_loop
  apply loop.spec_decr_nat
    (inv := fun ⟨t, remaining⟩ => remaining.val ≤ rows.val.length ∧
      TableRep t (rows.val.drop remaining.val))
    (measure := fun (_, remaining) => remaining.val)
  · rintro ⟨t, remaining⟩ ⟨hrem, hrep⟩
    dsimp only
    unfold build_loop.body
    split
    next hpos =>
      step as ⟨remaining1, hremaining1⟩
      step as ⟨k, v, hrow⟩
      let row : KeyRow := (k, v)
      have hget : rows.val[remaining1.val]? = some row := by grind
      have hdrop : rows.val.drop remaining1.val =
          row :: rows.val.drop remaining.val := by
        rw [List.drop_eq_getElem_cons (by scalar_tac : remaining1.val < rows.val.length)]
        have heq : remaining1.val + 1 = remaining.val := by scalar_tac
        rw [heq]
        congr 1
        exact (List.getElem?_eq_some_iff.mp hget).2
      have hcapacity : (rows.val.drop remaining.val).length < Usize.max := by
        have := rows.property
        simp only [List.length_drop]
        scalar_tac
      step with insert_spec t _ hrep row.1 row.2 hcapacity as ⟨t1, ht1⟩
      refine ⟨?_, ?_, ?_⟩
      · scalar_tac
      · rw [hdrop]
        exact ht1
      · scalar_tac
    next hzero =>
      have heq : remaining.val = 0 := by scalar_tac
      simpa [heq] using hrep
  · constructor
    · simp
    · simpa using hinitial

end JoblightHashJoinQ1
