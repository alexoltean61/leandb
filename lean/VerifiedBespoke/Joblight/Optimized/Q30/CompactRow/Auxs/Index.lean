import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.HashModel

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_optimized_compact_q30.optimized
open index (KeyIndex)
open core.slice.index (SliceIndexUsizeSlice)

namespace JoblightCompactRowQ30_optimized

/- Direct addressing and sparse chaining follow the same Rust index routines as Q24. -/

set_option maxHeartbeats 2000000

@[step]
theorem filled_spec (len value : Usize) :
    index.filled len value ⦃ v => v.val = List.replicate len.val value ⦄ := by
  unfold index.filled index.filled_loop
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, v⟩ => iter.end = len ∧ iter.start ≤ len ∧
      v.val = List.replicate iter.start.val value)
    (measure := fun (iter, _) => len.val - iter.start.val)
  · rintro ⟨iter, v⟩ ⟨hend, hstart, hvals⟩
    dsimp only
    unfold index.filled_loop.body
    step
    split
    · simp only [WP.spec_ok]
      have he : iter.start = len := by grind
      simpa [he] using hvals
    next i =>
      simp at o_post1
      have hcap : v.val.length < Usize.max := by
        simp only [hvals, List.length_replicate]
        scalar_tac
      step as ⟨v1, hv1⟩
      refine ⟨by grind, by grind, ?_, by grind⟩
      rw [hv1, hvals, o_post1.2.2]
      exact List.replicate_succ'.symm
  · simp

/-- If direct addressing is selected, its allocation covers every input key. -/
@[step]
theorem index_dense_size_loop_spec (rows : Vec KeyRow) :
    index.dense_size_loop { start := 0#usize, «end» := rows.len } rows true 0#i32
      ⦃ result => 0 ≤ result.2.val ∧ result.2.val < 4194304 ∧
        (result.1 = true → ∀ row ∈ rows.val,
          0 ≤ row.1.val ∧ row.1.val ≤ result.2.val) ⦄ := by
  unfold index.dense_size_loop
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, suitable, largest⟩ =>
      iter.end = rows.len ∧ iter.start ≤ iter.end ∧
      0 ≤ largest.val ∧ largest.val < 4194304 ∧
      (suitable = true → ∀ j key value, j < iter.start.val →
        rows.val[j]? = some (key, value) → 0 ≤ key.val ∧ key.val ≤ largest.val))
    (measure := fun (iter, _, _) => iter.end.val - iter.start.val)
  · rintro ⟨iter, suitable, largest⟩ ⟨hend, hstart, hlo, hhi, hall⟩
    dsimp only
    unfold index.dense_size_loop.body
    step
    split
    · simp only [WP.spec_ok]
      refine ⟨hlo, hhi, ?_⟩
      intro hs row hr
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hr
      rcases row with ⟨key, value⟩
      exact hall hs j key value (by grind) hj
    next i =>
      simp at o_post1
      step as ⟨key, value, hget0⟩
      have hget : rows.val[iter.start.val]? = some (key, value) := by grind
      have hpres (new : I32) (hn : largest.val ≤ new.val)
          (hk : 0 ≤ key.val ∧ key.val ≤ new.val) :
          ∀ j key1 value1, j < iter1.start.val → rows.val[j]? = some (key1, value1) →
            suitable = true → 0 ≤ key1.val ∧ key1.val ≤ new.val := by
        intro j key1 value1 hj hg hs
        by_cases hjold : j < iter.start.val
        · obtain ⟨ha, hb⟩ := hall hs j key1 value1 hjold hg
          exact ⟨ha, le_trans hb hn⟩
        · have heq : j = iter.start.val := by grind
          have heqkey : key1 = key := by grind
          subst key1
          exact hk
      split
      · simp only [WP.spec_ok]
        exact ⟨by grind, by grind, hlo, hhi, by simp, by grind⟩
      · split
        · simp only [WP.spec_ok]
          exact ⟨by grind, by grind, hlo, hhi, by simp, by grind⟩
        · split
          · simp only [WP.spec_ok]
            refine ⟨by grind, by grind, ?_, ?_, ?_, by grind⟩
            · scalar_tac
            · simp only [index.DENSE_LIMIT] at *
              scalar_tac
            · intro hs j key1 value1 hj hg
              exact hpres key (by scalar_tac) (by constructor <;> scalar_tac)
                j key1 value1 hj hg hs
          · simp only [WP.spec_ok]
            refine ⟨by grind, by grind, hlo, hhi, ?_, by grind⟩
            intro hs j key1 value1 hj hg
            exact hpres largest (by omega) (by constructor <;> scalar_tac)
              j key1 value1 hj hg hs
  · simp

@[step]
theorem index_dense_size_spec (rows : Vec KeyRow) :
    index.dense_size rows ⦃ size => size = 0#usize ∨
      (0 < size.val ∧ size.val ≤ 4194304 ∧
        ∀ row ∈ rows.val, 0 ≤ row.1.val ∧ row.1.val < size.val) ⦄ := by
  unfold index.dense_size
  step as ⟨suitable, largest, hlo, hhi, hall⟩
  split
  · step with IScalar.hcast_inBounds_spec .Usize largest (by constructor <;> scalar_tac)
    step
    right
    refine ⟨by scalar_tac, by scalar_tac, ?_⟩
    intro row hr
    obtain ⟨ha, hb⟩ := hall (by assumption) row hr
    constructor <;> scalar_tac
  · simp

/-- The exact deterministic hash used in both insertion and lookup. -/
def indexHash (count : Usize) (key : I32) : Result Usize :=
  (UScalar.cast .Usize (IScalar.hcast .U32 key)) % count

@[step]
theorem indexHash_spec (count : Usize) (key : I32) (h : 0 < count.val) :
    indexHash count key ⦃ bucket => bucket.val < count.val ⦄ := by
  unfold indexHash
  step
  scalar_tac

/-- A concrete finite chain of one-based codes and their actual key ordinals. -/
inductive IndexChain (keys : List I32) (next : List Usize) :
    Usize → List (Usize × I32) → Prop where
  | nil : IndexChain keys next 0#usize []
  | cons (code ordinal link : Usize) (key : I32) (rest : List (Usize × I32))
      (shift : code.val = ordinal.val + 1)
      (getKey : keys[ordinal.val]? = some key)
      (getNext : next[ordinal.val]? = some link)
      (tail : IndexChain keys next link rest) :
      IndexChain keys next code ((ordinal, key) :: rest)

theorem IndexChain.mem_get {keys : List I32} {next : List Usize}
    {code : Usize} {xs : List (Usize × I32)} (hc : IndexChain keys next code xs)
    {ordinal : Usize} {key : I32} (hm : (ordinal, key) ∈ xs) :
    keys[ordinal.val]? = some key := by
  induction hc with
  | nil => simp at hm
  | cons code ord link k rest shift getKey getNext tail ih =>
    simp only [List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm
    · exact getKey
    · exact ih hm

theorem IndexChain.append {keys : List I32} {next : List Usize}
    {code : Usize} {xs : List (Usize × I32)} (hc : IndexChain keys next code xs)
    (extraKeys : List I32) (extraNext : List Usize) :
    IndexChain (keys ++ extraKeys) (next ++ extraNext) code xs := by
  induction hc with
  | nil => exact .nil
  | cons code ord link k rest shift getKey getNext tail ih =>
    refine .cons code ord link k rest shift ?_ ?_ ih
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp getKey).1]
      exact getKey
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp getNext).1]
      exact getNext

theorem IndexChain.unique_key {keys : List I32} {next : List Usize}
    {code : Usize} {xs : List (Usize × I32)} (hc : IndexChain keys next code xs)
    (hn : keys.Nodup) {key : I32} {i j : Usize}
    (hi : (i, key) ∈ xs) (hj : (j, key) ∈ xs) : i = j := by
  have hgi := hc.mem_get hi
  have hgj := hc.mem_get hj
  have hbi := (List.getElem?_eq_some_iff.mp hgi).1
  have hbj := (List.getElem?_eq_some_iff.mp hgj).1
  have he : i.val = j.val := by
    apply (hn.getElem_inj_iff (hi := hbi) (hj := hbj)).mp
    exact (List.getElem?_eq_some_iff.mp hgi).2.trans
      (List.getElem?_eq_some_iff.mp hgj).2.symm
  scalar_tac

/-- Sparse probing terminates along the concrete links, with no distribution assumption. -/
theorem index_lookup_chain_spec (keys : Vec I32) (next : Vec Usize)
    (hn : keys.val.Nodup) (key : I32) (code : Usize) (xs : List (Usize × I32))
    (hc : IndexChain keys.val next.val code xs) :
    KeyIndex.lookup_loop keys next key code none true ⦃ result =>
      (result = none ↔ ∀ ordinal, (ordinal, key) ∉ xs) ∧
      (∀ ordinal, result = some ordinal ↔ (ordinal, key) ∈ xs) ⦄ := by
  induction hc with
  | nil =>
    rw [KeyIndex.lookup_loop, loop]
    simp [KeyIndex.lookup_loop.body]
  | cons code ordinal link stored rest shift getKey getNext tail ih =>
    have hnz : code ≠ 0#usize := by scalar_tac
    rw [KeyIndex.lookup_loop, loop]
    have hbody : KeyIndex.lookup_loop.body keys next key code none true = (do
        let ordinal ← code - 1#usize
        let stored ← Vec.index (SliceIndexUsizeSlice I32) keys ordinal
        if stored = key then ok (cont (code, some ordinal, false))
        else do
          let link ← Vec.index (SliceIndexUsizeSlice Usize) next ordinal
          ok (cont (link, none, true))) := by
      simp [KeyIndex.lookup_loop.body, hnz]
    dsimp only
    rw [hbody]
    have hsub : code - 1#usize = ok ordinal := by
      have hs : code - 1#usize ⦃ o => o = ordinal ⦄ := by
        step
        scalar_tac
      obtain ⟨o, ho, rfl⟩ := WP.spec_imp_exists hs
      exact ho
    rw [hsub, bind_tc_ok]
    have hindex : Vec.index (SliceIndexUsizeSlice I32) keys ordinal =
        ok stored := by simp [Vec.index_usize, getKey]
    rw [hindex, bind_tc_ok]
    by_cases heq : stored = key
    · rw [if_pos heq]
      subst stored
      simp only []
      rw [loop]
      simp only [KeyIndex.lookup_loop.body]
      constructor
      · constructor
        · intro h
          cases h
        · intro h
          exact False.elim (h ordinal List.mem_cons_self)
      · intro i
        constructor
        · intro h
          cases h
          exact List.mem_cons_self
        · intro h
          have hu :=
            (IndexChain.cons code ordinal link key rest shift getKey getNext tail).unique_key
              hn h (List.mem_cons_self : (ordinal, key) ∈ (ordinal, key) :: rest)
          simp [hu]
    · rw [if_neg heq]
      have hne := heq
      have hindexNext : Vec.index (SliceIndexUsizeSlice Usize) next ordinal =
          ok link := by simp [Vec.index_usize, getNext]
      rw [hindexNext, bind_tc_ok]
      simp only []
      change KeyIndex.lookup_loop keys next key link none true ⦃ _ ⦄
      apply WP.spec_mono ih
      intro result ⟨hzero, hsome⟩
      constructor
      · simpa only [List.mem_cons, Prod.mk.injEq, Ne.symm hne, and_false, false_or] using hzero
      · intro i
        simpa only [List.mem_cons, Prod.mk.injEq, Ne.symm hne, and_false, false_or] using hsome i

/-- Physical one-based slot encoding of a key's ordinal. -/
def KeyCodeRep (keys : List I32) (key : I32) (code : Usize) : Prop :=
  (code.val = 0 ↔ key ∉ keys) ∧
  (∀ ordinal : Usize, code.val = ordinal.val + 1 ↔ keys[ordinal.val]? = some key)

/-- Direct-address slots cover exactly the keys in the concrete key vector. -/
def DenseStorage (keys : List I32) (slots : Vec Usize) : Prop :=
  ∀ key : I32,
    ((key.val < 0 ∨ (slots.val.length : Int) ≤ key.val) → key ∉ keys) ∧
    (∀ position : Usize, (position.val : Int) = key.val → position.val < slots.val.length →
      ∃ code, slots.val[position.val]? = some code ∧ KeyCodeRep keys key code)

/-- Each queried hash bucket has a finite concrete chain representing its queried keys. -/
def SparseStorage (keys : List I32) (slots next : Vec Usize) : Prop :=
  next.val.length = keys.length ∧ ∀ key : I32, ∃ bucket code xs,
    indexHash slots.len key = ok bucket ∧ slots.val[bucket.val]? = some code ∧
    IndexChain keys next.val code xs ∧
    (key ∉ keys ↔ ∀ ordinal, (ordinal, key) ∉ xs) ∧
    (∀ ordinal, (ordinal, key) ∈ xs ↔ keys[ordinal.val]? = some key)

def IndexStorage (idx : KeyIndex) : Prop :=
  idx.keys.val.Nodup ∧ if idx.dense then DenseStorage idx.keys.val idx.slots
    else SparseStorage idx.keys.val idx.slots idx.next

@[step]
theorem index_lookup_spec (idx : KeyIndex) (h : IndexStorage idx) (key : I32) :
    KeyIndex.lookup idx key ⦃ result =>
      (result = none ↔ key ∉ idx.keys.val) ∧
      (∀ ordinal, result = some ordinal ↔ idx.keys.val[ordinal.val]? = some key) ⦄ := by
  obtain ⟨hn, hstorage⟩ := h
  unfold KeyIndex.lookup
  split
  next hd =>
    simp only [hd] at hstorage
    obtain ⟨hout, hin⟩ := hstorage key
    split
    next hneg =>
      simp only [WP.spec_ok]
      have hnot : key ∉ idx.keys.val := hout (Or.inl (by scalar_tac))
      refine ⟨by simp [hnot], ?_⟩
      intro ordinal
      constructor
      · simp
      · intro hg
        exact False.elim (hnot (List.mem_of_getElem? hg))
    next hnonneg =>
      step with IScalar.hcast_inBounds_spec .Usize key (by constructor <;> scalar_tac)
        as ⟨position, hposition⟩
      split
      next hlarge =>
        simp only [WP.spec_ok]
        have hnot : key ∉ idx.keys.val := hout (Or.inr (by scalar_tac))
        refine ⟨by simp [hnot], ?_⟩
        intro ordinal
        constructor
        · simp
        · intro hg
          exact False.elim (hnot (List.mem_of_getElem? hg))
      next hsmall =>
        obtain ⟨code, hcode, hzero, hord⟩ := hin position hposition (by scalar_tac)
        have hi : idx.slots.index_usize position = ok code := by simp [Vec.index_usize, hcode]
        rw [hi, bind_tc_ok]
        split
        next hz =>
          simp only [WP.spec_ok]
          have hnot : key ∉ idx.keys.val := hzero.mp (by scalar_tac)
          refine ⟨by simp [hnot], ?_⟩
          intro ordinal
          constructor
          · simp
          · intro hg
            exact False.elim (hnot (List.mem_of_getElem? hg))
        next hnz =>
          step as ⟨ordinal, hordinal⟩
          have hsome : idx.keys.val[ordinal.val]? = some key := (hord ordinal).mp (by scalar_tac)
          refine ⟨?_, ?_⟩
          · simp only [reduceCtorEq, false_iff, not_not]
            exact List.mem_of_getElem? hsome
          · intro other
            rw [Option.some.injEq, ← hord other]
            constructor <;> intro he <;> scalar_tac
  next hd =>
    simp only [hd] at hstorage
    obtain ⟨hlen, hstorage⟩ := hstorage
    obtain ⟨bucket, code, xs, hhash, hcode, hc, hzero, hord⟩ := hstorage key
    change (do
      let bucket ← indexHash idx.slots.len key
      let code ← Vec.index (SliceIndexUsizeSlice Usize) idx.slots bucket
      KeyIndex.lookup_loop idx.keys idx.next key code none true) ⦃ _ ⦄
    rw [hhash, bind_tc_ok]
    have hi : Vec.index (SliceIndexUsizeSlice Usize) idx.slots bucket =
        ok code := by simp [Vec.index_usize, hcode]
    rw [hi, bind_tc_ok]
    apply WP.spec_mono (index_lookup_chain_spec idx.keys idx.next hn key code xs hc)
    intro result ⟨hz, ho⟩
    exact ⟨hz.trans hzero.symm, fun ordinal => (ho ordinal).trans (hord ordinal)⟩

theorem key_get_append_new (keys : List I32) (key : I32) (hnew : key ∉ keys) (n : Nat) :
    (keys ++ [key])[n]? = some key ↔ n = keys.length := by
  by_cases hlt : n < keys.length
  · rw [List.getElem?_append_left hlt]
    constructor
    · intro hg
      exact False.elim (hnew (List.mem_of_getElem? hg))
    · omega
  · rw [List.getElem?_append_right (by omega)]
    by_cases he : n = keys.length
    · subst n
      simp
    · have hn : n - keys.length ≠ 0 := by omega
      simp [hn, he]

theorem key_get_append_other (keys : List I32) (key query : I32) (hne : query ≠ key)
    (n : Nat) : (keys ++ [key])[n]? = some query ↔ keys[n]? = some query := by
  by_cases hlt : n < keys.length
  · rw [List.getElem?_append_left hlt]
  · rw [List.getElem?_append_right (by omega),
      show keys[n]? = none from List.getElem?_eq_none (by omega)]
    simp [List.getElem?_cons, Ne.symm hne]

theorem keyCodeRep_append_new (keys : List I32) (key : I32) (hnew : key ∉ keys)
    (code : Usize) (hcode : code.val = keys.length + 1) :
    KeyCodeRep (keys ++ [key]) key code := by
  constructor
  · simp [hcode]
  · intro ordinal
    rw [key_get_append_new keys key hnew]
    omega

theorem keyCodeRep_append_other (keys : List I32) (key query : I32) (hne : query ≠ key)
    (code : Usize) (hcode : KeyCodeRep keys query code) :
    KeyCodeRep (keys ++ [key]) query code := by
  obtain ⟨hz, ho⟩ := hcode
  constructor
  · simpa only [List.mem_append, List.mem_singleton, hne, or_false] using hz
  · intro ordinal
    rw [key_get_append_other keys key query hne]
    exact ho ordinal

theorem denseStorage_insert (keys : List I32) (slots : Vec Usize)
    (hstorage : DenseStorage keys slots) (key : I32) (hnew : key ∉ keys)
    (position code : Usize) (hpos : (position.val : Int) = key.val)
    (hfit : position.val < slots.val.length) (hcode : code.val = keys.length + 1) :
    DenseStorage (keys ++ [key]) (slots.set position code) := by
  intro query
  constructor
  · intro hout
    simp only [Vec.set_val_eq, List.length_set] at hout
    have hneq : query ≠ key := by
      intro he
      subst query
      rcases hout with hneg | hlarge <;> omega
    have hnot := (hstorage query).1 hout
    simpa only [List.mem_append, List.mem_singleton, hneq, or_false] using hnot
  · intro p hp hpf
    simp only [Vec.set_val_eq, List.length_set] at hpf
    by_cases heq : query = key
    · subst query
      have hpEq : p = position := by scalar_tac
      subst p
      refine ⟨code, ?_, keyCodeRep_append_new keys key hnew code hcode⟩
      simp only [Vec.set_val_eq]
      exact List.getElem?_set_self hfit
    · obtain ⟨old, hold, hrep⟩ := (hstorage query).2 p hp hpf
      refine ⟨old, ?_, keyCodeRep_append_other keys key query heq old hrep⟩
      simp only [Vec.set_val_eq]
      rw [List.getElem?_set_ne (by intro he; apply heq; scalar_tac)]
      exact hold

theorem key_get_append_any (keys : List I32) (key query : I32) (n : Nat) :
    (keys ++ [key])[n]? = some query ↔
      keys[n]? = some query ∨ n = keys.length ∧ key = query := by
  by_cases hlt : n < keys.length
  · rw [List.getElem?_append_left hlt]
    have hne : n ≠ keys.length := by omega
    simp [hne]
  · rw [List.getElem?_append_right (by omega),
      show keys[n]? = none from List.getElem?_eq_none (by omega)]
    by_cases he : n = keys.length
    · subst n
      simp
    · have hn : n - keys.length ≠ 0 := by omega
      simp [hn, he]

theorem sparseStorage_insert (keys : List I32) (slots next : Vec Usize)
    (hstorage : SparseStorage keys slots next) (key : I32)
    (bucket old ordinal code : Usize) (hhash : indexHash slots.len key = ok bucket)
    (hslot : slots.val[bucket.val]? = some old)
    (hordinal : ordinal.val = keys.length) (hcode : code.val = keys.length + 1)
    (next1 : Vec Usize) (hnext1 : next1.val = next.val ++ [old]) :
    SparseStorage (keys ++ [key]) (slots.set bucket code) next1 := by
  obtain ⟨hlen, hstorage⟩ := hstorage
  constructor
  · simp [hnext1, hlen]
  · intro query
    obtain ⟨bq, cq, xs, hhq, hsq, hcq, hzq, hoq⟩ := hstorage query
    have hhashq : indexHash (slots.set bucket code).len query = ok bq := by simpa using hhq
    have hcq1 : IndexChain (keys ++ [key]) next1.val cq xs := by
      rw [hnext1]
      exact hcq.append [key] [old]
    have hbi : bucket.val < slots.val.length := (List.getElem?_eq_some_iff.mp hslot).1
    by_cases hsame : bq = bucket
    · subst bq
      have hco : cq = old := by grind
      subst cq
      have hcnew : IndexChain (keys ++ [key]) next1.val code ((ordinal, key) :: xs) := by
        apply IndexChain.cons code ordinal old key xs (by omega)
        · simp [hordinal]
        · simp [hnext1, hordinal, ← hlen]
        · exact hcq1
      have hmem : ∀ i : Usize,
          (i, query) ∈ (ordinal, key) :: xs ↔ (keys ++ [key])[i.val]? = some query := by
        intro i
        rw [List.mem_cons, Prod.mk.injEq, hoq, key_get_append_any]
        have hio : i = ordinal ↔ i.val = keys.length := by
          constructor <;> intro h <;> scalar_tac
        rw [hio]
        tauto
      refine ⟨bucket, code, (ordinal, key) :: xs, hhashq, ?_, hcnew, ?_, hmem⟩
      · simp only [Vec.set_val_eq]
        exact List.getElem?_set_self hbi
      · constructor
        · intro hn i hi
          exact hn (List.mem_of_getElem? ((hmem i).mp hi))
        · intro hn hq
          obtain hqold | hqnew := List.mem_append.mp hq
          · have hnot : query ∉ keys := hzq.mpr (fun i hi => hn i (List.mem_cons_of_mem _ hi))
            exact hnot hqold
          · have heq : query = key := List.mem_singleton.mp hqnew
            subst query
            exact hn ordinal List.mem_cons_self
    · have hne : query ≠ key := by
        intro he
        subst query
        have : bq = bucket := by grind
        exact hsame this
      refine ⟨bq, cq, xs, hhashq, ?_, hcq1, ?_, ?_⟩
      · simp only [Vec.set_val_eq]
        rw [List.getElem?_set_ne (by intro he; apply hsame; scalar_tac)]
        exact hsq
      · simpa only [List.mem_append, List.mem_singleton, hne, or_false] using hzq
      · intro i
        rw [key_get_append_other keys key query hne]
        exact hoq i

/-- Insertion preserves physical storage and adds a fresh key once. -/
@[step]
theorem index_insert_spec (idx : KeyIndex) (hstorage : IndexStorage idx)
    (key : I32) (hcap : idx.keys.val.length < Usize.max)
    (hallowed : idx.dense = true → 0 ≤ key.val ∧ key.val < idx.slots.val.length) :
    KeyIndex.insert idx key ⦃ idx1 => IndexStorage idx1 ∧
      idx1.keys.val = (if key ∈ idx.keys.val then idx.keys.val else idx.keys.val ++ [key]) ∧
      idx1.slots.val.length = idx.slots.val.length ∧ idx1.dense = idx.dense ⦄ := by
  unfold KeyIndex.insert
  step with index_lookup_spec idx hstorage key as ⟨o, hz, ho⟩
  cases o with
  | none =>
    have hnew : key ∉ idx.keys.val := hz.mp rfl
    have hn1 : (idx.keys.val ++ [key]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hstorage.1, by simp, ?_⟩
      intro a ha b hb
      have he : b = key := List.mem_singleton.mp hb
      subst b
      intro he
      apply hnew
      have : a = key := by scalar_tac
      simpa [this] using ha
    step as ⟨keys1, hkeys1⟩
    split
    next hd =>
      obtain ⟨hlo, hhi⟩ := hallowed hd
      step with IScalar.hcast_inBounds_spec .Usize key (by constructor <;> scalar_tac)
        as ⟨position, hposition⟩
      step as ⟨old, back, hold, hback⟩
      rw [hback]
      have hs : DenseStorage idx.keys.val idx.slots := by
        simpa [hd] using hstorage.2
      refine ⟨?_, hkeys1, by simp⟩
      constructor
      · simpa [hkeys1] using hn1
      · simp only [hd, ↓reduceIte]
        rw [hkeys1]
        exact denseStorage_insert idx.keys.val idx.slots hs key hnew position keys1.len
          hposition (by scalar_tac) (by simp [hkeys1])
    next hd =>
      have hs : SparseStorage idx.keys.val idx.slots idx.next := by
        simpa [hd] using hstorage.2
      have hpos : 0 < idx.slots.len.val := by
        obtain ⟨hlen, bucket, code, xs, hh, hg, hc, hz, ho⟩ := hs.1, hs.2 key
        have hb := (List.getElem?_eq_some_iff.mp hg).1
        change 0 < idx.slots.val.length
        omega
      change (do
        let bucket ← indexHash idx.slots.len key
        let old ← Vec.index (SliceIndexUsizeSlice Usize) idx.slots bucket
        let next1 ← Vec.push idx.next old
        let (_, back) ← Vec.index_mut (SliceIndexUsizeSlice Usize) idx.slots bucket
        ok ({ keys := keys1, slots := back keys1.len, next := next1, dense := false } : KeyIndex))
          ⦃ _ ⦄
      obtain ⟨bucket, hh, hb⟩ := WP.spec_imp_exists (indexHash_spec idx.slots.len key hpos)
      rw [hh, bind_tc_ok]
      step as ⟨old, hold⟩
      have hncap : idx.next.val.length < Usize.max := by rw [hs.1]; exact hcap
      step as ⟨next1, hnext1⟩
      step as ⟨old1, back, hold1, hback⟩
      rw [hback]
      have hslot : idx.slots.val[bucket.val]? = some old := by grind
      refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · simpa [hkeys1] using hn1
      · change SparseStorage keys1.val (idx.slots.set bucket keys1.len) next1
        rw [hkeys1]
        exact sparseStorage_insert idx.keys.val idx.slots idx.next hs key bucket old
          idx.keys.len keys1.len hh hslot (by simp) (by simp [hkeys1]) next1 hnext1
      · simp [hkeys1]
      · simp
      · simp_all
  | some ordinal =>
    have hmem : key ∈ idx.keys.val := List.mem_of_getElem? ((ho ordinal).mp rfl)
    simp only [WP.spec_ok]
    exact ⟨hstorage, by simp [hmem], trivial, trivial⟩

theorem denseStorage_empty (slots : Vec Usize) (size : Nat)
    (hslots : slots.val = List.replicate size 0#usize) : DenseStorage [] slots := by
  intro key
  constructor
  · simp
  · intro position hpos hfit
    refine ⟨0#usize, ?_, ?_⟩
    · rw [hslots]
      have hb : position.val < size := by simpa [hslots] using hfit
      simp [hb]
    · simp [KeyCodeRep]

theorem sparseStorage_empty (slots : Vec Usize) (size : Nat)
    (hsize : 0 < size) (hslots : slots.val = List.replicate size 0#usize) :
    SparseStorage [] slots (Vec.new Usize) := by
  constructor
  · simp
  · intro key
    have hpos : 0 < slots.len.val := by simpa [hslots] using hsize
    obtain ⟨bucket, hb, hbound⟩ := WP.spec_imp_exists (indexHash_spec slots.len key hpos)
    refine ⟨bucket, 0#usize, [], hb, ?_, IndexChain.nil, by simp, by simp⟩
    have hbnd : bucket.val < size := by simpa [hslots] using hbound
    simp [hslots, hbnd]

@[step]
theorem index_new_loop_spec (rows : Vec KeyRow) (initial : KeyIndex)
    (hstorage : IndexStorage initial) (hempty : initial.keys.val = [])
    (hallowed : initial.dense = true → ∀ row ∈ rows.val,
      0 ≤ row.1.val ∧ row.1.val < initial.slots.val.length) :
    KeyIndex.new_loop { start := 0#usize, «end» := rows.len } rows initial ⦃ idx =>
      IndexRep idx rows.val ∧ idx.keys.val.length ≤ rows.val.length ∧
      (idx.dense = true → ∀ row ∈ rows.val,
        0 ≤ row.1.val ∧ row.1.val < idx.slots.val.length) ⦄ := by
  unfold KeyIndex.new_loop
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, idx⟩ => iter.end = rows.len ∧ iter.start ≤ iter.end ∧
      IndexStorage idx ∧ idx.keys.val.length ≤ iter.start.val ∧
      idx.dense = initial.dense ∧ idx.slots.val.length = initial.slots.val.length ∧
      ∀ key, key ∈ idx.keys.val ↔ ∃ value, (key, value) ∈ rows.val.take iter.start.val)
    (measure := fun (iter, _) => iter.end.val - iter.start.val)
  · rintro ⟨iter, idx⟩ ⟨hend, hstart, hs, hlen, hdense, hslots, hkeys⟩
    dsimp only
    unfold KeyIndex.new_loop.body
    step
    split
    · simp only [WP.spec_ok]
      have he : iter.start.val = rows.val.length := by grind
      refine ⟨⟨?_, hs.1, ?_⟩, by omega, ?_⟩
      · exact index_lookup_spec idx hs
      · simpa [he] using hkeys
      · intro hd row hr
        simpa [hslots] using hallowed (by grind) row hr
    next i =>
      simp at o_post1
      step as ⟨key, value, hget⟩
      have hcap : idx.keys.val.length < Usize.max := by
        have hmax := rows.property
        have : iter.start.val < rows.val.length := by grind
        omega
      have hallow : idx.dense = true → 0 ≤ key.val ∧ key.val < idx.slots.val.length := by
        intro hd
        have hm : (key, value) ∈ rows.val := by grind
        have h := hallowed (by grind) (key, value) hm
        simpa [hslots] using h
      step with index_insert_spec idx hs key hcap hallow as ⟨idx1, hs1, hkeys1, hslots1, hdense1⟩
      have htake : rows.val.take iter1.start.val =
          rows.val.take iter.start.val ++ [(key, value)] := by
        rw [o_post1.2.2, List.take_add_one]
        congr 1
        have hg : rows.val[iter.start.val]? = some (key, value) := by grind
        simp [hg]
      refine ⟨by grind, by grind, hs1, ?_, by grind, by grind, ?_, by grind⟩
      · rw [hkeys1]
        split <;> simp_all only [List.length_append, List.length_singleton] <;> omega
      · intro query
        rw [hkeys1, htake]
        simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
        by_cases hk : key ∈ idx.keys.val
        · simp only [if_pos hk]
          rw [hkeys query]
          constructor
          · rintro ⟨v, hv⟩
            exact ⟨v, Or.inl hv⟩
          · rintro ⟨v, hv | ⟨rfl, rfl⟩⟩
            · exact ⟨v, hv⟩
            · exact (hkeys query).mp hk
        · simp only [if_neg hk, List.mem_append, List.mem_singleton]
          constructor
          · rintro (hq | rfl)
            · obtain ⟨v, hv⟩ := (hkeys query).mp hq
              exact ⟨v, Or.inl hv⟩
            · exact ⟨value, Or.inr ⟨rfl, rfl⟩⟩
          · rintro ⟨v, hv | ⟨rfl, rfl⟩⟩
            · exact Or.inl ((hkeys query).mpr ⟨v, hv⟩)
            · exact Or.inr rfl
  · simp [hempty, hstorage]

/-- The concrete constructor is total and indexes exactly the distinct input keys. -/
@[step]
theorem index_new_spec (rows : Vec KeyRow) :
    KeyIndex.new rows ⦃ idx =>
      IndexRep idx rows.val ∧ idx.keys.val.length ≤ rows.val.length ∧
      (idx.dense = true → ∀ row ∈ rows.val,
        0 ≤ row.1.val ∧ row.1.val < idx.slots.val.length) ⦄ := by
  unfold KeyIndex.new
  step as ⟨direct, hdirect⟩
  split <;> (try split)
  all_goals
    step as ⟨slots, hslots⟩
    apply index_new_loop_spec
    · constructor
      · simp
      · split
        next hd =>
          apply denseStorage_empty slots _ hslots
        next hd =>
          apply sparseStorage_empty slots _ (by scalar_tac) hslots
    · rfl
    · intro hd row hr
      rcases hdirect with hz | ⟨hpos, hbound, hkeys⟩
      · simp_all
      · obtain ⟨hlo, hhi⟩ := hkeys row hr
        constructor
        · exact hlo
        · simp only [hslots, List.length_replicate]
          scalar_tac

/-- The ascending one-based IDs used by `TitleIndex.new` encode every stored key. -/
theorem ordinal_group_codes (idx : KeyIndex) (codes : Vec Usize)
    (hl : LookupRep idx) (hn : idx.keys.val.Nodup)
    (hc : codes.val.map (·.val) = (List.range idx.keys.val.length).map (· + 1)) :
    GroupCodeRep idx codes idx.keys.val (fun _ => true) := by
  intro key
  unfold join.group_code
  apply WP.spec_bind (hl key)
  intro found hf
  cases found with
  | none =>
    have hmissing := hf.1.mp rfl
    refine ⟨by simp [hmissing], ?_⟩
    intro group
    constructor
    · intro h
      scalar_tac
    · rintro ⟨h, _⟩
      exact (hmissing (List.mem_iff_getElem?.mpr ⟨group, h⟩)).elim
  | some group =>
    have hk := (hf.2 group).mp rfl
    have hg := (List.getElem?_eq_some_iff.mp hk).1
    have hordinal := congrArg (fun xs : List Nat => xs[group.val]?) hc
    simp only [List.getElem?_map, List.getElem?_range, hg, Option.map_some] at hordinal
    cases hcode : codes.val[group.val]? with
    | none => simp [hcode] at hordinal
    | some code =>
      have hv : code.val = group.val + 1 := by simpa [hcode] using hordinal
      have hi : Vec.index_usize codes group = ok code := by simp [Vec.index_usize, hcode]
      change Vec.index_usize codes group ⦃ code => _ ⦄
      rw [hi]
      simp only [WP.spec_ok, hv]
      have hm := List.mem_iff_getElem?.mpr ⟨group.val, hk⟩
      refine ⟨by simp [hm], ?_⟩
      intro g
      constructor
      · intro he
        have eq : g = group.val := by omega
        exact ⟨eq.symm ▸ hk, trivial⟩
      · rintro ⟨hkey, _⟩
        have eq : g = group.val := hn.getElem_inj_iff.mp
          ((List.getElem?_eq_some_iff.mp hkey).2.trans (List.getElem?_eq_some_iff.mp hk).2.symm)
        rw [eq]

end JoblightCompactRowQ30_optimized
