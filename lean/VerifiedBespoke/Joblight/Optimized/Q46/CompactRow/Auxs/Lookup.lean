import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Iteration

open Aeneas Aeneas.Std WP Result ControlFlow
open joblight_optimized_compact_q46 optimized.index

namespace JoblightCompactRowQ46_optimized

/-- A hash bucket is encoded as a chain of one-based ordinals. Every next link
points to a smaller code, and a zero code terminates the chain. -/
inductive BucketChain (keys : List I32) (links : List Usize) :
    Usize → List (Usize × I32) → Prop where
  | empty : BucketChain keys links 0#usize []
  | link {code ordinal next key tail} :
      code.val = ordinal.val + 1 →
      keys[ordinal.val]? = some key →
      links[ordinal.val]? = some next →
      next.val < code.val →
      BucketChain keys links next tail →
      BucketChain keys links code ((ordinal, key) :: tail)

private def findInChain (key : I32) (chain : List (Usize × I32)) : Option Usize :=
  chain.findSome? fun (i, k) => if k = key then some i else none

private theorem read_at_spec (v : alloc.vec.Vec α) (i : Usize) (x : α)
    (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ y => y = x ⦄ := by
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp h
  rw [alloc.vec.Vec.index_slice_index]
  have hspec := alloc.vec.Vec.index_usize_spec v i hi
  simp only [hx] at hspec
  exact hspec

/-- The sparse bucket search terminates and returns the first ordinal whose
key equals the search key. -/
theorem lookup_loop_spec (keys : alloc.vec.Vec I32) (links : alloc.vec.Vec Usize)
    (key : I32) (code : Usize) (chain : List (Usize × I32))
    (hc : BucketChain keys.val links.val code chain) :
    KeyIndex.lookup_loop keys links key code none true ⦃ out => out = findInChain key chain ⦄ := by
  unfold KeyIndex.lookup_loop
  apply loop.spec_decr_nat
    (measure := fun (c, _, searching) => if searching then c.val + 1 else 0)
    (inv := fun (c, out, searching) =>
      if searching then
        ∃ remaining, BucketChain keys.val links.val c remaining ∧
          findInChain key remaining = findInChain key chain ∧ out = none
      else out = findInChain key chain)
  · rintro ⟨c, out, searching⟩ hi
    cases searching
    · simpa [KeyIndex.lookup_loop.body, spec_ok] using hi
    · change ∃ remaining, BucketChain keys.val links.val c remaining ∧
        findInChain key remaining = findInChain key chain ∧ out = none at hi
      obtain ⟨remaining, hpath, hfind, hout⟩ := hi
      cases hpath with
      | empty =>
        rw [hout, ← hfind]
        simp [KeyIndex.lookup_loop.body, spec_ok, findInChain]
      | @link c ordinal next pivot tail hcode hkey hnext hlt htail =>
        have hc0 : c ≠ 0#usize := by
          intro he
          rw [he] at hcode
          change 0 = ordinal.val + 1 at hcode
          omega
        unfold KeyIndex.lookup_loop.body
        simp only [if_true, bne_iff_ne, if_pos hc0]
        have hsub : (1#usize).val ≤ c.val := by change 1 ≤ c.val; omega
        apply spec_bind (UScalar.sub_spec hsub)
        intro o ho
        have hord : o = ordinal := UScalar.eq_of_val_eq (by
          have hval := ho.1
          change o.val = c.val - 1 at hval
          omega)
        simp only [hord]
        apply spec_bind (read_at_spec keys ordinal pivot hkey)
        intro k hk
        simp only [hk]
        by_cases h : pivot = key
        · simp only [if_pos h, spec_ok]
          refine ⟨?_, ?_⟩
          · rw [← hfind]
            simp [findInChain, h]
          · dsimp
            omega
        · simp only [if_neg h]
          apply spec_bind (read_at_spec links ordinal next hnext)
          intro n hn
          simp only [hn, spec_ok]
          refine ⟨⟨tail, htail, ?_, hout⟩, ?_⟩
          · simpa [findInChain, h] using hfind
          · dsimp
            omega
  · exact ⟨chain, hc, rfl, rfl⟩


theorem BucketChain.key_at {keys : List I32} {links : List Usize} {code : Usize}
    {chain : List (Usize × I32)} (hc : BucketChain keys links code chain) {i : Usize} {k : I32}
    (h : (i, k) ∈ chain) : keys[i.val]? = some k := by
  induction hc with
  | empty => cases h
  | link _ hkey _ _ _ ih =>
    rcases List.mem_cons.mp h with he | ht
    · cases he
      exact hkey
    · exact ih ht

private theorem findInChain_some {key : I32} {chain : List (Usize × I32)} {i : Usize}
    (h : findInChain key chain = some i) : (i, key) ∈ chain := by
  induction chain with
  | nil => simp [findInChain] at h
  | cons p tail ih =>
    obtain ⟨j, k⟩ := p
    by_cases hk : k = key
    · have he : j = i := by simpa [findInChain, hk] using h
      subst j
      simp [hk]
    · exact List.mem_cons_of_mem _ (ih (by simpa [findInChain, hk] using h))

private theorem findInChain_none {key : I32} {chain : List (Usize × I32)}
    (h : findInChain key chain = none) (i : Usize) : (i, key) ∉ chain := by
  induction chain with
  | nil => simp
  | cons p tail ih =>
    obtain ⟨j, k⟩ := p
    by_cases hk : k = key
    · simp [findInChain, hk] at h
    · have ht : findInChain key tail = none := by simpa [findInChain, hk] using h
      intro hm
      rcases List.mem_cons.mp hm with he | he
      · exact hk (congrArg Prod.snd he).symm
      · exact ih ht he

/-- Numeric bucket selection for the sparse representation, using the casts of
the extracted program. -/
def hashBucket (key : I32) (size : Nat) : Nat :=
  (UScalar.cast .Usize (IScalar.hcast .U32 key)).val % size

/-- A well-formed direct-address index represents every stored key by its
one-based ordinal. A nonzero entry always points to the requested key. -/
def DenseIndex (index : KeyIndex) : Prop :=
  (∀ k ∈ index.keys.val, 0 ≤ k.val ∧ (IScalar.hcast .Usize k).val < index.slots.val.length) ∧
  ∀ k : I32, 0 ≤ k.val → ∀ code,
    index.slots.val[(IScalar.hcast .Usize k).val]? = some code →
    if code = 0#usize then k ∉ index.keys.val
    else ∃ i : Usize, code.val = i.val + 1 ∧ index.keys.val[i.val]? = some k

/-- A sparse index has a readable bucket chain for every slot. All stored
keys hashed to that slot occur on its chain. -/
def SparseIndex (index : KeyIndex) : Prop :=
  0 < index.slots.val.length ∧
  ∀ b < index.slots.val.length, ∃ code chain,
    index.slots.val[b]? = some code ∧ BucketChain index.keys.val index.next.val code chain ∧
    ∀ k ∈ index.keys.val, hashBucket k index.slots.val.length = b →
      ∃ i, (i, k) ∈ chain

def ValidIndex (index : KeyIndex) : Prop :=
  if index.dense then DenseIndex index else SparseIndex index

/-- Both index representations implement lookup over the stored keys. -/
theorem lookup_spec (index : KeyIndex) (key : I32) (hinv : ValidIndex index) :
    index.lookup key ⦃ out => match out with
      | none => key ∉ index.keys.val
      | some i => index.keys.val[i.val]? = some key ⦄ := by
  unfold KeyIndex.lookup
  unfold ValidIndex at hinv
  by_cases hd : index.dense = true
  · simp only [hd, if_true] at hinv ⊢
    obtain ⟨hkeys, hslot⟩ := hinv
    split
    · next hneg =>
      apply (spec_ok _).mpr
      intro hm
      have hnn := (hkeys key hm).1
      change key.val < 0 at hneg
      omega
    · next hneg =>
      simp only [lift, bind_tc_ok]
      split
      · next hlarge =>
        apply (spec_ok _).mpr
        intro hm
        have hb := (hkeys key hm).2
        change index.slots.val.length ≤ (IScalar.hcast .Usize key).val at hlarge
        omega
      · next hlarge =>
        have hb : (IScalar.hcast .Usize key).val < index.slots.val.length := by
          change ¬ index.slots.val.length ≤ (IScalar.hcast .Usize key).val at hlarge
          omega
        apply spec_bind (read_at_spec index.slots (IScalar.hcast .Usize key) _
          (List.getElem?_eq_getElem hb))
        intro code hcode
        have hrep := hslot key (by change ¬ key.val < 0 at hneg; omega)
          _ (List.getElem?_eq_getElem hb)
        rw [← hcode] at hrep
        split
        · next he =>
          simp only [he, if_true] at hrep
          exact (spec_ok _).mpr hrep
        · next he =>
          simp only [if_neg he] at hrep
          obtain ⟨i, hi, hkey⟩ := hrep
          have hc : (1#usize).val ≤ code.val := by change 1 ≤ code.val; omega
          apply spec_bind (UScalar.sub_spec hc)
          intro ordinal hordinal
          have eq : ordinal = i := UScalar.eq_of_val_eq (by
            have hv := hordinal.1
            change ordinal.val = code.val - 1 at hv
            omega)
          exact (spec_ok _).mpr (by rw [eq]; exact hkey)
  · simp only [if_neg hd] at hinv ⊢
    obtain ⟨hnonempty, hbuckets⟩ := hinv
    simp only [lift, bind_tc_ok]
    have hlen : (alloc.vec.Vec.len index.slots).val ≠ 0 := by
      change index.slots.val.length ≠ 0
      omega
    apply spec_bind (UScalar.rem_spec _ hlen)
    intro bucket hbucket
    have hb : bucket.val = hashBucket key index.slots.val.length := hbucket
    have hlt : bucket.val < index.slots.val.length := by
      rw [hb]
      exact Nat.mod_lt _ hnonempty
    obtain ⟨code, chain, hslot, hchain, hcover⟩ := hbuckets bucket.val hlt
    apply spec_bind (read_at_spec _ _ _ hslot)
    intro c hc
    simp only [hc]
    apply spec_mono (lookup_loop_spec index.keys index.next key code chain hchain)
    intro out hout
    cases out with
    | none =>
      intro hm
      obtain ⟨i, hi⟩ := hcover key hm hb.symm
      exact findInChain_none hout.symm i hi
    | some i =>
      exact hchain.key_at (findInChain_some hout.symm)


private theorem BucketChain.code_bound {keys : List I32} {links : List Usize}
    {code : Usize} {chain : List (Usize × I32)} (h : BucketChain keys links code chain) :
    code.val ≤ keys.length := by
  cases h with
  | empty => exact Nat.zero_le _
  | link hc hk _ _ _ =>
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hk
    omega

private theorem BucketChain.append {keys : List I32} {links : List Usize}
    {code : Usize} {chain : List (Usize × I32)} (h : BucketChain keys links code chain)
    (key : I32) (next : Usize) :
    BucketChain (keys ++ [key]) (links ++ [next]) code chain := by
  induction h with
  | empty => exact .empty
  | link hc hk hl hn _ ih =>
    refine .link hc ?_ ?_ hn ih
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).choose, hk]
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hl).choose, hl]

theorem densePos_eq (x : I32) (hx : 0 ≤ x.val) :
    (IScalar.hcast .Usize x).val = x.val.toNat := by
  have hb : x.val ≤ UScalar.max .Usize := by scalar_tac
  have h := IScalar.hcast_inBounds_spec .Usize x ⟨hx, hb⟩
  change (ok (IScalar.hcast .Usize x)) ⦃ y => (y.val : Int) = x.val ⦄ at h
  have he := (spec_ok _).mp h
  omega

private theorem dense_insert (index : KeyIndex) (key : I32) (keys : alloc.vec.Vec I32)
    (hkeys : keys.val = index.keys.val ++ [key]) (hrep : DenseIndex index)
    (hnonneg : 0 ≤ key.val)
    (hpos : (IScalar.hcast .Usize key).val < index.slots.val.length) :
    DenseIndex { index with keys := keys, slots := index.slots.set (IScalar.hcast .Usize key) (alloc.vec.Vec.len keys) } := by
  let pos := (IScalar.hcast .Usize key).val
  let code := alloc.vec.Vec.len keys
  have hcode : code.val = index.keys.val.length + 1 := by
    change keys.val.length = _
    simp [hkeys]
  have hcode0 : code ≠ 0#usize := by
    intro h
    have : code.val = 0 := by rw [h]; rfl
    omega
  obtain ⟨hdom, hslot⟩ := hrep
  unfold DenseIndex
  constructor
  · intro k hk
    change k ∈ keys.val at hk
    rw [hkeys, List.mem_append, List.mem_singleton] at hk
    change 0 ≤ k.val ∧ (IScalar.hcast .Usize k).val < (index.slots.val.set pos code).length
    rw [List.length_set]
    rcases hk with hk | rfl
    · exact hdom k hk
    · exact ⟨hnonneg, hpos⟩
  · intro k hk entry hentry
    change (index.slots.val.set pos code)[(IScalar.hcast .Usize k).val]? = some entry at hentry
    by_cases he : pos = (IScalar.hcast .Usize k).val
    · have hk' : k = key := by
        change (IScalar.hcast .Usize key).val = (IScalar.hcast .Usize k).val at he
        rw [densePos_eq key hnonneg, densePos_eq k hk] at he
        apply IScalar.eq_of_val_eq
        omega
      subst k
      rw [List.getElem?_set, if_pos rfl, if_pos hpos] at hentry
      have h := Option.some.inj hentry
      subst entry
      rw [if_neg hcode0]
      refine ⟨alloc.vec.Vec.len index.keys, hcode, ?_⟩
      change keys.val[index.keys.val.length]? = some key
      simp [hkeys]
    · rw [List.getElem?_set_ne he] at hentry
      have hold := hslot k hk entry hentry
      split
      · next hzero =>
        rw [if_pos hzero] at hold
        intro hm
        change k ∈ keys.val at hm
        rw [hkeys, List.mem_append, List.mem_singleton] at hm
        exact hm.elim hold (fun e => he (by rw [e]))
      · next hzero =>
        rw [if_neg hzero] at hold
        obtain ⟨i, hi, hiKey⟩ := hold
        refine ⟨i, hi, ?_⟩
        change keys.val[i.val]? = some k
        rw [hkeys, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hiKey).choose, hiKey]

private theorem sparse_insert (index : KeyIndex) (key : I32)
    (keys : alloc.vec.Vec I32) (next : alloc.vec.Vec Usize) (bucket old : Usize)
    (hkeys : keys.val = index.keys.val ++ [key])
    (hnext : next.val = index.next.val ++ [old])
    (hnextLen : index.next.val.length = index.keys.val.length)
    (hb : bucket.val = hashBucket key index.slots.val.length)
    (hold : index.slots.val[bucket.val]? = some old) (hrep : SparseIndex index) :
    SparseIndex { keys := keys, next := next, slots := index.slots.set bucket (alloc.vec.Vec.len keys), dense := false } := by
  let code := alloc.vec.Vec.len keys
  let ordinal := alloc.vec.Vec.len index.keys
  have hcode : code.val = ordinal.val + 1 := by
    change keys.val.length = index.keys.val.length + 1
    simp [hkeys]
  obtain ⟨h0, hchains⟩ := hrep
  unfold SparseIndex
  change 0 < (index.slots.val.set bucket.val code).length ∧
    ∀ b < (index.slots.val.set bucket.val code).length, _
  rw [List.length_set]
  refine ⟨h0, ?_⟩
  intro b hb'
  obtain ⟨c, chain, hslot, hc, hcover⟩ := hchains b hb'
  by_cases he : bucket.val = b
  · subst b
    have h : c = old := Option.some.inj (hslot.symm.trans hold)
    subst c
    refine ⟨code, (ordinal, key) :: chain, ?_, ?_, ?_⟩
    · change (index.slots.val.set bucket.val code)[bucket.val]? = some code
      rw [List.getElem?_set, if_pos rfl, if_pos hb']
    · apply BucketChain.link hcode
      · change keys.val[index.keys.val.length]? = some key
        simp [hkeys]
      · change next.val[index.keys.val.length]? = some old
        simp [hnext, hnextLen]
      · have hle := hc.code_bound
        change code.val = index.keys.val.length + 1 at hcode
        omega
      · rw [hkeys, hnext]
        exact hc.append key old
    · intro k hm hbucket
      change k ∈ keys.val at hm
      rw [hkeys, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · change hashBucket k (index.slots.val.set bucket.val code).length = bucket.val at hbucket
        rw [List.length_set] at hbucket
        obtain ⟨i, hi⟩ := hcover k hm hbucket
        exact ⟨i, List.mem_cons_of_mem _ hi⟩
      · exact ⟨ordinal, List.mem_cons_self⟩
  · refine ⟨c, chain, ?_, ?_, ?_⟩
    · change (index.slots.val.set bucket.val code)[b]? = some c
      rw [List.getElem?_set_ne he, hslot]
    · rw [hkeys, hnext]
      exact hc.append key old
    · intro k hm hbucket
      change k ∈ keys.val at hm
      change hashBucket k (index.slots.val.set bucket.val code).length = b at hbucket
      rw [List.length_set] at hbucket
      rw [hkeys, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact hcover k hm hbucket
      · exact (he (hb.trans hbucket)).elim


/-- Insertion preserves the index representation and adds exactly one ordinal
for a previously unseen key. The slot vector is updated in place. -/
theorem insert_spec (index : KeyIndex) (key : I32) (hrep : ValidIndex index)
    (hspace : index.keys.val.length < Usize.max)
    (hlinks : index.dense = false → index.next.val.length = index.keys.val.length)
    (hfit : index.dense = true →
      0 ≤ key.val ∧ (IScalar.hcast .Usize key).val < index.slots.val.length) :
    index.insert key ⦃ out =>
      ValidIndex out ∧ out.dense = index.dense ∧ out.slots.val.length = index.slots.val.length ∧
      (out.dense = false → out.next.val.length = out.keys.val.length) ∧
      out.keys.val = if key ∈ index.keys.val then index.keys.val else index.keys.val ++ [key] ⦄ := by
  unfold KeyIndex.insert
  apply spec_bind (lookup_spec index key hrep)
  intro out hout
  cases out with
  | some i =>
    have hm : key ∈ index.keys.val := List.mem_iff_getElem?.mpr ⟨i.val, hout⟩
    exact (spec_ok _).mpr ⟨hrep, rfl, rfl, hlinks, by rw [if_pos hm]⟩
  | none =>
    have hmiss : key ∉ index.keys.val := hout
    apply spec_bind (alloc.vec.Vec.push_spec _ _ hspace)
    intro keys hkeys
    by_cases hd : index.dense = true
    · simp only [hd, if_true, lift, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index]
      obtain ⟨hnonneg, hpos⟩ := hfit hd
      apply spec_bind (alloc.vec.Vec.index_mut_usize_spec index.slots (IScalar.hcast .Usize key) hpos)
      rintro ⟨x, setSlot⟩ hs
      change x = _ ∧ setSlot = _ at hs
      simp only [hs.2]
      refine ⟨?_, rfl, ?_, ?_, by rw [if_neg hmiss]; exact hkeys⟩
      · unfold ValidIndex at *
        simp only [hd, if_true] at hrep ⊢
        exact dense_insert index key keys hkeys hrep hnonneg hpos
      · exact alloc.vec.Vec.set_length _ _ _
      · intro hn
        simp at hn
    · have hd' : index.dense = false := Bool.eq_false_of_not_eq_true hd
      simp only [if_neg hd, lift, bind_tc_ok]
      have hrep' : SparseIndex index := by simpa only [ValidIndex, if_neg hd] using hrep
      have hlen : (alloc.vec.Vec.len index.slots).val ≠ 0 := Nat.ne_of_gt hrep'.1
      apply spec_bind (UScalar.rem_spec _ hlen)
      intro bucket hb
      have hb' : bucket.val = hashBucket key index.slots.val.length := hb
      have hlt : bucket.val < index.slots.val.length := by
        rw [hb']
        exact Nat.mod_lt _ hrep'.1
      apply spec_bind (read_at_spec index.slots bucket _ (List.getElem?_eq_getElem hlt))
      intro old hold
      have hread : index.slots.val[bucket.val]? = some old := by
        rw [hold]
        exact List.getElem?_eq_getElem hlt
      have hlinks' := hlinks hd'
      apply spec_bind (alloc.vec.Vec.push_spec index.next old (hlinks' ▸ hspace))
      intro next hnext
      simp only [alloc.vec.Vec.index_mut_slice_index]
      apply spec_bind (alloc.vec.Vec.index_mut_usize_spec index.slots bucket hlt)
      rintro ⟨x, setSlot⟩ hs
      change x = _ ∧ setSlot = _ at hs
      simp only [hs.2]
      refine ⟨?_, hd'.symm, alloc.vec.Vec.set_length _ _ _, ?_, by rw [if_neg hmiss]; exact hkeys⟩
      · exact sparse_insert index key keys next bucket old hkeys hnext hlinks' hb' hread hrep'
      · intro _
        simp [hkeys, hnext, hlinks']


/-- A nonzero dense-table size covers every key in the seed relation. -/
theorem dense_size_spec (rows : alloc.vec.Vec (I32 × I32)) :
    dense_size rows ⦃ size => size ≠ 0#usize → ∀ row ∈ rows.val,
      0 ≤ row.1.val ∧ (IScalar.hcast .Usize row.1).val < size.val ⦄ := by
  have hloopspec :
      dense_size_loop ⟨0#usize, alloc.vec.Vec.len rows⟩ rows true 0#i32
      ⦃ (suitable : Bool) (largest : I32) => 0 ≤ largest.val ∧
        (suitable = true → ∀ row ∈ rows.val, 0 ≤ row.1.val ∧ row.1.val ≤ largest.val) ⦄ := by
    unfold dense_size_loop
    apply loop.spec_decr_nat
      (measure := fun (it, _, _) => it.end.val - it.start.val)
      (inv := fun (it, suitable, largest) =>
        it.end.val = rows.val.length ∧ it.start.val ≤ it.end.val ∧ 0 ≤ largest.val ∧
        (suitable = true → ∀ row ∈ rows.val.take it.start.val,
          0 ≤ row.1.val ∧ row.1.val ≤ largest.val))
    · rintro ⟨it, suitable, largest⟩ ⟨hend, hstart, hn, hrows⟩
      unfold dense_size_loop.body
      by_cases hlt : it.start.val < it.end.val
      · apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
        rintro ⟨opt, next⟩ h
        change opt = some it.start ∧ next.start.val = it.start.val + 1 ∧ next.end = it.end at h
        rcases h with ⟨hopt, hnext, hnextEnd⟩
        simp only [hopt, alloc.vec.Vec.index_slice_index]
        have hi : it.start.val < rows.val.length := hend ▸ hlt
        apply spec_bind (alloc.vec.Vec.index_usize_spec rows it.start hi)
        rintro ⟨key, payload⟩ hrow
        have hstep : (rows.val.take next.start.val) = rows.val.take it.start.val ++ [(key, payload)] := by
          rw [hnext, List.take_succ_eq_append_getElem hi, hrow]
        have hd : next.end.val - next.start.val < it.end.val - it.start.val := by
          rw [hnextEnd, hnext]
          omega
        have hb : next.start.val ≤ next.end.val := by rw [hnextEnd, hnext]; omega
        have he : next.end.val = rows.val.length := hnextEnd ▸ hend
        change WP.spec (if key < 0#i32 then ok (cont (next, false, largest))
          else if key ≥ DENSE_LIMIT then ok (cont (next, false, largest))
          else if key > largest then ok (cont (next, suitable, key))
          else ok (cont (next, suitable, largest))) _
        split
        · exact (spec_ok _).mpr ⟨⟨he, hb, hn, by simp⟩, hd⟩
        · next hk =>
          have hkn : 0 ≤ key.val := by change ¬ key.val < 0 at hk; omega
          split
          · exact (spec_ok _).mpr ⟨⟨he, hb, hn, by simp⟩, hd⟩
          · split
            · next hlarge =>
              have hl : largest.val < key.val := hlarge
              apply (spec_ok _).mpr
              refine ⟨⟨he, hb, hkn, ?_⟩, hd⟩
              intro hs row hr
              rw [hstep, List.mem_append, List.mem_singleton] at hr
              rcases hr with hr | rfl
              · obtain ⟨h0, hle⟩ := hrows hs row hr
                exact ⟨h0, le_trans hle (le_of_lt hl)⟩
              · exact ⟨hkn, le_rfl⟩
            · next hlarge =>
              have hl : key.val ≤ largest.val := by change ¬ largest.val < key.val at hlarge; omega
              apply (spec_ok _).mpr
              refine ⟨⟨he, hb, hn, ?_⟩, hd⟩
              intro hs row hr
              rw [hstep, List.mem_append, List.mem_singleton] at hr
              exact hr.elim (hrows hs row) (fun h => h ▸ ⟨hkn, hl⟩)
      · apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
        rintro ⟨opt, next⟩ h
        change opt = none ∧ next = it at h
        simp only [h.1]
        have hi : it.start.val = rows.val.length := by omega
        rw [hi, List.take_length] at hrows
        exact ⟨hn, hrows⟩
    · exact ⟨rfl, Nat.zero_le _, Int.le_refl _, by simp⟩
  unfold dense_size
  apply spec_bind hloopspec
  rintro ⟨suitable, largest⟩ h
  change 0 ≤ largest.val ∧ (_ → _) at h
  obtain ⟨hn, hrows⟩ := h
  cases suitable
  · exact (spec_ok _).mpr (fun he => (he rfl).elim)
  · simp only [lift, bind_tc_ok]
    have hc := densePos_eq largest hn
    have hcap : (IScalar.hcast .Usize largest).val + (1#usize).val ≤ UScalar.max .Usize := by
      rw [hc]
      scalar_tac
    apply spec_mono (UScalar.add_spec hcap)
    intro size hsize _ row hrow
    obtain ⟨h0, hle⟩ := hrows rfl row hrow
    refine ⟨h0, ?_⟩
    change size.val = (IScalar.hcast .Usize largest).val + 1 at hsize
    rw [densePos_eq row.1 h0, hsize, hc]
    omega


/-- The completed seed index has exactly the keys represented in the seed rows. -/
def IndexFor (rows : List (I32 × I32)) (index : KeyIndex) : Prop :=
  ValidIndex index ∧ index.keys.val.length ≤ rows.length ∧ index.keys.val.Nodup ∧
  ∀ key, key ∈ index.keys.val ↔ ∃ row ∈ rows, row.1 = key

private theorem new_loop_spec (rows : alloc.vec.Vec (I32 × I32)) (size : Usize) (dense : Bool)
    (slots : alloc.vec.Vec Usize) (hslots : slots.val = List.replicate size.val 0#usize)
    (hsize : 0 < size.val) (hlen : rows.val.length ≤ Usize.max)
    (hfit : dense = true → ∀ row ∈ rows.val, 0 ≤ row.1.val ∧
      (IScalar.hcast .Usize row.1).val < size.val) :
    KeyIndex.new_loop ⟨0#usize, alloc.vec.Vec.len rows⟩ rows
      ⟨alloc.vec.Vec.new I32, slots, alloc.vec.Vec.new Usize, dense⟩
      ⦃ index => IndexFor rows.val index ⦄ := by
  unfold KeyIndex.new_loop
  apply loop.spec_decr_nat
    (measure := fun (it, _) => it.end.val - it.start.val)
    (inv := fun (it, index) => it.end.val = rows.val.length ∧ it.start.val ≤ it.end.val ∧
      index.dense = dense ∧ index.slots.val.length = size.val ∧
      (index.dense = false → index.next.val.length = index.keys.val.length) ∧
      ValidIndex index ∧ index.keys.val.length ≤ it.start.val ∧ index.keys.val.Nodup ∧
      ∀ key, key ∈ index.keys.val ↔ ∃ row ∈ rows.val.take it.start.val, row.1 = key)
  · rintro ⟨it, index⟩ ⟨hend, hstart, hdense, hsize', hlinks, hrep, hbound, hnodup, hkeys⟩
    unfold KeyIndex.new_loop.body
    by_cases hlt : it.start.val < it.end.val
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
      rintro ⟨opt, next⟩ h
      change opt = some it.start ∧ next.start.val = it.start.val + 1 ∧ next.end = it.end at h
      rcases h with ⟨hopt, hnext, hnextEnd⟩
      simp only [hopt, alloc.vec.Vec.index_slice_index]
      have hi : it.start.val < rows.val.length := hend ▸ hlt
      apply spec_bind (alloc.vec.Vec.index_usize_spec rows it.start hi)
      rintro ⟨key, payload⟩ hrow
      have hrowMem : (key, payload) ∈ rows.val := hrow ▸ List.getElem_mem _
      have hstep : rows.val.take next.start.val = rows.val.take it.start.val ++ [(key, payload)] := by
        rw [hnext, List.take_succ_eq_append_getElem hi, ← hrow]
      apply spec_bind (insert_spec index key hrep (by omega) hlinks (by
        intro hd
        obtain ⟨h0, hpos⟩ := hfit (hdense.symm.trans hd) _ hrowMem
        exact ⟨h0, hsize' ▸ hpos⟩))
      intro index' hindex
      obtain ⟨hrep', hd', hsz, hlinks', hks⟩ := hindex
      apply (spec_ok _).mpr
      have hbd : index'.keys.val.length ≤ next.start.val := by
        rw [hks, hnext]
        split
        · omega
        · rw [List.length_append, List.length_singleton]
          omega
      have hnodup' : index'.keys.val.Nodup := by
        rw [hks]
        split
        · exact hnodup
        · next hk =>
          refine List.nodup_append.mpr ⟨hnodup, by simp, ?_⟩
          intro a ha b hb
          rw [List.mem_singleton] at hb
          subst b
          exact fun h => hk (h ▸ ha)
      have hm : ∀ k, k ∈ index'.keys.val ↔ k ∈ index.keys.val ∨ key = k := by
        intro k
        rw [hks]
        split
        · next hk => exact ⟨Or.inl, fun h => h.elim id (fun he => he ▸ hk)⟩
        · simp [eq_comm]
      refine ⟨⟨by rw [hnextEnd, hend], by rw [hnextEnd, hnext]; omega,
        hd'.trans hdense, hsz.trans hsize', hlinks', hrep', hbd, hnodup', ?_⟩, ?_⟩
      · intro k
        rw [hm, hkeys, hstep]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (⟨r, hr, he⟩ | he)
          · exact ⟨r, Or.inl hr, he⟩
          · exact ⟨(key, payload), Or.inr rfl, he⟩
        · rintro ⟨r, hr | rfl, he⟩
          · exact Or.inl ⟨r, hr, he⟩
          · exact Or.inr he
      · dsimp
        rw [hnextEnd, hnext]
        omega
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
      rintro ⟨opt, next⟩ h
      change opt = none ∧ next = it at h
      simp only [h.1]
      apply (spec_ok _).mpr
      have he : it.start.val = rows.val.length := by omega
      rw [he, List.take_length] at hkeys
      exact ⟨hrep, by omega, hnodup, hkeys⟩
  · refine ⟨rfl, Nat.zero_le _, rfl, by simp [hslots], by simp, ?_, Nat.zero_le _, by simp, by simp⟩
    unfold ValidIndex
    cases dense
    · change 0 < slots.val.length ∧ _
      refine ⟨by simpa [hslots] using hsize, ?_⟩
      intro b hb
      refine ⟨0#usize, [], ?_, .empty, by simp⟩
      rw [hslots] at hb ⊢
      simp at hb
      simp [hb]
    · change DenseIndex _
      unfold DenseIndex
      refine ⟨by simp, ?_⟩
      intro key _ code hc
      change slots.val[(IScalar.hcast .Usize key).val]? = some code at hc
      rw [hslots, List.getElem?_replicate] at hc
      split at hc <;> simp_all

/-- Construction terminates, and both direct and sparse tables implement
the seed-key relation. -/
theorem new_spec (rows : alloc.vec.Vec (I32 × I32)) :
    KeyIndex.new rows ⦃ index => IndexFor rows.val index ⦄ := by
  unfold KeyIndex.new
  apply spec_bind (dense_size_spec rows)
  intro direct hdir
  by_cases hd : direct > 0#usize
  · simp only [if_pos hd, bind_tc_ok]
    apply spec_bind (filled_spec direct 0#usize)
    intro slots hs
    have hp : 0 < direct.val := hd
    have hn : direct ≠ 0#usize := by
      intro he
      rw [he] at hp
      exact (Nat.lt_irrefl 0) hp
    have h := new_loop_spec rows direct true slots hs hp rows.property
      (fun _ => hdir hn)
    simpa only [hd, decide_true] using h
  · rw [if_neg hd]
    by_cases hr : alloc.vec.Vec.len rows > 0#usize
    · simp only [if_pos hr, bind_tc_ok]
      apply spec_bind (filled_spec (alloc.vec.Vec.len rows) 0#usize)
      intro slots hs
      have h := new_loop_spec rows (alloc.vec.Vec.len rows) false slots hs hr rows.property
        (by simp)
      simpa only [hd, decide_false] using h
    · simp only [if_neg hr, bind_tc_ok]
      apply spec_bind (filled_spec 1#usize 0#usize)
      intro slots hs
      have h := new_loop_spec rows 1#usize false slots hs (by decide) rows.property (by simp)
      simpa only [hd, decide_false] using h


/-- The ordinal assigned to the key in the index's array of distinct keys. -/
def keyOrdinal (index : KeyIndex) (key : I32) : Option Usize :=
  if key ∈ index.keys.val then
    some (UScalar.ofNatCore (index.keys.val.idxOf key)
      (Nat.lt_of_le_of_lt (Nat.le_trans List.idxOf_le_length index.keys.property)
        (by rw [← UScalar.max_USize_eq, UScalar.max]; have hp : 0 < (2 : Nat) ^ UScalarTy.numBits .Usize := Nat.pow_pos (by decide); omega)))
  else none

theorem lookup_ordinal_spec (index : KeyIndex) (key : I32)
    (hrep : ValidIndex index) (hnodup : index.keys.val.Nodup) :
    index.lookup key ⦃ out => out = keyOrdinal index key ⦄ := by
  apply spec_mono (lookup_spec index key hrep)
  intro out h
  cases out with
  | none =>
    exact (if_neg h).symm
  | some ord =>
    have hm : key ∈ index.keys.val := List.mem_iff_getElem?.mpr ⟨ord.val, h⟩
    unfold keyOrdinal
    rw [if_pos hm]
    apply congrArg some
    apply UScalar.eq_of_val_eq
    rw [UScalar.ofNatCore_val_eq]
    obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp h
    obtain ⟨hj, hidx⟩ := List.getElem?_eq_some_iff.mp (List.getElem?_idxOf hm)
    exact (hnodup.getElem_inj_iff (hi := hi) (hj := hj)).mp (hget.trans hidx.symm)

end JoblightCompactRowQ46_optimized
