import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Auxs.Scan

open Aeneas Aeneas.Std Result
open joblight_optimized_compact_q61

namespace JoblightCompactRowQ61_optimized

open optimized.index
open alloc.vec (Vec)

/-- One-based links in a hash bucket. The descending link codes bound the search. -/
inductive KeyChain (keys : List I32) (next : List Usize) : Usize → List I32 → Prop
  | nil : KeyChain keys next 0#usize []
  | cons {code tail : Usize} {key : I32} {rest : List I32} :
    0 < code.val → tail.val < code.val →
    keys[code.val - 1]? = some key → next[code.val - 1]? = some tail →
    KeyChain keys next tail rest → KeyChain keys next code (key :: rest)

theorem KeyChain.append_vectors {keys : List I32} {next : List Usize}
    {code : Usize} {entries : List I32} (hc : KeyChain keys next code entries)
    (newKeys : List I32) (newNext : List Usize) :
    KeyChain (keys ++ newKeys) (next ++ newNext) code entries := by
  induction hc with
  | nil => exact .nil
  | cons hp hlt hk hn _ ih =>
    have hkb := List.getElem?_eq_some_iff.mp hk
    have hnb := List.getElem?_eq_some_iff.mp hn
    exact .cons hp hlt
      ((List.getElem?_append_left hkb.1).trans hk)
      ((List.getElem?_append_left hnb.1).trans hn) ih

def LookupPost (keys : List I32) (key : I32) (present : Prop) (res : Option Usize) : Prop :=
  match res with
  | none => ¬ present
  | some i => keys[i.val]? = some key

theorem lookup_chain_spec (keys : Vec I32) (next : Vec Usize) (key : I32)
    (code : Usize) (entries : List I32) (linked : KeyChain keys.val next.val code entries) :
    KeyIndex.lookup_loop keys next key code none true ⦃ result =>
      LookupPost keys.val key (key ∈ entries) result ⦄ := by
  unfold KeyIndex.lookup_loop
  apply loop.spec_decr_nat
    (measure := fun (c, _, search) => c.val + search.toNat)
    (inv := fun (c, result, search) =>
      if search then result = none ∧ ∃ es, KeyChain keys.val next.val c es ∧ (key ∈ es ↔ key ∈ entries)
      else LookupPost keys.val key (key ∈ entries) result)
  · intro ⟨c, result, search⟩ h
    cases search
    · simpa [KeyIndex.lookup_loop.body, WP.spec_ok] using h
    · simp only [if_true] at h
      obtain ⟨hres, es, hchain, hpresent⟩ := h
      cases hchain with
      | nil =>
        have hnot : key ∉ entries := fun hm => List.not_mem_nil (hpresent.mpr hm)
        simp [KeyIndex.lookup_loop.body, WP.spec_ok, LookupPost, hnot, hres]
      | @cons c tail k rest hc htail hk hn hrest =>
        have hcz : c ≠ 0#usize := by intro he; simp [he] at hc
        have hb := (List.getElem?_eq_some_iff.mp hk).1
        have hnb := (List.getElem?_eq_some_iff.mp hn).1
        have htest : (c != 0#usize) = true := bne_iff_ne.mpr hcz
        simp only [KeyIndex.lookup_loop.body, if_true, htest, Vec.index_slice_index]
        step
        step
        have hor : ordinal.val = c.val - 1 := by scalar_tac
        have hkey : (↑keys : List I32)[c.val - 1]? = some k := hk
        have hv : i = k := by
          apply Option.some.inj
          rw [i_post, ← List.getElem?_eq_getElem (by scalar_tac : ordinal.val < keys.val.length)]
          simpa only [hor] using hkey
        subst k
        split
        · rename_i he
          simp only [WP.spec_ok]
          refine ⟨?_, by simp⟩
          simpa only [Bool.false_eq_true, if_false, LookupPost, hor, he] using hk
        · rename_i hne
          step
          have hlink : code1 = tail := by
            apply Option.some.inj
            rw [code1_post, ← List.getElem?_eq_getElem (by scalar_tac : ordinal.val < next.val.length)]
            simpa only [hor] using hn
          subst tail
          refine ⟨?_, by simpa using htail⟩
          simp only [if_true]
          refine ⟨hres, rest, hrest, ?_⟩
          simpa [Ne.symm hne] using hpresent
  · exact ⟨rfl, entries, linked, Iff.rfl⟩

def hashPosition (key : I32) (slots : Nat) : Nat :=
  (UScalar.cast .Usize (IScalar.hcast .U32 key)).val % slots

def DenseFits (slots : Nat) (key : I32) : Prop :=
  0 ≤ key.val ∧ key.val.toNat < slots

/-- Direct slots address nonnegative keys and store one-based key ordinals. -/
structure DenseIndex (idx : KeyIndex) : Prop where
  fits : ∀ key ∈ idx.keys.val, DenseFits idx.slots.val.length key
  slot : ∀ key, DenseFits idx.slots.val.length key →
    ∃ code : Usize, idx.slots.val[key.val.toNat]? = some code ∧
      (if code.val = 0 then key ∉ idx.keys.val
       else idx.keys.val[code.val - 1]? = some key)

/-- Each bucket covers every stored key assigned to that bucket. -/
structure HashIndex (idx : KeyIndex) : Prop where
  nonempty : 0 < idx.slots.val.length
  next_length : idx.next.val.length = idx.keys.val.length
  chain : ∀ b < idx.slots.val.length, ∃ code entries,
    idx.slots.val[b]? = some code ∧ KeyChain idx.keys.val idx.next.val code entries ∧
      ∀ key ∈ idx.keys.val, hashPosition key idx.slots.val.length = b → key ∈ entries

def ValidIndex (idx : KeyIndex) : Prop :=
  idx.keys.val.Nodup ∧ if idx.dense then DenseIndex idx else HashIndex idx

theorem lookup_spec (idx : KeyIndex) (key : I32) (hinv : ValidIndex idx) :
    idx.lookup key ⦃ result => LookupPost idx.keys.val key (key ∈ idx.keys.val) result ⦄ := by
  obtain ⟨_, hidx⟩ := hinv
  unfold KeyIndex.lookup
  split
  · rename_i hd
    have hs : DenseIndex idx := by simpa only [hd, if_true] using hidx
    split
    · rename_i hneg
      simp only [WP.spec_ok, LookupPost]
      intro hm
      have := (hs.fits _ hm).1
      scalar_tac
    · rename_i hnonneg
      have hnn : 0 ≤ key.val := by scalar_tac
      step with IScalar.hcast_inBounds_spec
      have hp : position.val = key.val.toNat := by omega
      split
      · rename_i hlarge
        simp only [WP.spec_ok, LookupPost]
        intro hm
        have := (hs.fits _ hm).2
        scalar_tac
      · rename_i hsmall
        have hb : key.val.toNat < idx.slots.val.length := by scalar_tac
        obtain ⟨slotCode, hslot, hkey⟩ := hs.slot key ⟨hnn, hb⟩
        step
        have he : code = slotCode := by
          apply Option.some.inj
          rw [code_post, ← List.getElem?_eq_getElem (by omega : position.val < idx.slots.val.length), hp]
          exact hslot
        subst slotCode
        split
        · rename_i hz
          have hz' : code.val = 0 := by scalar_tac
          simpa only [WP.spec_ok, LookupPost, hz', if_true] using hkey
        · rename_i hz
          have hn : code.val ≠ 0 := by scalar_tac
          step
          have hsub : i1.val = code.val - 1 := by scalar_tac
          simpa only [LookupPost, hsub, hn, if_false] using hkey
  · rename_i hd
    have hs : HashIndex idx := by simpa [hd] using hidx
    have hs0 := hs.nonempty
    simp only [lift, bind_tc_ok]
    step
    have hbucket : bucket.val = hashPosition key idx.slots.val.length := by
      simpa only [hashPosition, Vec.len_val, Vec.length] using bucket_post
    have hb : bucket.val < idx.slots.val.length := by
      rw [hbucket]
      exact Nat.mod_lt _ hs0
    obtain ⟨slotCode, es, hslot, hchain, hcover⟩ := hs.chain _ hb
    step
    have he : code = slotCode := by
      apply Option.some.inj
      rw [code_post, ← List.getElem?_eq_getElem hb]
      exact hslot
    subst slotCode
    apply WP.spec_mono (lookup_chain_spec _ _ _ _ _ hchain)
    intro result hr
    cases result
    · exact fun hm => hr (hcover key hm hbucket.symm)
    · exact hr

private theorem getElem?_snoc (xs : List α) (x : α) :
    (xs ++ [x])[xs.length]? = some x := by
  rw [List.getElem?_append_right (by rfl)]
  simp

theorem insert_spec (idx : KeyIndex) (key : I32) (hinv : ValidIndex idx)
    (hcap : idx.keys.val.length < Usize.max)
    (hfit : idx.dense = true → DenseFits idx.slots.val.length key) :
    idx.insert key ⦃ idx' =>
      ValidIndex idx' ∧ idx'.dense = idx.dense ∧
      idx'.slots.val.length = idx.slots.val.length ∧
      idx'.keys.val = if key ∈ idx.keys.val then idx.keys.val else idx.keys.val ++ [key] ⦄ := by
  unfold KeyIndex.insert
  step with lookup_spec
  split
  · have hnew : key ∉ idx.keys.val := by assumption
    step
    have hv : v.val = idx.keys.val ++ [key] := by assumption
    have hcode : v.len.val = idx.keys.val.length + 1 := by simp [hv]
    have hnodup : v.val.Nodup := by
      rw [hv, List.nodup_append]
      refine ⟨hinv.1, List.nodup_singleton _, ?_⟩
      intro x hx y hy he
      exact hnew ((he.trans (List.mem_singleton.mp hy)) ▸ hx)
    split
    · rename_i hd
      have hs : DenseIndex idx := by simpa [hd] using hinv.2
      obtain ⟨hpos, hb⟩ := hfit hd
      step with IScalar.hcast_inBounds_spec
      have hi : i.val = key.val.toNat := by omega
      have hib : i.val < idx.slots.val.length := hi ▸ hb
      step
      have heq : index_mut_back = idx.slots.set i := by assumption
      simp only [heq, hv, and_true, Vec.set_val_eq, List.length_set]
      refine ⟨hnodup, ?_⟩
      simp only [hd, if_true]
      constructor
      · simp only [Vec.set_val_eq, List.length_set, hv]
        intro x hx
        rw [List.mem_append, List.mem_singleton] at hx
        exact hx.elim (hs.fits _) (fun h => h.symm ▸ hfit hd)
      · simp only [Vec.set_val_eq, List.length_set, hv]
        intro x hx
        by_cases hxk : x = key
        · subst x
          refine ⟨v.len, ?_, ?_⟩
          · rw [← hi]; exact List.getElem?_set_self hib
          · rw [hcode, if_neg (by omega), Nat.add_sub_cancel]
            exact getElem?_snoc _ _
        · obtain ⟨previous, hprevious, hkey⟩ := hs.slot x hx
          have hxpos : 0 ≤ x.val := hx.1
          have hdiff : i.val ≠ x.val.toNat := by
            intro he
            apply hxk
            apply IScalar.eq_of_val_eq
            omega
          refine ⟨previous, (List.getElem?_set_ne hdiff).trans hprevious, ?_⟩
          by_cases hz : previous.val = 0
          · simp only [hz, if_true] at hkey ⊢
            simp [hkey, hxk]
          · simp only [hz, if_false] at hkey ⊢
            have hb' := (List.getElem?_eq_some_iff.mp hkey).1
            exact (List.getElem?_append_left hb').trans hkey
    · rename_i hd
      have hs : HashIndex idx := by simpa [hd] using hinv.2
      have hs0 := hs.nonempty
      have hn := hs.next_length
      simp only [lift, bind_tc_ok]
      step
      have hbucket : bucket.val = hashPosition key idx.slots.val.length := by
        simpa only [hashPosition, Vec.len_val, Vec.length] using bucket_post
      have hb : bucket.val < idx.slots.val.length := by
        rw [hbucket]
        exact Nat.mod_lt _ hs0
      step
      have hcap' : idx.next.val.length < Usize.max := by omega
      step
      step
      have hnext : v1.val = idx.next.val ++ [i3] := by assumption
      have heq : index_mut_back = idx.slots.set bucket := by assumption
      have hfalse : idx.dense = false := Bool.eq_false_iff.mpr hd
      simp only [heq, hv, and_true, Vec.set_val_eq, List.length_set, hfalse]
      refine ⟨hnodup, ?_⟩
      constructor
      · simpa only [KeyIndex.slots, Vec.set_val_eq, List.length_set] using hs0
      · simp only [hnext, hv, List.length_append,
          List.length_singleton, hn]
      simp only [Vec.set_val_eq,
        List.length_set, hv, hnext]
      intro b hbound
      obtain ⟨before, es, hslot, hc, hcover⟩ := hs.chain b hbound
      by_cases hb' : b = bucket.val
      · subst b
        have hbefore : before = i3 := by
          apply Option.some.inj
          rw [i3_post, ← List.getElem?_eq_getElem hb, hslot]
        subst before
        have htail : i3.val < v.len.val := by
          cases hc with
          | nil => simp [hcode]
          | cons hpos _ hk _ _ =>
            have := (List.getElem?_eq_some_iff.mp hk).1
            omega
        refine ⟨v.len, key :: es, List.getElem?_set_self hb, ?_, ?_⟩
        · refine .cons (by omega) htail ?_ ?_ (hc.append_vectors [key] [i3])
          · rw [hcode, Nat.add_sub_cancel]
            exact getElem?_snoc _ _
          · rw [hcode, Nat.add_sub_cancel, ← hn]
            exact getElem?_snoc _ _
        · intro x hx hxpos
          rw [List.mem_append, List.mem_singleton] at hx
          exact hx.elim (fun hm => List.mem_cons_of_mem _ (hcover _ hm hxpos))
            (fun he => he ▸ List.mem_cons_self)
      · refine ⟨before, es, (List.getElem?_set_ne (Ne.symm hb')).trans hslot,
          hc.append_vectors [key] [i3], ?_⟩
        intro x hx hxpos
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hcover _ hx hxpos
        · exact False.elim (hb' (hxpos.symm.trans hbucket.symm))
  · rename_i ordinal
    have hp : idx.keys.val[ordinal.val]? = some key := by assumption
    have hm := List.mem_iff_getElem?.mpr ⟨_, hp⟩
    simp [WP.spec_ok, hinv, hm]

theorem dense_size_spec (rows : Vec (I32 × I32)) :
    dense_size rows ⦃ size =>
      size.val > 0 → ∀ row ∈ rows.val, DenseFits size.val row.1 ⦄ := by
  have hloop : dense_size_loop ⟨0#usize, rows.len⟩ rows true 0#i32 ⦃ suitable largest =>
      suitable = true → 0 ≤ largest.val ∧ largest.val < 4194304 ∧
        ∀ row ∈ rows.val, DenseFits (largest.val.toNat + 1) row.1 ⦄ := by
    unfold dense_size_loop
    apply loop.spec_decr_nat
      (measure := fun (it, _, _) => it.end.val - it.start.val)
      (inv := fun (it, suitable, largest) =>
        it.end.val = rows.val.length ∧ it.start.val ≤ it.end.val ∧
        (suitable = true → 0 ≤ largest.val ∧ largest.val < 4194304 ∧
          ∀ row ∈ rows.val.take it.start.val, DenseFits (largest.val.toNat + 1) row.1))
    · intro ⟨it, suitable, largest⟩ ⟨hend, hle, hinv⟩
      unfold dense_size_loop.body
      by_cases h : it.start.val < it.end.val
      · step with core.iter.range.IteratorRange.next_Usize_some_spec
        simp only [r_post1]
        have hi : it.start.val < rows.val.length := by omega
        have hne := congrArg UScalar.val r_post3
        step
        have hrow := key_post
        have htake := List.take_succ_eq_append_getElem hi
        rw [← hrow] at htake
        split
        · simp only [WP.spec_ok]
          exact ⟨by omega, by omega, by simp, by omega⟩
        · rename_i hneg
          have hk0 : 0 ≤ key.val := by scalar_tac
          split
          · simp only [WP.spec_ok]
            exact ⟨by omega, by omega, by simp, by omega⟩
          · rename_i hlim
            have hkmax : key.val < 4194304 := by
              unfold DENSE_LIMIT at hlim
              scalar_tac
            split
            · rename_i hgt
              have hgt' : largest.val < key.val := by scalar_tac
              simp only [WP.spec_ok]
              refine ⟨by omega, by omega, ?_, by omega⟩
              intro hs
              obtain ⟨_, _, hh⟩ := hinv hs
              refine ⟨hk0, hkmax, ?_⟩
              rw [r_post2, htake]
              intro row hr
              rcases List.mem_append.mp hr with hm | hm
              · obtain ⟨hrow0, hrowmax⟩ := hh _ hm
                exact ⟨hrow0, by omega⟩
              · obtain rfl := List.mem_singleton.mp hm
                exact ⟨hk0, by change key.val.toNat < _; omega⟩
            · rename_i hle'
              have hle'' : key.val ≤ largest.val := by scalar_tac
              simp only [WP.spec_ok]
              refine ⟨by omega, by omega, ?_, by omega⟩
              intro hs
              obtain ⟨hl0, hlmax, hh⟩ := hinv hs
              refine ⟨hl0, hlmax, ?_⟩
              rw [r_post2, htake]
              intro row hr
              rcases List.mem_append.mp hr with hm | hm
              · exact hh _ hm
              · obtain rfl := List.mem_singleton.mp hm
                exact ⟨hk0, by change key.val.toNat < _; omega⟩
      · step with core.iter.range.IteratorRange.next_Usize_none_spec
        simp only [r_post1, WP.spec_ok]
        have he : it.start.val = rows.val.length := by omega
        simpa [he] using hinv
    · simp
  unfold dense_size
  step with hloop
  split
  · rename_i hs
    rename_i largest
    obtain ⟨hl0, hlmax, hrows⟩ := size_post hs
    step with IScalar.hcast_inBounds_spec
    have hp : i1.val = largest.val.toNat := by omega
    step
    have he : size.val = largest.val.toNat + 1 := by scalar_tac
    rw [he]
    apply hrows
    assumption
  · simp

theorem new_loop_spec (rows : Vec (I32 × I32)) (idx : KeyIndex)
    (hinv : ValidIndex idx) (hkeys : idx.keys.val = [])
    (hrows : ∀ row ∈ rows.val, idx.dense = true → DenseFits idx.slots.val.length row.1) :
    KeyIndex.new_loop ⟨0#usize, rows.len⟩ rows idx ⦃ result =>
      ValidIndex result ∧ result.keys.val.length ≤ rows.val.length ∧
      ∀ key, key ∈ result.keys.val ↔ ∃ id, (key, id) ∈ rows.val ⦄ := by
  unfold KeyIndex.new_loop
  apply loop.spec_decr_nat
    (measure := fun (it, _) => it.end.val - it.start.val)
    (inv := fun (it, current) => it.end.val = rows.val.length ∧ it.start.val ≤ it.end.val ∧
      ValidIndex current ∧ current.dense = idx.dense ∧
      current.slots.val.length = idx.slots.val.length ∧
      current.keys.val.length ≤ it.start.val ∧
      ∀ key, key ∈ current.keys.val ↔ ∃ id, (key, id) ∈ rows.val.take it.start.val)
  · intro ⟨it, current⟩ ⟨hend, hle, hv, hd, hslots, hlen, hmem⟩
    unfold KeyIndex.new_loop.body
    by_cases h : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec
      simp only [r_post1]
      have hi : it.start.val < rows.val.length := by omega
      have hne := congrArg UScalar.val r_post3
      step
      let row := rows.val[it.start.val]'hi
      have hkey : row.1 = i1 := (congrArg Prod.fst i1_post).symm
      have htake := List.take_succ_eq_append_getElem hi
      have hm : row ∈ rows.val := List.getElem_mem _
      have hc : current.keys.val.length < Usize.max := by
        have := rows.property
        omega
      have hf : current.dense = true → DenseFits current.slots.val.length i1 := by
        rw [hd, hslots, ← hkey]
        exact hrows row hm
      step with insert_spec current i1 hv hc hf
      have hmem' := index1_post4
      refine ⟨by omega, by omega, by assumption, by first | assumption | exact index1_post2.trans hd, by first | assumption | exact index1_post3.trans hslots, ?_, ?_, by omega⟩
      · rw [hmem', r_post2]
        split
        · omega
        · simp only [List.length_append, List.length_singleton]; omega
      · intro k
        rw [hmem', r_post2, htake]
        have hr : (∃ k', (k, k') ∈ rows.val.take it.start.val ++ [row]) ↔
            k ∈ current.keys.val ∨ k = i1 := by
          have he (k' : I32) : (k, k') = row ↔ k = i1 ∧ k' = row.2 := by
            rw [← hkey]
            cases row
            simp only [Prod.mk.injEq]
          simp only [List.mem_append, List.mem_singleton, exists_or, he, ← hmem k, exists_eq_right]
        rw [hr]
        split
        · rename_i hk
          constructor
          · exact Or.inl
          · rintro (hm | rfl)
            · exact hm
            · exact hk
        · simp only [List.mem_append, List.mem_singleton]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec
      simp only [r_post1, WP.spec_ok]
      have he : it.start.val = rows.val.length := by omega
      exact ⟨hv, by omega, by simpa [he] using hmem⟩
  · simp [hkeys, hinv]

theorem new_index_spec (rows : Vec (I32 × I32)) :
    KeyIndex.new rows ⦃ result =>
      ValidIndex result ∧ result.keys.val.length ≤ rows.val.length ∧
      ∀ key, key ∈ result.keys.val ↔ ∃ id, (key, id) ∈ rows.val ⦄ := by
  unfold KeyIndex.new
  step with dense_size_spec
  have hsize : (if direct > 0#usize then ok direct
    else if rows.len > 0#usize then ok rows.len else ok 1#usize) ⦃ size =>
      0 < size.val ∧ (0 < direct.val → size = direct) ⦄ := by
    split
    · rename_i hp
      exact WP.spec_ok _ |>.mpr ⟨by scalar_tac, fun _ => rfl⟩
    · rename_i hp
      have hz : ¬0 < direct.val := by scalar_tac
      split
      · rename_i hr
        exact WP.spec_ok _ |>.mpr ⟨by scalar_tac, fun h => False.elim (hz h)⟩
      · simp [WP.spec_ok, hz]
  step with hsize
  step with filled_spec
  have hlen : v.val.length = size.val := by simp [v_post]
  let init : KeyIndex := ⟨Vec.new I32, v, Vec.new Usize, decide (direct > 0#usize)⟩
  change KeyIndex.new_loop ⟨0#usize, rows.len⟩ rows init ⦃ _ ⦄
  refine new_loop_spec rows init ?_ rfl ?_
  · refine ⟨List.nodup_nil, ?_⟩
    unfold init
    split
    · refine ⟨by simp, ?_⟩
      intro key hf
      have hb : key.val.toNat < size.val := by simpa [DenseFits, hlen] using hf.2
      exact ⟨0#usize, by simp [v_post, hb], by simp⟩
    · refine ⟨by simpa [hlen] using size_post1, rfl, ?_⟩
      intro b hb
      have hb' : b < size.val := by simpa [hlen] using hb
      exact ⟨0#usize, [], by simp [v_post, hb'], .nil, by simp⟩
  · intro row hr hd
    have hp : 0 < direct.val := by
      have : direct > 0#usize := of_decide_eq_true hd
      scalar_tac
    simpa only [init, hlen, size_post2 hp] using direct_post hp row hr

end JoblightCompactRowQ61_optimized
