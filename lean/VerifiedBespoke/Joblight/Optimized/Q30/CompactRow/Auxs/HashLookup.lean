import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Generated

open Aeneas Aeneas.Std
open joblight_optimized_compact_q30
open optimized.index

namespace JoblightCompactRowQ30_optimized

/-- A bucket's one-based codes link to earlier insertions, ending at zero. -/
inductive BucketChain (keys : alloc.vec.Vec I32) (next : alloc.vec.Vec Usize) :
    Usize → List I32 → Prop
  | nil {code} (hz : code.val = 0) : BucketChain keys next code []
  | cons {code link key rest}
      (hnz : 0 < code.val)
      (hkey : keys.val[code.val - 1]? = some key)
      (hlink : next.val[code.val - 1]? = some link)
      (hdecr : link.val < code.val)
      (hrest : BucketChain keys next link rest) :
      BucketChain keys next code (key :: rest)

def LookupResult (keys : alloc.vec.Vec I32) (key : I32) (present : Prop) :
    Option Usize → Prop
  | none => ¬ present
  | some ordinal => keys.val[ordinal.val]? = some key

theorem lookup_chain (keys : alloc.vec.Vec I32) (next : alloc.vec.Vec Usize)
    (key : I32) (first : Usize) (bucket : List I32)
    (hchain : BucketChain keys next first bucket) :
    KeyIndex.lookup_loop keys next key first none true ⦃ found =>
      LookupResult keys key (key ∈ bucket) found ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun (code, found, searching) => if searching then
      found = none ∧ ∃ remaining, BucketChain keys next code remaining ∧
        (key ∈ remaining ↔ key ∈ bucket)
      else LookupResult keys key (key ∈ bucket) found)
    (measure := fun (code, _, searching) => if searching then code.val + 1 else 0)
  · rintro ⟨code, found, searching⟩ hstate
    cases searching with
    | false => exact hstate
    | true =>
      change found = none ∧ ∃ remaining, BucketChain keys next code remaining ∧
        (key ∈ remaining ↔ key ∈ bucket) at hstate
      obtain ⟨hf, remaining, hc, hm⟩ := hstate
      unfold KeyIndex.lookup_loop.body
      simp only [if_true, alloc.vec.Vec.index_slice_index, hf]
      cases hc with
      | nil hz =>
        have hzero : code = 0#usize := by scalar_tac
        have hnone : LookupResult keys key (key ∈ bucket) none :=
          fun h => List.not_mem_nil (hm.mpr h)
        simpa [hzero] using hnone
      | @cons _ link here tail hnz hkey hlink hdecr htail =>
        have hne : code ≠ 0#usize := by scalar_tac
        simp only [bne_iff_ne, if_pos hne]
        obtain ⟨hk, hkey'⟩ := List.getElem?_eq_some_iff.mp hkey
        obtain ⟨hl, hlink'⟩ := List.getElem?_eq_some_iff.mp hlink
        step as ⟨ordinal, hord⟩
        step as ⟨this, hthis⟩
        have heq : this = here := hthis.trans (by simpa only [hord] using hkey')
        split
        · rename_i hhit
          refine ⟨?_, ?_⟩
          · change keys.val[ordinal.val]? = some key
            rw [hord, ← hhit, heq]
            exact hkey
          · simp
        · rename_i hmiss
          step as ⟨link', hlink'val⟩
          have hlinkEq : link' = link := hlink'val.trans (by simpa only [hord] using hlink')
          simp only [hlinkEq, if_true]
          refine ⟨⟨tail, htail, ?_⟩, ?_⟩
          · rw [← hm, List.mem_cons]
            have hkne : key ≠ here := by intro he; exact hmiss (heq.trans he.symm)
            simp [hkne]
          · simpa
  · exact ⟨rfl, bucket, hchain, Iff.rfl⟩

def hashBucket (key : I32) (n : Nat) : Nat := (IScalar.hcast .U32 key).val % n

def HashIndex (index : KeyIndex) : Prop :=
  index.dense = false ∧ 0 < index.slots.val.length ∧
    index.keys.val.length = index.next.val.length ∧
    ∀ b < index.slots.val.length, ∃ code rows,
      index.slots.val[b]? = some code ∧ BucketChain index.keys index.next code rows ∧
      ∀ key, key ∈ rows ↔ key ∈ index.keys.val ∧ hashBucket key index.slots.val.length = b

theorem hash_lookup (index : KeyIndex) (key : I32) (h : HashIndex index) :
    index.lookup key ⦃ found => LookupResult index.keys key (key ∈ index.keys.val) found ⦄ := by
  obtain ⟨hd, hn, _, hchain⟩ := h
  unfold KeyIndex.lookup
  simp only [hd, Bool.false_eq_true, if_false, lift, bind_tc_ok, alloc.vec.Vec.index_slice_index]
  have hb : hashBucket key index.slots.val.length < index.slots.val.length := Nat.mod_lt _ hn
  obtain ⟨code, rows, hcode, hr, hm⟩ := hchain _ hb
  obtain ⟨_, hcode'⟩ := List.getElem?_eq_some_iff.mp hcode
  step as ⟨b, hb'⟩
  have hbval : b.val = hashBucket key index.slots.val.length := by
    simpa only [hashBucket, U32.cast_Usize_val_eq, alloc.vec.Vec.len_val] using hb'
  have hfit : b.val < index.slots.val.length := hbval ▸ hb
  step as ⟨c, hc⟩
  have hceq : c = code := hc.trans (by simpa only [hbval] using hcode')
  rw [hceq]
  apply WP.spec_mono (lookup_chain index.keys index.next key code rows hr)
  intro found hf
  cases found with
  | some _ => exact hf
  | none => exact fun hmem => hf ((hm key).mpr ⟨hmem, rfl⟩)

private theorem BucketChain.extend {keys keys' : alloc.vec.Vec I32} {next next' : alloc.vec.Vec Usize}
    {code : Usize} {rows : List I32} (h : BucketChain keys next code rows) (key : I32) (link : Usize)
    (hk : keys'.val = keys.val ++ [key]) (hn : next'.val = next.val ++ [link]) :
    BucketChain keys' next' code rows := by
  induction h with
  | nil hz => exact .nil hz
  | cons hz hkey hlink hdecr _ ih =>
    obtain ⟨hki, _⟩ := List.getElem?_eq_some_iff.mp hkey
    obtain ⟨hli, _⟩ := List.getElem?_eq_some_iff.mp hlink
    exact .cons hz (by simpa only [hk, List.getElem?_append_left hki] using hkey)
      (by simpa only [hn, List.getElem?_append_left hli] using hlink) hdecr ih

theorem hash_insert (index : KeyIndex) (key : I32) (h : HashIndex index)
    (hcap : index.keys.val.length < Usize.max) :
    index.insert key ⦃ result => HashIndex result ∧
      (result.keys.val = index.keys.val ∨
        (result.keys.val = index.keys.val ++ [key] ∧ key ∉ index.keys.val)) ∧
      ∀ x, x ∈ result.keys.val ↔ x ∈ index.keys.val ∨ x = key ⦄ := by
  obtain ⟨hd, hlen, hsame, hchain⟩ := h
  unfold KeyIndex.insert
  step with hash_lookup index key ⟨hd, hlen, hsame, hchain⟩ as ⟨found, hf⟩
  cases found with
  | some ord =>
    have hget : index.keys.val[ord.val]? = some key := hf
    obtain ⟨hord, heq⟩ := List.getElem?_eq_some_iff.mp hget
    have hmem : key ∈ index.keys.val := heq ▸ List.getElem_mem hord
    refine ⟨⟨hd, hlen, hsame, hchain⟩, Or.inl rfl, ?_⟩
    intro x
    exact ⟨Or.inl, fun hx => hx.elim id (fun e => e.symm ▸ hmem)⟩
  | none =>
    have hnot : key ∉ index.keys.val := hf
    have hnextCap : index.next.val.length < Usize.max := by omega
    simp only [hd, Bool.false_eq_true, if_false, lift, bind_tc_ok]
    step as ⟨keys', hkeys'⟩
    have hbucket : hashBucket key index.slots.val.length < index.slots.val.length := Nat.mod_lt _ hlen
    step as ⟨bucket, hbucket'⟩
    have hbval : bucket.val = hashBucket key index.slots.val.length := by
      simpa only [hashBucket, U32.cast_Usize_val_eq, alloc.vec.Vec.len_val] using hbucket'
    have hb : bucket.val < index.slots.val.length := hbval ▸ hbucket
    step as ⟨link, hlink⟩
    step as ⟨next', hnext'⟩
    step as ⟨_, write, _, hwrite⟩
    simp only [hwrite]
    let code := keys'.len
    let slots' := index.slots.set bucket code
    change HashIndex ⟨keys', slots', next', false⟩ ∧ _ ∧ _
    have hcode : code.val = index.keys.val.length + 1 := by
      simp [code, hkeys']
    have hslots : slots'.val.length = index.slots.val.length := by
      simp [slots', alloc.vec.Vec.set_val_eq]
    have hm : ∀ x, x ∈ keys'.val ↔ x ∈ index.keys.val ∨ x = key := by
      simp [hkeys']
    have hchainBound : ∀ (c : Usize) rows, BucketChain index.keys index.next c rows →
        c.val ≤ index.keys.val.length := by
      intro c rows hc
      cases hc with
      | nil hz => omega
      | cons hpos hkey =>
        have hki := (List.getElem?_eq_some_iff.mp hkey).1
        omega
    refine ⟨⟨rfl, by simpa [hslots] using hlen, by simp [hkeys', hnext', hsame], ?_⟩, Or.inr ⟨hkeys', hnot⟩, hm⟩
    intro b hb'
    have hbi : b < index.slots.val.length := by simpa only [hslots] using hb'
    obtain ⟨old, rows, hslot, hrows, hmem⟩ := hchain b hbi
    have hr' := hrows.extend key link hkeys' hnext'
    by_cases heq : bucket.val = b
    · have hold : old = link := by
        have hc := (List.getElem?_eq_some_iff.mp hslot).2
        exact (by simpa only [← heq] using hc.symm : old = index.slots.val[bucket.val]).trans hlink.symm
      subst old
      have htail : link.val < code.val := by have := hchainBound link rows hrows; omega
      have hkey' : keys'.val[code.val - 1]? = some key := by simp [hkeys', hcode]
      have hlink' : next'.val[code.val - 1]? = some link := by
        simp [hnext', hcode, hsame]
      refine ⟨code, key :: rows, ?_, .cons (by omega) hkey' hlink' htail hr', ?_⟩
      · simp [slots', alloc.vec.Vec.set_val_eq, heq, hbi]
      · intro x
        rw [List.mem_cons, hmem, hm, hslots]
        constructor
        · rintro (rfl | ⟨hx, hx'⟩)
          · exact ⟨Or.inr rfl, hbval.symm.trans heq⟩
          · exact ⟨Or.inl hx, hx'⟩
        · rintro ⟨hx | rfl, hxb⟩
          · exact Or.inr ⟨hx, hxb⟩
          · exact Or.inl rfl
    · refine ⟨old, rows, ?_, hr', ?_⟩
      · simpa only [slots', alloc.vec.Vec.set_val_eq, List.getElem?_set, if_neg heq] using hslot
      · intro x
        rw [hmem, hm, hslots]
        constructor
        · rintro ⟨hx, hxb⟩
          exact ⟨Or.inl hx, hxb⟩
        · rintro ⟨hx | rfl, hxb⟩
          · exact ⟨hx, hxb⟩
          · exact False.elim (heq (hbval.trans hxb))

theorem append_key_nodup {keys : List I32} {key : I32}
    (hn : keys.Nodup) (hf : key ∉ keys) : (keys ++ [key]).Nodup := by
  simp [List.nodup_append, hn]
  exact fun _ hx he => hf (IScalar.eq_of_val_eq he ▸ hx)

theorem hash_new_loop (rows : alloc.vec.Vec (I32 × I32)) (slots : alloc.vec.Vec Usize)
    (size : Nat) (hs : slots.val = List.replicate size 0#usize) (hp : 0 < size) :
    KeyIndex.new_loop ⟨0#usize, rows.len⟩ rows
      ⟨alloc.vec.Vec.new I32, slots, alloc.vec.Vec.new Usize, false⟩ ⦃ index =>
        HashIndex index ∧ index.keys.val.length ≤ rows.val.length ∧ index.keys.val.Nodup ∧
          ∀ key, key ∈ index.keys.val ↔ key ∈ rows.val.map Prod.fst ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun (r, index) => r.end.val = rows.val.length ∧ r.start.val ≤ r.end.val ∧
      HashIndex index ∧ index.keys.val.length ≤ r.start.val ∧
      index.keys.val.Nodup ∧ ∀ key, key ∈ index.keys.val ↔ key ∈ (rows.val.take r.start.val).map Prod.fst)
    (measure := fun (r, _) => r.end.val - r.start.val)
  · rintro ⟨r, index⟩ ⟨he, hsle, hinv, hlen, hnodup, hkeys⟩
    unfold KeyIndex.new_loop.body
    simp only [alloc.vec.Vec.index_slice_index]
    step as ⟨o, r', ho, hrend⟩
    by_cases h : r.start.val < r.end.val
    · simp only [if_pos h] at ho
      obtain ⟨hn, hnext⟩ := ho
      simp only [hn]
      have hi : r.start.val < rows.val.length := by omega
      step as ⟨key, payload, hrow⟩
      have hcap : index.keys.val.length < Usize.max := by
        have := rows.len_ineq
        omega
      step with hash_insert index key hinv hcap as ⟨idx, hidx, hidxLen, hmem⟩
      refine ⟨?_, ?_, hidx, ?_, ?_, ?_, ?_⟩
      · simpa only [hrend] using he
      · rw [hrend, hnext]
        omega
      · rw [hnext]
        rcases hidxLen with hl | ⟨hl, _⟩
        · rw [hl]
          omega
        · rw [hl, List.length_append]
          simp only [List.length_singleton]
          omega
      · rcases hidxLen with hl | ⟨hl, hf⟩
        · simpa only [hl] using hnodup
        · simpa only [hl] using append_key_nodup hnodup hf
      · intro x
        rw [hmem, hkeys, hnext, List.take_succ_eq_append_getElem hi, ← hrow]
        simp
      · simp only [hrend, hnext]
        omega
    · simp only [if_neg h] at ho
      obtain ⟨hn, _⟩ := ho
      simp only [hn, WP.spec_ok]
      refine ⟨hinv, by omega, hnodup, ?_⟩
      have hfull : rows.val.take r.start.val = rows.val := List.take_of_length_le (by omega)
      simpa only [hfull] using hkeys
  · refine ⟨by simp, by simp, ?_, by simp, by simp, by simp⟩
    refine ⟨rfl, by simp [hs, hp], by simp, ?_⟩
    intro b hb
    have hb' : b < size := by simpa [hs] using hb
    refine ⟨0#usize, [], ?_, .nil (by simp), ?_⟩
    · simp [hs, hb']
    · simp

end JoblightCompactRowQ30_optimized
