import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Counts

open Aeneas Aeneas.Std
open joblight_optimized_compact_q30

namespace JoblightCompactRowQ30_optimized

def countPrefix (counts : alloc.vec.Vec Usize) (i : Nat) : Nat :=
  ((counts.val.take i).map UScalar.val).sum

def GroupOffsets (counts offsets : alloc.vec.Vec Usize) : Prop :=
  offsets.val.length = counts.val.length + 1 ∧
    ∀ i ≤ counts.val.length, (offsets.val[i]?).map UScalar.val = some (countPrefix counts i)

theorem countPrefix_succ (counts : alloc.vec.Vec Usize) (i : Nat) (h : i < counts.val.length) :
    countPrefix counts (i + 1) = countPrefix counts i + counts.val[i].val := by
  simp only [countPrefix, List.take_succ_eq_append_getElem h, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton]

theorem countPrefix_le (counts : alloc.vec.Vec Usize) {i j : Nat} (h : i ≤ j) :
    countPrefix counts i ≤ countPrefix counts j := by
  unfold countPrefix
  rw [show j = i + (j - i) by omega, List.take_add, List.map_append, List.sum_append]
  omega

theorem prefix_offsets_spec (counts : alloc.vec.Vec Usize)
    (hcap : counts.val.length < Usize.max)
    (hsum : countPrefix counts counts.val.length ≤ Usize.max) :
    optimized.join.prefix_offsets counts ⦃ offsets => GroupOffsets counts offsets ⦄ := by
  unfold optimized.join.prefix_offsets
  step as ⟨init, hinit⟩
  apply loop.spec_decr_nat
    (inv := fun (r, out, total) => r.end.val = counts.val.length ∧ r.start.val ≤ r.end.val ∧
      out.val.length = r.start.val + 1 ∧ total.val = countPrefix counts r.start.val ∧
      ∀ i ≤ r.start.val, (out.val[i]?).map UScalar.val = some (countPrefix counts i))
    (measure := fun (r, _, _) => r.end.val - r.start.val)
  · rintro ⟨r, out, total⟩ ⟨he, hs, hlen, htotal, hvals⟩
    unfold optimized.join.prefix_offsets_loop.body
    simp only [alloc.vec.Vec.index_slice_index]
    step as ⟨next, r', hn, he'⟩
    by_cases h : r.start.val < r.end.val
    · simp only [if_pos h] at hn
      obtain ⟨ho, hstep⟩ := hn
      simp only [ho]
      have hi : r.start.val < counts.val.length := by omega
      step as ⟨n, hget⟩
      have hnat : countPrefix counts (r.start.val + 1) = total.val + n.val := by
        rw [countPrefix_succ counts _ hi, ← hget, htotal]
      have hfit : total.val + n.val ≤ Usize.max :=
        hnat ▸ (countPrefix_le counts (show r.start.val + 1 ≤ counts.val.length by omega)).trans hsum
      have hpush : out.val.length < Usize.max := by omega
      step as ⟨total', htotal'⟩
      step as ⟨out', happ⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [he'] using he
      · rw [he', hstep]
        omega
      · simp [happ, hlen, hstep]
      · rw [htotal', hstep, hnat]
      · intro i hle
        change (out'.val[i]?).map UScalar.val = some (countPrefix counts i)
        by_cases hj : i < out.val.length
        · rw [happ, List.getElem?_append_left hj]
          exact hvals _ (by omega)
        · have hj' : i = r.start.val + 1 := by omega
          rw [happ, List.getElem?_append_right (by omega)]
          simp [hj', hlen, hnat, htotal']
      · simp only [he', hstep]
        omega
    · simp only [if_neg h] at hn
      obtain ⟨ho, _⟩ := hn
      simp only [ho, WP.spec_ok]
      have hf : r.start.val = counts.val.length := by omega
      exact ⟨by simpa only [hf] using hlen, by simpa only [hf] using hvals⟩
  · simp [hinit, countPrefix]

def groupedPayloads (keys : List I32) (rows : List (I32 × I32)) : List I32 :=
  keys.flatMap fun key => (matchesKey key rows).map Prod.snd

theorem grouped_length_cons (keys : List I32) (row : I32 × I32) (rows : List (I32 × I32)) :
    (groupedPayloads keys (row :: rows)).length =
      (groupedPayloads keys rows).length + (keys.filter fun key => decide (row.1 = key)).length := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    by_cases hk : row.1 = k
    · simp only [groupedPayloads, List.flatMap_cons, List.length_append, List.length_map,
        matchesKey, List.filter_cons, decide_eq_true hk, if_true, List.length_cons] at ih ⊢
      omega
    · simp only [groupedPayloads, List.flatMap_cons, List.length_append, List.length_map,
        matchesKey, List.filter_cons, decide_eq_false hk, Bool.false_eq_true, if_false] at ih ⊢
      omega

theorem grouped_length_le (keys : List I32) (rows : List (I32 × I32)) (hkeys : keys.Nodup) :
    (groupedPayloads keys rows).length ≤ rows.length := by
  induction rows with
  | nil => simp [groupedPayloads, matchesKey]
  | cons row rows ih =>
    rw [grouped_length_cons]
    have hf : (keys.filter fun key => decide (row.1 = key)).length ≤ 1 := by
      clear ih rows
      induction keys with
      | nil => simp
      | cons k ks hind =>
        obtain ⟨hmiss, hn⟩ := List.nodup_cons.mp hkeys
        by_cases h : row.1 = k
        · have hnil : (ks.filter fun key => decide (row.1 = key)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro b hb
            have hne : row.1 ≠ b := fun hb' => hmiss (hb'.symm.trans h ▸ hb)
            simp [hne]
          simp only [List.filter_cons, decide_eq_true h, if_true, hnil, List.length_singleton, le_rfl]
        · simpa [h] using hind hn
    simp only [List.length_cons]
    omega

theorem columnCounts_prefix {keys : List I32} {rows : List (I32 × I32)}
    {counts : alloc.vec.Vec Usize} (h : ColumnCounts keys rows counts) (i : Nat) :
    countPrefix counts i = (groupedPayloads (keys.take i) rows).length := by
  have hm : counts.val.map UScalar.val = keys.map (fun k => (matchesKey k rows).length) := by
    apply List.ext_getElem
    · simp [h.1]
    · intro j hj₁ hj₂
      have hkey : j < keys.length := by simpa using hj₂
      obtain ⟨n, hn, hv⟩ := h.2 j keys[j] (List.getElem?_eq_getElem hkey)
      have hc := (List.getElem?_eq_some_iff.mp hn).2
      simp only [List.getElem_map, hc, hv]
  rw [countPrefix, List.map_take, hm, ← List.map_take, groupedPayloads, List.length_flatMap]
  simp only [List.length_map]

end JoblightCompactRowQ30_optimized
