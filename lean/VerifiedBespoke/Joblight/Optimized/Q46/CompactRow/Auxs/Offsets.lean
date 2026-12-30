import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Iteration

open Aeneas Aeneas.Std WP Result
open joblight_optimized_compact_q46 optimized.join

namespace JoblightCompactRowQ46_optimized

def prefixSum (counts : List Usize) (i : Nat) : Nat :=
  ((counts.take i).map (UScalar.val (ty := .Usize))).sum

theorem prefixSum_succ (counts : List Usize) (i : Nat) (hi : i < counts.length) :
    prefixSum counts (i + 1) = prefixSum counts i + counts[i].val := by
  rw [prefixSum, List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append]
  simp [prefixSum]

theorem prefixSum_le (counts : List Usize) (i : Nat) :
    prefixSum counts i ≤ (counts.map (UScalar.val (ty := .Usize))).sum := by
  have h := congrArg (fun xs : List Usize => (xs.map (UScalar.val (ty := .Usize))).sum) (List.take_append_drop i counts)
  simp only [List.map_append, List.sum_append] at h
  unfold prefixSum
  omega

/-- The offset vector has one initial zero and one checked cumulative sum for
each count. Each offset indexes the corresponding prefix of the counts. -/
theorem prefix_offsets_spec (counts : alloc.vec.Vec Usize)
    (hlen : counts.val.length < Usize.max) (hsum : (counts.val.map (UScalar.val (ty := .Usize))).sum ≤ Usize.max) :
    prefix_offsets counts ⦃ offsets =>
      offsets.val.length = counts.val.length + 1 ∧
      ∀ i ≤ counts.val.length, offsets.val[i]?.map (UScalar.val (ty := .Usize)) = some (prefixSum counts.val i) ⦄ := by
  let inv := fun i (s : alloc.vec.Vec Usize × Usize) =>
    s.1.val.length = i + 1 ∧ s.2.val = prefixSum counts.val i ∧
    ∀ j ≤ i, s.1.val[j]?.map (UScalar.val (ty := .Usize)) = some (prefixSum counts.val j)
  let update := fun i (s : alloc.vec.Vec Usize × Usize) => do
    let n ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) counts i
    let sum ← s.2 + n
    let offsets ← alloc.vec.Vec.push s.1 sum
    ok (offsets, sum)
  unfold prefix_offsets
  have hzero : (alloc.vec.Vec.new Usize).val.length < Usize.max := by
    change 0 < Usize.max
    exact Nat.zero_lt_of_lt hlen
  apply spec_bind (alloc.vec.Vec.push_spec _ _ hzero)
  intro offsets hinit
  change offsets.val = [0#usize] at hinit
  have hs := rangeFold_spec update Prod.fst
    ⟨0#usize, alloc.vec.Vec.len counts⟩ (offsets, 0#usize) inv
    (fun out : alloc.vec.Vec Usize => out.val.length = counts.val.length + 1 ∧
      ∀ i ≤ counts.val.length, out.val[i]?.map (UScalar.val (ty := .Usize)) = some (prefixSum counts.val i))
    (Nat.zero_le _)
    (by
      refine ⟨by simp [hinit], rfl, ?_⟩
      intro j hj
      have := Nat.eq_zero_of_le_zero hj
      subst j
      simp [hinit, prefixSum])
    (by
      intro i s hi hs
      change i.val < counts.val.length at hi
      obtain ⟨hsize, hprev, hoff⟩ := hs
      have hnext := prefixSum_succ counts.val i.val hi
      have hsum' := prefixSum_le counts.val (i.val + 1)
      have hadd : s.2.val + counts.val[i.val].val ≤ UScalar.max .Usize := by
        rw [UScalar.max_USize_eq, hprev, ← hnext]
        exact Nat.le_trans hsum' hsum
      unfold update
      simp only [alloc.vec.Vec.index_slice_index]
      apply spec_bind (alloc.vec.Vec.index_usize_spec counts i hi)
      intro n hn
      simp only [hn]
      apply spec_bind (UScalar.add_spec hadd)
      intro sum hval
      apply spec_bind (alloc.vec.Vec.push_spec _ _ (by omega))
      intro v hv
      simp only [spec_ok]
      refine ⟨by simp [hv, hsize], by rw [hval, hprev, ← hnext], ?_⟩
      intro j hj
      by_cases hj' : j ≤ i.val
      · rw [hv, List.getElem?_append_left (by omega)]
        exact hoff j hj'
      · have hj'' : j = i.val + 1 := by omega
        subst j
        rw [hv, List.getElem?_append_right (by omega), hsize, Nat.sub_self]
        change some sum.val = some (prefixSum counts.val (i.val + 1))
        rw [hval, hprev, ← hnext])
    (fun _ ⟨hsize, _, hvals⟩ => ⟨hsize, hvals⟩)
  simp only [update, Aeneas.Std.bind_assoc_eq, Aeneas.Std.bind_tc_ok] at hs
  exact hs


theorem prefixSum_mono (counts : List Usize) {i j : Nat} (hij : i ≤ j) :
    prefixSum counts i ≤ prefixSum counts j := by
  have h := prefixSum_le (counts.take j) i
  simpa only [prefixSum, List.take_take, Nat.min_eq_left hij] using h

theorem prefixSum_final (counts : List Usize) :
    prefixSum counts counts.length = (counts.map (UScalar.val (ty := .Usize))).sum := by
  simp only [prefixSum, List.take_length]

end JoblightCompactRowQ46_optimized
