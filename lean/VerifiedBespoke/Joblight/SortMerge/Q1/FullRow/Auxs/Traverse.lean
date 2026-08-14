import VerifiedBespoke.Joblight.SortMerge.Q1.FullRow.Auxs.Witnesses
import VerifiedBespoke.Joblight.SortMerge.Q1.FullRow.Auxs.Next

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_sort_merge_q1.schema joblight_sort_merge_q1.sort_merge
open core.ops.range core.iter.range core.slice.index
open JOBLight
open scoped JOBLight

namespace JoblightSortMergeQ1

private theorem returned_group_bounds (inputs : Vec (Vec KeyRow))
    (before after : Vec Usize) (groups : Vec (Usize × Usize))
    (h3 : inputs.val.length = 3) (hv : PositionsValid inputs after)
    (hg : ReturnedGroup inputs before after groups) : GroupBounds inputs groups := by
  refine ⟨h3, hg.1.trans h3, ?_⟩
  intro r hr
  have hr' : r < inputs.val.length := by omega
  have hb := hg.2.1 r hr'
  refine ⟨Nat.le_of_lt hb.2.1, ?_⟩
  rw [hb.2.2]
  exact hv.2 r hr'

private theorem returned_group_pendingTuple (inputs : Vec (Vec KeyRow))
    (before after : Vec Usize) (groups : Vec (Usize × Usize))
    (h3 : inputs.val.length = 3) (hg : ReturnedGroup inputs before after groups)
    (tuple : DBTuple (sorts q1_fol)) :
    PendingTuple inputs before tuple ↔
      emittedWitness inputs groups tuple ∨ PendingTuple inputs after tuple := by
  obtain ⟨target, hsplit⟩ := hg.2.2
  constructor
  · rintro ⟨key, ix, hp, hout⟩
    rcases (hsplit key ix).mp hp with ⟨_, hgroup⟩ | hp'
    · exact Or.inl ((emittedWitness_iff inputs groups tuple h3).mpr ⟨ix, hgroup, hout⟩)
    · exact Or.inr ⟨key, ix, hp', hout⟩
  · rintro (hemit | ⟨key, ix, hp, hout⟩)
    · obtain ⟨ix, hgroup, hout⟩ := (emittedWitness_iff inputs groups tuple h3).mp hemit
      exact ⟨target, ix, (hsplit target ix).mpr (Or.inl ⟨rfl, hgroup⟩), hout⟩
    · exact ⟨key, ix, (hsplit key ix).mpr (Or.inr hp), hout⟩

private theorem returned_group_cost (inputs : Vec (Vec KeyRow))
    (before after : Vec Usize) (groups : Vec (Usize × Usize))
    (h3 : inputs.val.length = 3) (hv : PositionsValid inputs after)
    (hg : ReturnedGroup inputs before after groups) :
    groupCost groups ≤ (after.val[0]!.val - before.val[0]!.val) *
      (inputs.val[1]!.val.length * inputs.val[2]!.val.length) := by
  have hb := returned_group_bounds inputs before after groups h3 hv hg
  have hb0 := hg.2.1 0 (by omega)
  have hb1 := hb.2.2 1 (by omega)
  have hb2 := hb.2.2 2 (by omega)
  have hd0 : groups.val[0]!.2.val - groups.val[0]!.1.val ≤
      after.val[0]!.val - before.val[0]!.val := by
    rw [hb0.2.2]
    omega
  have hd1 : groups.val[1]!.2.val - groups.val[1]!.1.val ≤
      inputs.val[1]!.val.length := by omega
  have hd2 : groups.val[2]!.2.val - groups.val[2]!.1.val ≤
      inputs.val[2]!.val.length := by omega
  unfold groupCost
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul hd0 (Nat.mul_le_mul hd1 hd2)

private theorem returned_group_charge (inputs : Vec (Vec KeyRow))
    (before after : Vec Usize) (groups : Vec (Usize × Usize)) (length : Nat)
    (h3 : inputs.val.length = 3) (hv : PositionsValid inputs after)
    (hg : ReturnedGroup inputs before after groups)
    (hlen : length ≤ before.val[0]!.val *
      (inputs.val[1]!.val.length * inputs.val[2]!.val.length)) :
    length + groupCost groups ≤ after.val[0]!.val *
      (inputs.val[1]!.val.length * inputs.val[2]!.val.length) := by
  have hcost := returned_group_cost inputs before after groups h3 hv hg
  have hb0 := hg.2.1 0 (by omega)
  have hmono : before.val[0]!.val ≤ after.val[0]!.val := by
    rw [← hb0.2.2]
    omega
  have hsum := Nat.add_le_add hlen hcost
  rw [← Nat.add_mul, Nat.add_sub_of_le hmono] at hsum
  exact hsum

private def TraversalInv (inputs : Vec (Vec KeyRow)) :
    Vec Usize × Vec RowMcTMiIdx → Prop := fun (current, res) =>
  PositionsValid inputs current ∧
  res.val.length ≤ current.val[0]!.val *
    (inputs.val[1]!.val.length * inputs.val[2]!.val.length) ∧
  ∀ tuple, ProjectedWitness inputs.val[0]!.val inputs.val[1]!.val
    inputs.val[2]!.val tuple ↔ tuple ∈ ↟res ∨ PendingTuple inputs current tuple

/-- The extracted outer traversal emits precisely all projected join witnesses. -/
theorem traversal_spec (inputs : Vec (Vec KeyRow)) (positions : Vec Usize)
    (h3 : inputs.val.length = 3) (_hs : InputsSorted inputs)
    (hv : PositionsValid inputs positions)
    (hzero : ∀ r, r < 3 → positions.val[r]!.val = 0)
    (hsize : inputs.val[0]!.val.length * inputs.val[1]!.val.length *
      inputs.val[2]!.val.length ≤ Usize.max)
    (hnext : ∀ pos, PositionsValid inputs pos →
      merge.next_group inputs pos ⦃ NextGroupPost inputs pos ⦄) :
    q1.query_loop3 positions inputs (Vec.new RowMcTMiIdx) ⦃ res =>
      ∀ tuple, tuple ∈ ↟res ↔ ProjectedWitness inputs.val[0]!.val
        inputs.val[1]!.val inputs.val[2]!.val tuple ⦄ := by
  unfold q1.query_loop3
  apply loop.spec_decr_nat
    (inv := TraversalInv inputs)
    (measure := fun (current, _) => inputs.val[0]!.val.length - current.val[0]!.val)
  · rintro ⟨current, res⟩ ⟨hvalid, hlen, hmem⟩
    dsimp only
    unfold q1.query_loop3.body
    step with hnext current hvalid as ⟨o, after, hpost⟩
    obtain ⟨hvalid1, hmono, hgroup⟩ := hpost
    cases o with
    | none =>
      intro tuple
      have hnone : ¬ PendingTuple inputs current tuple := by
        rintro ⟨key, ix, hp, _⟩
        exact hgroup key ix hp
      exact (hmem tuple).trans (or_iff_left hnone) |>.symm
    | some groups =>
      have hbound := returned_group_bounds inputs current after groups h3 hvalid1 hgroup
      have hcharge := returned_group_charge inputs current after groups res.val.length
        h3 hvalid1 hgroup hlen
      have htotal : after.val[0]!.val *
          (inputs.val[1]!.val.length * inputs.val[2]!.val.length) ≤ Usize.max := by
        calc
          _ ≤ inputs.val[0]!.val.length *
              (inputs.val[1]!.val.length * inputs.val[2]!.val.length) :=
            Nat.mul_le_mul_right _ (hvalid1.2 0 (by omega))
          _ ≤ Usize.max := by simpa only [Nat.mul_assoc] using hsize
      have hcap : res.val.length + groupCost groups ≤ Usize.max := hcharge.trans htotal
      have hg0 : 0 < groups.val.length := by have := hbound.2.1; omega
      step as ⟨lo, hi, hg⟩
      have hg' : groups.val[0]! = (lo, hi) := by grind
      have hlo : lo = groups.val[0]!.1 := (congrArg Prod.fst hg').symm
      have hhi : hi = groups.val[0]!.2 := (congrArg Prod.snd hg').symm
      rw [hlo, hhi]
      step with enumerate_group_spec inputs groups res hbound hcap
        as ⟨res1, hlen1, hmem1⟩
      refine ⟨⟨hvalid1, ?_, ?_⟩, ?_⟩
      · simpa only [hlen1] using hcharge
      · intro tuple
        rw [hmem tuple, returned_group_pendingTuple inputs current after groups h3 hgroup tuple,
          hmem1 tuple, or_assoc]
      · have hb0 := hgroup.2.1 0 (by omega)
        have hstrict : current.val[0]!.val < after.val[0]!.val := by
          rw [← hb0.2.2]
          omega
        have hlast : after.val[0]!.val ≤ inputs.val[0]!.val.length :=
          hvalid1.2 0 (by omega)
        change inputs.val[0]!.val.length - after.val[0]!.val <
          inputs.val[0]!.val.length - current.val[0]!.val
        omega
  · refine ⟨hv, by simp, ?_⟩
    intro tuple
    have hinit := pendingTuple_initial_iff inputs positions tuple h3 (hv.1.trans h3) hzero
    simpa [RecordAbs.relAbs] using hinit.symm

#print axioms traversal_spec

end JoblightSortMergeQ1
