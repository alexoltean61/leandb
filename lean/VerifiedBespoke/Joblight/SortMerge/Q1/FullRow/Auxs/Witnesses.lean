import VerifiedBespoke.Joblight.SortMerge.Q1.FullRow.Auxs.Pending
import VerifiedBespoke.Joblight.SortMerge.Q1.FullRow.Auxs.Enumerate

open Aeneas Aeneas.Std alloc.vec
open JOBLight
open scoped JOBLight

namespace JoblightSortMergeQ1

def tupleOfIndices (inputs : Vec (Vec KeyRow)) (ix : Nat → Nat) :
    DBTuple (sorts q1_fol) :=
  (inputs.val[0]!.val[ix 0]!.2.val, inputs.val[1]!.val[ix 1]!.2.val,
    inputs.val[2]!.val[ix 2]!.2.val)

def PendingTuple (inputs : Vec (Vec KeyRow)) (positions : Vec Usize)
    (tuple : DBTuple (sorts q1_fol)) : Prop :=
  ∃ key ix, Pending inputs positions key ix ∧ tupleOfIndices inputs ix = tuple

private def indices3 (a b c : Nat) : Nat → Nat :=
  fun r => if r = 0 then a else if r = 1 then b else c

theorem pendingTuple_initial_iff (inputs : Vec (Vec KeyRow)) (positions : Vec Usize)
    (tuple : DBTuple (sorts q1_fol)) (hi : inputs.val.length = 3)
    (_hp : positions.val.length = 3)
    (hzero : ∀ r, r < 3 → positions.val[r]!.val = 0) :
    PendingTuple inputs positions tuple ↔
      ProjectedWitness inputs.val[0]!.val inputs.val[1]!.val inputs.val[2]!.val tuple := by
  constructor
  · rintro ⟨key, ix, hpend, hout⟩
    obtain ⟨_, mc, hmc⟩ := hpend 0 (by omega)
    obtain ⟨_, t, ht⟩ := hpend 1 (by omega)
    obtain ⟨_, mi, hmi⟩ := hpend 2 (by omega)
    refine ⟨(key, mc), List.mem_of_getElem? hmc, (key, t), List.mem_of_getElem? ht,
      (key, mi), List.mem_of_getElem? hmi, rfl, rfl, ?_⟩
    change (inputs.val[0]!.val[ix 0]!.2.val, inputs.val[1]!.val[ix 1]!.2.val,
      inputs.val[2]!.val[ix 2]!.2.val) = tuple at hout
    rw [List.getElem!_of_getElem? hmc, List.getElem!_of_getElem? ht,
      List.getElem!_of_getElem? hmi] at hout
    exact hout
  · rintro ⟨mc, hmc, t, ht, mi, hmi, hjoin, hjoinmi, hout⟩
    obtain ⟨i, hirow⟩ := List.mem_iff_getElem?.mp hmc
    obtain ⟨j, hjrow⟩ := List.mem_iff_getElem?.mp ht
    obtain ⟨k, hkrow⟩ := List.mem_iff_getElem?.mp hmi
    refine ⟨mc.1, indices3 i j k, ?_, ?_⟩
    · intro r hr
      have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr3 with rfl | rfl | rfl
      · refine ⟨?_, mc.2, ?_⟩
        · rw [hzero 0 (by omega)]
          omega
        · change inputs.val[0]!.val[i]? = some (mc.1, mc.2)
          exact hirow
      · refine ⟨?_, t.2, ?_⟩
        · rw [hzero 1 (by omega)]
          omega
        · change inputs.val[1]!.val[j]? = some (mc.1, t.2)
          rw [hjoin]
          exact hjrow
      · refine ⟨?_, mi.2, ?_⟩
        · rw [hzero 2 (by omega)]
          omega
        · change inputs.val[2]!.val[k]? = some (mc.1, mi.2)
          rw [hjoin, hjoinmi]
          exact hkrow
    · change (inputs.val[0]!.val[i]!.2.val, inputs.val[1]!.val[j]!.2.val,
        inputs.val[2]!.val[k]!.2.val) = tuple
      rw [List.getElem!_of_getElem? hirow, List.getElem!_of_getElem? hjrow,
        List.getElem!_of_getElem? hkrow]
      exact hout

theorem emittedWitness_iff (inputs : Vec (Vec KeyRow)) (groups : Vec (Usize × Usize))
    (tuple : DBTuple (sorts q1_fol)) (hi : inputs.val.length = 3) :
    emittedWitness inputs groups tuple ↔
      ∃ ix, InGroup inputs groups ix ∧ tupleOfIndices inputs ix = tuple := by
  constructor
  · rintro ⟨mc, hmc0, hmc1, t, ht0, ht1, mi, hmi0, hmi1, hout⟩
    refine ⟨indices3 mc t mi, ?_, hout⟩
    intro r hr
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr3 with rfl | rfl | rfl
    · exact ⟨hmc0, hmc1⟩
    · exact ⟨ht0, ht1⟩
    · exact ⟨hmi0, hmi1⟩
  · rintro ⟨ix, hix, hout⟩
    have h0 := hix 0 (by omega)
    have h1 := hix 1 (by omega)
    have h2 := hix 2 (by omega)
    exact ⟨ix 0, h0.1, h0.2, ix 1, h1.1, h1.2, ix 2, h2.1, h2.2, hout⟩

#print axioms pendingTuple_initial_iff
#print axioms emittedWitness_iff

end JoblightSortMergeQ1
