import VerifiedBespoke.Joblight.SortMerge.Q1.FullRow.Auxs.Bridge
import VerifiedBespoke.Joblight.SortMerge.Q1.FullRow.Auxs.Groups

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_sort_merge_q1.schema joblight_sort_merge_q1.sort_merge
open core.ops.range core.iter.range core.slice.index
open JOBLight
open scoped JOBLight

namespace JoblightSortMergeQ1

private def RangeInv {β γ : Type} (lo hi : Usize) (acc : Vec β) (cost : Nat)
    (member : Vec β → γ → Prop) (witness : Nat → γ → Prop) :
    Range Usize × Vec β → Prop := fun (iter, res) =>
  iter.end = hi ∧ lo.val ≤ iter.start.val ∧ iter.start.val ≤ hi.val ∧
    res.val.length = acc.val.length + (iter.start.val - lo.val) * cost ∧
    ∀ tuple, member res tuple ↔ member acc tuple ∨
      ∃ j, lo.val ≤ j ∧ j < iter.start.val ∧ witness j tuple

/-- Traverse an arbitrary half-open range, counting every output including duplicates. -/
theorem range_enumerate_spec {β γ : Type} (lo hi : Usize) (acc : Vec β) (cost : Nat)
    (member : Vec β → γ → Prop) (witness : Nat → γ → Prop)
    (visit : Range Usize → Usize → Vec β →
      Result (ControlFlow (Range Usize × Vec β) (Vec β)))
    (body : Range Usize → Vec β →
      Result (ControlFlow (Range Usize × Vec β) (Vec β)))
    (hbody : ∀ iter res, body iter res = do
      let (o, iter1) ← IteratorRange.next StepUsize iter
      match o with
      | none => ok (done res)
      | some i => visit iter1 i res)
    (hlo : lo.val ≤ hi.val)
    (hsize : acc.val.length + (hi.val - lo.val) * cost ≤ Usize.max)
    (hvisit : ∀ iter i res, lo.val ≤ i.val → i.val < hi.val →
      res.val.length + cost ≤ Usize.max →
      visit iter i res ⦃ r =>
        ∃ res1, r = cont (iter, res1) ∧
          res1.val.length = res.val.length + cost ∧
          ∀ tuple, member res1 tuple ↔ member res tuple ∨ witness i.val tuple ⦄) :
    loop (fun (iter, res) => body iter res)
      ({ start := lo, «end» := hi }, acc) ⦃ res =>
        res.val.length = acc.val.length + (hi.val - lo.val) * cost ∧
        ∀ tuple, member res tuple ↔ member acc tuple ∨
          ∃ j, lo.val ≤ j ∧ j < hi.val ∧ witness j tuple ⦄ := by
  apply loop.spec_decr_nat
    (inv := RangeInv lo hi acc cost member witness)
    (measure := fun (iter, _) => iter.end.val - iter.start.val)
  · rintro ⟨iter, res⟩ ⟨hend, hlo', hhi, hlen, hmem⟩
    dsimp only
    rw [hbody]
    step
    split
    · simp only [WP.spec_ok]
      have heq : iter.start.val = hi.val := by grind
      simpa only [heq] using And.intro hlen hmem
    next i =>
      simp at o_post1
      have hi' : i.val < hi.val := by grind
      have hloi : lo.val ≤ i.val := by grind
      have hcap : res.val.length + cost ≤ Usize.max := by
        have hm := Nat.mul_le_mul_right cost
          (show iter.start.val - lo.val + 1 ≤ hi.val - lo.val by grind)
        rw [Nat.add_mul, Nat.one_mul] at hm
        omega
      apply WP.spec_mono (hvisit iter1 i res hloi hi' hcap)
      rintro _ ⟨res1, rfl, hlen1, hmem1⟩
      refine ⟨⟨by grind, by grind, by grind, ?_, ?_⟩, by grind⟩
      · have heq : iter1.start.val - lo.val = iter.start.val - lo.val + 1 := by grind
        rw [heq, Nat.add_mul, Nat.one_mul]
        omega
      · intro tuple
        rw [hmem1, hmem]
        constructor
        · rintro (h | h)
          · rcases h with h | ⟨j, hj, hji, hw⟩
            · exact Or.inl h
            · exact Or.inr ⟨j, hj, by grind, hw⟩
          · exact Or.inr ⟨i.val, hloi, by grind, h⟩
        · rintro (h | ⟨j, hj, hji, hw⟩)
          · exact Or.inl (Or.inl h)
          · by_cases hjold : j < iter.start.val
            · exact Or.inl (Or.inr ⟨j, hj, hjold, hw⟩)
            · have hji' : j = i.val := by grind
              exact Or.inr (hji' ▸ hw)
  · simp [RangeInv, hlo]
    omega

/-- The row identifiers at one indexed combination of input rows. -/
def EmittedRow (inputs : Vec (Vec KeyRow)) (mc t mi : Nat)
    (tuple : DBTuple (sorts q1_fol)) : Prop :=
  ((inputs.val[0]!.val[mc]!).2.val, (inputs.val[1]!.val[t]!).2.val,
    (inputs.val[2]!.val[mi]!).2.val) = tuple

/-- All three half-open group ranges fit their respective inputs. -/
def GroupBounds (inputs : Vec (Vec KeyRow)) (groups : Vec (Usize × Usize)) : Prop :=
  inputs.val.length = 3 ∧ groups.val.length = 3 ∧
    ∀ r, r < 3 → groups.val[r]!.1.val ≤ groups.val[r]!.2.val ∧
      groups.val[r]!.2.val ≤ inputs.val[r]!.val.length

def groupCost (groups : Vec (Usize × Usize)) : Nat :=
  (groups.val[0]!.2.val - groups.val[0]!.1.val) *
    (groups.val[1]!.2.val - groups.val[1]!.1.val) *
    (groups.val[2]!.2.val - groups.val[2]!.1.val)

def emittedWitness (inputs : Vec (Vec KeyRow)) (groups : Vec (Usize × Usize))
    (tuple : DBTuple (sorts q1_fol)) : Prop :=
  ∃ mc, groups.val[0]!.1.val ≤ mc ∧ mc < groups.val[0]!.2.val ∧
    ∃ t, groups.val[1]!.1.val ≤ t ∧ t < groups.val[1]!.2.val ∧
      ∃ mi, groups.val[2]!.1.val ≤ mi ∧ mi < groups.val[2]!.2.val ∧
        EmittedRow inputs mc t mi tuple

@[step]
theorem enumerate_mi_spec (inputs : Vec (Vec KeyRow)) (acc : Vec RowMcTMiIdx)
    (mc t lo hi : Usize) (hinputs : inputs.val.length = 3)
    (hmc : mc.val < inputs.val[0]!.val.length)
    (ht : t.val < inputs.val[1]!.val.length)
    (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ inputs.val[2]!.val.length)
    (hsize : acc.val.length + (hi.val - lo.val) ≤ Usize.max) :
    q1.query_loop3_loop0_loop0_loop0 { start := lo, «end» := hi } inputs acc mc t
      ⦃ res => res.val.length = acc.val.length + (hi.val - lo.val) ∧
        ∀ tuple, tuple ∈ ↟res ↔ tuple ∈ ↟acc ∨
          ∃ mi, lo.val ≤ mi ∧ mi < hi.val ∧ EmittedRow inputs mc.val t.val mi tuple ⦄ := by
  unfold q1.query_loop3_loop0_loop0_loop0
  let visit : Range Usize → Usize → Vec RowMcTMiIdx →
      Result (ControlFlow (Range Usize × Vec RowMcTMiIdx) (Vec RowMcTMiIdx)) :=
      fun iter mi res => do
    let v ← Vec.index (SliceIndexUsizeSlice (Vec KeyRow)) inputs 0#usize
    let (_, i) ← Vec.index (SliceIndexUsizeSlice KeyRow) v mc
    let v1 ← Vec.index (SliceIndexUsizeSlice (Vec KeyRow)) inputs 1#usize
    let (_, i1) ← Vec.index (SliceIndexUsizeSlice KeyRow) v1 t
    let v2 ← Vec.index (SliceIndexUsizeSlice (Vec KeyRow)) inputs 2#usize
    let (_, i2) ← Vec.index (SliceIndexUsizeSlice KeyRow) v2 mi
    let res1 ← Vec.push res ({ mc_id := i, t_id := i1, mi_idx_id := i2 } : RowMcTMiIdx)
    ok (cont (iter, res1))
  have hvisit : ∀ iter mi res, lo.val ≤ mi.val → mi.val < hi.val →
      res.val.length + 1 ≤ Usize.max →
      visit iter mi res ⦃ r =>
        ∃ res1, r = cont (iter, res1) ∧ res1.val.length = res.val.length + 1 ∧
          ∀ tuple, tuple ∈ ↟res1 ↔ tuple ∈ ↟res ∨
            EmittedRow inputs mc.val t.val mi.val tuple ⦄ := by
    intro iter mi res hmi0 hmi1 hcap
    dsimp only [visit]
    step as ⟨v, hv⟩
    have hv' : v = inputs.val[0]! := by grind
    have hmc' : mc.val < v.val.length := by simpa only [hv'] using hmc
    step as ⟨k, i, hrow⟩
    step as ⟨v1, hv1⟩
    have hv1' : v1 = inputs.val[1]! := by grind
    have ht' : t.val < v1.val.length := by simpa only [hv1'] using ht
    step as ⟨k1, i1, hrow1⟩
    step as ⟨v2, hv2⟩
    have hv2' : v2 = inputs.val[2]! := by grind
    have hmi' : mi.val < v2.val.length := by rw [hv2']; omega
    step as ⟨k2, i2, hrow2⟩
    step as ⟨res1, hres1⟩
    refine ⟨res1, rfl, by simp [hres1], ?_⟩
    intro tuple
    have heq0 : (inputs.val[0]!.val[mc.val]!).2 = i := by
      rw [← hv', List.getElem!_of_getElem? (List.getElem?_eq_getElem hmc')]
      exact congrArg Prod.snd hrow.symm
    have heq1 : (inputs.val[1]!.val[t.val]!).2 = i1 := by
      rw [← hv1', List.getElem!_of_getElem? (List.getElem?_eq_getElem ht')]
      exact congrArg Prod.snd hrow1.symm
    have heq2 : (inputs.val[2]!.val[mi.val]!).2 = i2 := by
      rw [← hv2', List.getElem!_of_getElem? (List.getElem?_eq_getElem hmi')]
      exact congrArg Prod.snd hrow2.symm
    unfold EmittedRow
    rw [heq0, heq1, heq2]
    simp only [RecordAbs.relAbs, hres1, List.map_append, List.map_cons, List.map_nil,
      List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
      Finset.mem_insert, Finset.notMem_empty, or_false]
    change (tuple ∈ ↟res ∨ tuple = (i.val, i1.val, i2.val)) ↔
      tuple ∈ ↟res ∨ (i.val, i1.val, i2.val) = tuple
    rw [eq_comm (a := tuple)]
    rfl
  simpa only [Nat.mul_one] using
    range_enumerate_spec lo hi acc 1
      (fun res tuple => tuple ∈ ↟res)
      (fun mi tuple => EmittedRow inputs mc.val t.val mi tuple) visit
      (q1.query_loop3_loop0_loop0_loop0.body inputs mc t)
      (by intros; rfl) hlo (by simpa only [Nat.mul_one] using hsize) hvisit

@[step]
theorem enumerate_t_spec (inputs : Vec (Vec KeyRow)) (groups : Vec (Usize × Usize))
    (acc : Vec RowMcTMiIdx) (mc : Usize) (hbound : GroupBounds inputs groups)
    (hmc : mc.val < inputs.val[0]!.val.length)
    (hsize : acc.val.length +
      (groups.val[1]!.2.val - groups.val[1]!.1.val) *
        (groups.val[2]!.2.val - groups.val[2]!.1.val) ≤ Usize.max) :
    q1.query_loop3_loop0_loop0
      { start := groups.val[1]!.1, «end» := groups.val[1]!.2 } inputs acc groups mc
      ⦃ res => res.val.length = acc.val.length +
        (groups.val[1]!.2.val - groups.val[1]!.1.val) *
          (groups.val[2]!.2.val - groups.val[2]!.1.val) ∧
        ∀ tuple, tuple ∈ ↟res ↔ tuple ∈ ↟acc ∨
          ∃ t, groups.val[1]!.1.val ≤ t ∧ t < groups.val[1]!.2.val ∧
            ∃ mi, groups.val[2]!.1.val ≤ mi ∧ mi < groups.val[2]!.2.val ∧
              EmittedRow inputs mc.val t mi tuple ⦄ := by
  unfold q1.query_loop3_loop0_loop0
  let visit : Range Usize → Usize → Vec RowMcTMiIdx →
      Result (ControlFlow (Range Usize × Vec RowMcTMiIdx) (Vec RowMcTMiIdx)) :=
      fun iter t res => do
    let (lo, hi) ← Vec.index (SliceIndexUsizeSlice (Usize × Usize)) groups 2#usize
    let res1 ← q1.query_loop3_loop0_loop0_loop0
      { start := lo, «end» := hi } inputs res mc t
    ok (cont (iter, res1))
  apply range_enumerate_spec groups.val[1]!.1 groups.val[1]!.2 acc
    (groups.val[2]!.2.val - groups.val[2]!.1.val)
    (fun res tuple => tuple ∈ ↟res)
    (fun t tuple => ∃ mi, groups.val[2]!.1.val ≤ mi ∧
      mi < groups.val[2]!.2.val ∧ EmittedRow inputs mc.val t mi tuple)
    visit _ (by intros; rfl) (hbound.2.2 1 (by omega)).1 hsize
  intro iter t res ht0 ht1 hcap
  dsimp only [visit]
  have hgroups : 2 < groups.val.length := by have := hbound.2.1; omega
  step as ⟨lo, hi, hg⟩
  have hg' : groups.val[2]! = (lo, hi) := by grind
  have hb2 := hbound.2.2 2 (by omega)
  rw [hg'] at hb2
  have ht : t.val < inputs.val[1]!.val.length := by
    have := (hbound.2.2 1 (by omega)).2
    omega
  have hcap' : res.val.length + (hi.val - lo.val) ≤ Usize.max := by
    simpa only [hg'] using hcap
  step with enumerate_mi_spec inputs res mc t lo hi hbound.1 hmc ht
    hb2.1 hb2.2 hcap' as ⟨res1, hlen1, hmem1⟩
  refine ⟨res1, rfl, ?_, ?_⟩
  · simpa only [hg'] using hlen1
  · intro tuple
    simpa only [hg'] using hmem1 tuple

/-- Enumerate the full product of three bounded groups, retaining duplicate rows. -/
@[step]
theorem enumerate_group_spec (inputs : Vec (Vec KeyRow)) (groups : Vec (Usize × Usize))
    (acc : Vec RowMcTMiIdx) (hbound : GroupBounds inputs groups)
    (hsize : acc.val.length + groupCost groups ≤ Usize.max) :
    q1.query_loop3_loop0
      { start := groups.val[0]!.1, «end» := groups.val[0]!.2 } inputs acc groups
      ⦃ res => res.val.length = acc.val.length + groupCost groups ∧
        ∀ tuple, tuple ∈ ↟res ↔ tuple ∈ ↟acc ∨ emittedWitness inputs groups tuple ⦄ := by
  unfold q1.query_loop3_loop0
  let visit : Range Usize → Usize → Vec RowMcTMiIdx →
      Result (ControlFlow (Range Usize × Vec RowMcTMiIdx) (Vec RowMcTMiIdx)) :=
      fun iter mc res => do
    let (lo, hi) ← Vec.index (SliceIndexUsizeSlice (Usize × Usize)) groups 1#usize
    let res1 ← q1.query_loop3_loop0_loop0
      { start := lo, «end» := hi } inputs res groups mc
    ok (cont (iter, res1))
  have hvisit : ∀ iter mc res,
      groups.val[0]!.1.val ≤ mc.val → mc.val < groups.val[0]!.2.val →
      res.val.length + (groups.val[1]!.2.val - groups.val[1]!.1.val) *
        (groups.val[2]!.2.val - groups.val[2]!.1.val) ≤ Usize.max →
      visit iter mc res ⦃ r =>
        ∃ res1, r = cont (iter, res1) ∧ res1.val.length = res.val.length +
          (groups.val[1]!.2.val - groups.val[1]!.1.val) *
            (groups.val[2]!.2.val - groups.val[2]!.1.val) ∧
          ∀ tuple, tuple ∈ ↟res1 ↔ tuple ∈ ↟res ∨
            ∃ t, groups.val[1]!.1.val ≤ t ∧ t < groups.val[1]!.2.val ∧
              ∃ mi, groups.val[2]!.1.val ≤ mi ∧ mi < groups.val[2]!.2.val ∧
                EmittedRow inputs mc.val t mi tuple ⦄ := by
    intro iter mc res hmc0 hmc1 hcap
    dsimp only [visit]
    have hgroups : 1 < groups.val.length := by have := hbound.2.1; omega
    step as ⟨lo, hi, hg⟩
    have hg' : groups.val[1]! = (lo, hi) := by grind
    have hmc : mc.val < inputs.val[0]!.val.length := by
      have := (hbound.2.2 0 (by omega)).2
      omega
    have hlo : lo = groups.val[1]!.1 := (congrArg Prod.fst hg').symm
    have hhi : hi = groups.val[1]!.2 := (congrArg Prod.snd hg').symm
    rw [hlo, hhi]
    step with enumerate_t_spec inputs groups res mc hbound hmc hcap
      as ⟨res1, hlen1, hmem1⟩
    exact ⟨res1, rfl, hlen1, hmem1⟩
  simpa only [groupCost, emittedWitness, Nat.mul_assoc] using
    range_enumerate_spec groups.val[0]!.1 groups.val[0]!.2 acc
      ((groups.val[1]!.2.val - groups.val[1]!.1.val) *
        (groups.val[2]!.2.val - groups.val[2]!.1.val))
      (fun res tuple => tuple ∈ ↟res)
      (fun mc tuple => ∃ t, groups.val[1]!.1.val ≤ t ∧ t < groups.val[1]!.2.val ∧
        ∃ mi, groups.val[2]!.1.val ≤ mi ∧ mi < groups.val[2]!.2.val ∧
          EmittedRow inputs mc t mi tuple)
      visit (q1.query_loop3_loop0.body inputs groups)
      (by intros; rfl) (hbound.2.2 0 (by omega)).1
      (by simpa only [groupCost, Nat.mul_assoc] using hsize) hvisit

#print axioms enumerate_group_spec

end JoblightSortMergeQ1
