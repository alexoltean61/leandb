import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.DenseInit
import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Groups

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_optimized_compact_q30
open optimized.compact.q30

namespace JoblightCompactRowQ30_optimized

set_option maxHeartbeats 2000000

/-- Companies in the dense index, in input order and keyed by their physical slots. -/
def denseRows (titles : List Nat) (companies : List KeyRow) : List (Nat × I32) :=
  companies.filterMap fun row =>
    if denseKey row.1 ∈ titles then some (denseKey row.1, row.2) else none

theorem denseRows_append (titles : List Nat) (xs ys : List KeyRow) :
    denseRows titles (xs ++ ys) = denseRows titles xs ++ denseRows titles ys := by
  simp [denseRows, List.filterMap_append]

theorem denseRows_cons (titles : List Nat) (row : KeyRow) (rows : List KeyRow) :
    denseRows titles (row :: rows) = if denseKey row.1 ∈ titles then
      (denseKey row.1, row.2) :: denseRows titles rows else denseRows titles rows := by
  by_cases hm : denseKey row.1 ∈ titles <;> simp [denseRows, hm]

theorem denseRows_length (titles : List Nat) (rows : List KeyRow) :
    (denseRows titles rows).length ≤ rows.length := List.length_filterMap_le _ _

theorem denseRows_payloads_absent (titles : List Nat) (rows : List KeyRow) (j : Nat)
    (h : j ∉ titles) : payloads (denseRows titles rows) j = [] := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rw [denseRows_cons]
    split
    next hp =>
      have hne : denseKey row.1 ≠ j := fun he => h (he ▸ hp)
      simpa only [payloads, List.filterMap_cons, hne, reduceIte] using ih
    · exact ih

theorem denseRows_payloads (titles : List Nat) (rows : List KeyRow) (key : I32)
    (h : denseKey key ∈ titles) : payloads (denseRows titles rows) (denseKey key) =
      payloads rows key := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    by_cases he : row.1 = key
    · simpa [denseRows_cons, he, h, payloads] using ih
    · have hne : denseKey row.1 ≠ denseKey key := fun hp => he (denseKey_injective hp)
      by_cases hm : denseKey row.1 ∈ titles <;>
        simpa [denseRows_cons, payloads, hm, he, hne] using ih

def denseCount (titles : List Nat) (rows : List (Nat × I32)) (j : Nat) : Nat :=
  if j ∈ titles then (payloads rows j).length + 1 else 0

def DenseCountsRep (size : Nat) (positions : Vec U32) (titles : List Nat)
    (rows : List (Nat × I32)) : Prop :=
  positions.val.length = size ∧ ∀ j, j < size → ∃ v,
    positions.val[j]? = some v ∧ v.val = denseCount titles rows j

/-- A zero cursor denotes an empty group. All nonempty groups use one-based cursors. -/
def denseCursor (size : Nat) (rows before : List (Nat × I32)) (j : Nat) : Nat :=
  if (payloads rows j).length = 0 then 0
  else baseOffset rows (List.range size) j + (payloads before j).length + 1

def DenseCursorsRep (size : Nat) (pos : Vec U32) (rows before : List (Nat × I32)) : Prop :=
  pos.val.length = size ∧ ∀ j, j < size → ∃ p,
    pos.val[j]? = some p ∧ p.val = denseCursor size rows before j

theorem denseCount_sub_one (titles : List Nat) (rows : List KeyRow) (j : Nat) :
    denseCount titles (denseRows titles rows) j - 1 =
      (payloads (denseRows titles rows) j).length := by
  by_cases hm : j ∈ titles
  · simp [denseCount, hm]
  · simp [denseCount, hm, denseRows_payloads_absent _ _ _ hm]

private theorem denseCounts_append (size : Nat) (positions : Vec U32) (titles : List Nat)
    (rows : List (Nat × I32)) (slot : Usize) (id : I32) (old next : U32)
    (hm : slot.val ∈ titles) (hslot : slot.val < size)
    (hrep : DenseCountsRep size positions titles rows)
    (hold : positions.val[slot.val]? = some old) (hnext : next.val = old.val + 1) :
    DenseCountsRep size (positions.set slot next) titles (rows ++ [(slot.val, id)]) := by
  refine ⟨by simpa [Vec.set] using hrep.1, ?_⟩
  intro j hj
  obtain ⟨v, hv, hval⟩ := hrep.2 j hj
  have hi : slot.val < positions.val.length := by rw [hrep.1]; exact hslot
  by_cases he : slot.val = j
  · subst j
    have hvold : v = old := by grind
    subst v
    refine ⟨next, by simp [Vec.set, hi], ?_⟩
    simp [denseCount, hm, payloads, List.filterMap_append] at hval ⊢
    omega
  · exact ⟨v, by simpa [Vec.set, List.getElem?_set, he] using hv,
      by simpa [denseCount, payloads, List.filterMap_append, he] using hval⟩

@[step]
theorem dense_count_rows_spec (companies : Vec KeyRow) (size : Nat) (positions : Vec U32)
    (titles : List Nat) (hmarks : DenseMarkRep size positions titles)
    (hslots : ∀ j ∈ titles, j < size) (hcap : companies.val.length < U32.max) :
    DenseTitleIndex.new_loop1 { start := 0#usize, «end» := companies.len } companies positions
      ⦃ result => DenseCountsRep size result titles (denseRows titles companies.val) ⦄ := by
  unfold DenseTitleIndex.new_loop1
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, pos⟩ => iter.end = companies.len ∧ iter.start ≤ iter.end ∧
      DenseCountsRep size pos titles (denseRows titles (companies.val.take iter.start.val)))
    (measure := fun (iter, _) => iter.end.val - iter.start.val)
  · rintro ⟨iter, pos⟩ ⟨hend, hstart, hrep⟩
    dsimp only
    unfold DenseTitleIndex.new_loop1.body
    step
    split
    · simp only [WP.spec_ok]
      have hstop : iter.start.val = companies.val.length := by grind
      simpa [hstop] using hrep
    next i =>
      simp at o_post1
      step as ⟨movie, id, hrow⟩
      let slot := IScalar.hcast .Usize movie
      let before := denseRows titles (companies.val.take iter.start.val)
      have hcur : companies.val[iter.start.val]? = some (movie, id) := by grind
      have ht : companies.val.take iter1.start.val =
          companies.val.take iter.start.val ++ [(movie, id)] := by
        rw [o_post1.2.2, List.take_add_one, hcur]
        rfl
      have hskip (hm : slot.val ∉ titles) :
          denseRows titles (companies.val.take iter1.start.val) = before := by
        have h : denseKey movie ∉ titles := hm
        rw [ht, denseRows_append, denseRows_cons, if_neg h]
        exact List.append_nil _
      simp only [lift, bind_tc_ok]
      split
      next hi =>
        have hslot : slot.val < size := by
          have hlen := hrep.1
          scalar_tac
        obtain ⟨old, hold, holdval⟩ := hrep.2 slot.val hslot
        have hlookup : pos.index_usize slot = ok old := by simp [Vec.index_usize, hold]
        rw [hlookup, bind_tc_ok]
        split
        next hnonzero =>
          have hm : slot.val ∈ titles := by
            by_contra hm
            rw [denseCount, if_neg hm] at holdval
            scalar_tac
          have hwidth : old.val + 1 ≤ U32.max := by
            rw [holdval, denseCount, if_pos hm]
            change (payloads before slot.val).length + 1 + 1 ≤ U32.max
            have hb := List.length_filterMap_le
              (fun row : Nat × I32 => if row.1 = slot.val then some row.2 else none) before
            change (payloads before slot.val).length ≤ before.length at hb
            have hbefore := denseRows_length titles (companies.val.take iter.start.val)
            have htake := List.length_take_le iter.start.val companies.val
            have hcur' := (List.getElem?_eq_some_iff.mp hcur).1
            change before.length ≤ _ at hbefore
            omega
          step as ⟨next, hnext⟩
          have hindex : slot.val < pos.val.length := by rw [hrep.1]; exact hslot
          step as ⟨previous, back, hprevious, hback⟩
          rw [hback]
          refine ⟨by grind, by grind, ?_, by grind⟩
          have hmove : denseRows titles (companies.val.take iter1.start.val) =
              before ++ [(slot.val, id)] := by
            have h : denseKey movie ∈ titles := hm
            rw [ht, denseRows_append, denseRows_cons, if_pos h]
            rfl
          rw [hmove]
          exact denseCounts_append _ _ _ _ _ _ _ _ hm hslot hrep hold (by scalar_tac)
        next hzero =>
          have hm : slot.val ∉ titles := by
            intro hm
            rw [denseCount, if_pos hm] at holdval
            scalar_tac
          simp only [WP.spec_ok]
          exact ⟨by grind, by grind, by simpa only [hskip hm] using hrep, by grind⟩
      next hl =>
        have hm : slot.val ∉ titles := by
          intro hm
          have hslot := hslots slot.val hm
          have hlen := hrep.1
          scalar_tac
        simp only [WP.spec_ok]
        exact ⟨by grind, by grind, by simpa only [hskip hm] using hrep, by grind⟩
  · refine ⟨rfl, by scalar_tac, hmarks.1, ?_⟩
    intro j hj
    obtain ⟨v, hv, hval⟩ := hmarks.2.2 j hj
    exact ⟨v, hv, by simpa [denseCount, denseRows, payloads] using hval⟩

end JoblightCompactRowQ30_optimized
