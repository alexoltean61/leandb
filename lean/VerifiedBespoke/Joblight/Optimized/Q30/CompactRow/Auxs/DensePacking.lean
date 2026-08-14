import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.DenseRanges

open Aeneas Aeneas.Std
open joblight_optimized_compact_q30.optimized.compact.q30 (DenseTitleIndex)

namespace JoblightCompactRowQ30_optimized

private theorem title_count_eq_slot_count (titles : List KeyRow) (movie : I32) :
    titleCount titles movie = (denseSlots titles).count (denseKey movie) := by
  induction titles with
  | nil => rfl
  | cons row rows ih =>
    have hcons : denseSlots (row :: rows) = denseKey row.1 :: denseSlots rows := rfl
    rw [hcons]
    by_cases h : row.1 = movie
    · rw [h, List.count_cons_self, ← ih]
      simp [titleCount, payloads, h]
    · have hne : denseKey row.1 ≠ denseKey movie := fun e => h (denseKey_injective e)
      rw [List.count_cons_of_ne hne, ← ih]
      simp [titleCount, payloads, h]

/-- The dense range table and packed payloads implement the same key lookup
as the list model. Each qualifying title key occurs at most once. -/
theorem dense_rep_of_packing (titles companies : List KeyRow) (size : Nat)
    (idx : DenseTitleIndex) (hnodup : (denseSlots titles).Nodup)
    (hslots : ∀ j ∈ denseSlots titles, j < size)
    (hranges : DenseRangesRep size size (denseRows (denseSlots titles) companies) idx.ranges)
    (hvals : idx.companies.val =
      packedPayloads (denseRows (denseSlots titles) companies) (List.range size)) :
    DenseRep idx titles companies := by
  have hpos (movie : I32) :
      0 < titleCount titles movie ↔ denseKey movie ∈ denseSlots titles := by
    rw [title_count_eq_slot_count, List.count_pos_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro movie
    rw [title_count_eq_slot_count]
    exact List.nodup_iff_count.mp hnodup _
  · intro movie hmovie
    rw [hranges.1]
    exact hslots _ ((hpos movie).mp hmovie)
  · intro movie range hget
    have hlt := (List.getElem?_eq_some_iff.mp hget).1
    rw [hranges.1] at hlt
    let rows := denseRows (denseSlots titles) companies
    have hk : (List.range size)[denseKey movie]? = some (denseKey movie) :=
      List.getElem?_range hlt
    obtain ⟨hstart, hstop⟩ := hranges.2 (denseKey movie) range hget
    change range.start.val = baseOffset rows (List.range size) (denseKey movie) at hstart
    change range.end.val = range.start.val + (payloads rows (denseKey movie)).length at hstop
    refine ⟨by omega, ?_, ?_⟩
    · rw [hstop, hstart, hvals]
      exact baseOffset_payload_bound rows (List.range size) hk
    · rw [hstop, Nat.add_sub_cancel_left, hstart, hvals]
      rw [packedPayloads_slice rows (List.range size) hk]
      by_cases hp : 0 < titleCount titles movie
      · rw [if_pos hp]
        exact denseRows_payloads _ _ _ ((hpos movie).mp hp)
      · rw [if_neg hp]
        exact denseRows_payloads_absent _ _ _ (fun hm => hp ((hpos movie).mpr hm))

end JoblightCompactRowQ30_optimized
