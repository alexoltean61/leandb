import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Generated

open Aeneas Aeneas.Std
open joblight_optimized_compact_q30
open optimized.compact.q30

namespace JoblightCompactRowQ30_optimized
set_option maxHeartbeats 1000000

def denseSlot (key : I32) : Nat := (IScalar.hcast .Usize key).val

def MarkedTitles (size : Nat) (slots : List Nat) (positions : alloc.vec.Vec U32) : Prop :=
  positions.val.length = size ∧ slots.Nodup ∧
    ∀ i < size, positions.val[i]? = some (if i ∈ slots then 1#u32 else 0#u32)

private theorem MarkedTitles.insert {size : Nat} {seen : List Nat} {p : alloc.vec.Vec U32}
    (h : MarkedTitles size seen p) (key : Usize) (hkey : key.val < size)
    (hfresh : key.val ∉ seen) : MarkedTitles size (seen ++ [key.val]) (p.set key 1#u32) := by
  obtain ⟨hlen, hnodup, hmarked⟩ := h
  have hidx : key.val < p.val.length := hlen ▸ hkey
  refine ⟨by simp [hlen], ?_, ?_⟩
  · simp [List.nodup_append, hnodup]
    exact fun a ha he => hfresh (he ▸ ha)
  · intro j hj
    simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set]
    by_cases hjk : key.val = j
    · simp [← hjk, hidx]
    · have hjne : j ≠ key.val := Ne.symm hjk
      simp only [hjk, if_false, List.mem_append, List.mem_singleton, hjne, or_false]
      exact hmarked j hj

theorem mark_titles_spec (titles : alloc.vec.Vec (I32 × I32)) (positions : alloc.vec.Vec U32)
    (size : Nat) (hz : positions.val = List.replicate size 0#u32)
    (hb : ∀ t ∈ titles.val, denseSlot t.1 < size) :
    mark_titles titles positions ⦃ unique positions' => unique = true →
      MarkedTitles size (titles.val.map fun t => denseSlot t.1) positions' ⦄ := by
  unfold mark_titles
  apply loop.spec_decr_nat
    (inv := fun (r, p) => r.end.val = titles.val.length ∧ r.start.val ≤ r.end.val ∧
      MarkedTitles size ((titles.val.take r.start.val).map fun t => denseSlot t.1) p)
    (measure := fun (r, _) => r.end.val - r.start.val)
  · rintro ⟨r, p⟩ ⟨hend, hstart, hlen, hnodup, hmarked⟩
    unfold mark_titles_loop.body
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨o, r', ho, he⟩
    by_cases h : r.start.val < r.end.val
    · simp only [if_pos h] at ho
      obtain ⟨hn, hs⟩ := ho
      simp only [hn, lift, bind_tc_ok]
      have hi : r.start.val < titles.val.length := by omega
      step as ⟨id, payload, hget⟩
      let key := IScalar.hcast .Usize id
      have hmem : (id, payload) ∈ titles.val := hget.symm ▸ List.getElem_mem hi
      have hkey : key.val < size := hb (id, payload) hmem
      have hidx : key.val < p.val.length := by omega
      step with alloc.vec.Vec.index_usize_spec p key hidx as ⟨mark, hm⟩
      have hvalue : mark = (if key.val ∈ (titles.val.take r.start.val).map
          (fun t => denseSlot t.1) then 1#u32 else 0#u32) := by
        simpa only [List.getElem?_eq_getElem hidx, Option.some.injEq, hm] using hmarked key.val hkey
      split
      · simp
      · rename_i hzmark
        have hnotmem : key.val ∉ (titles.val.take r.start.val).map (fun t => denseSlot t.1) := by
          intro hm'
          have h0 : mark = 0#u32 := by
            simp only [bne_iff_ne, not_not] at hzmark
            exact hzmark
          have h1 : mark = 1#u32 := by simpa only [if_pos hm'] using hvalue
          exact (by decide : (0#u32 : U32) ≠ 1#u32) (h0.symm.trans h1)
        step with alloc.vec.Vec.index_mut_usize_spec p key hidx as ⟨_, write, _, hwrite⟩
        have htake : (titles.val.take r'.start.val).map (fun t => denseSlot t.1) =
            (titles.val.take r.start.val).map (fun t => denseSlot t.1) ++ [key.val] := by
          rw [hs, List.take_succ_eq_append_getElem hi, ← hget, List.map_append]
          rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa only [he] using hend
        · rw [hs, he]
          omega
        · simpa only [htake, hwrite] using
            MarkedTitles.insert ⟨hlen, hnodup, hmarked⟩ key hkey hnotmem
        · rw [he, hs]
          omega
    · simp only [if_neg h] at ho
      obtain ⟨hn, _⟩ := ho
      simp only [hn]
      intro _
      have hf : titles.val.take r.start.val = titles.val := List.take_of_length_le (by omega)
      rw [hf] at hnodup hmarked
      exact ⟨hlen, hnodup, hmarked⟩
  · refine ⟨by simp, by simp, ?_⟩

    simp [MarkedTitles, hz, List.getElem?_replicate]

end JoblightCompactRowQ30_optimized
