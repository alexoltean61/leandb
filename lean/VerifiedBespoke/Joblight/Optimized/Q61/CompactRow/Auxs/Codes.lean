import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Auxs.Candidates

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_optimized_compact_q61.optimized

namespace JoblightCompactRowQ61_optimized

set_option maxHeartbeats 1500000

def live (levels : I32 → Nat) (key : I32) : Bool :=
  decide (levels key = 4)

def liveKeys (idx : index.KeyIndex) (levels : I32 → Nat) : List I32 :=
  idx.keys.val.filter (live levels)

private def livePrefix (idx : index.KeyIndex) (levels : I32 → Nat) (n : Nat) : List I32 :=
  (idx.keys.val.take n).filter (live levels)

private theorem livePrefix_succ {idx levels j key} (hk : idx.keys.val[j]? = some key) :
    livePrefix idx levels (j + 1) =
      livePrefix idx levels j ++ (if live levels key then [key] else []) := by
  simp [livePrefix, List.take_add_one, hk, List.filter_append, List.filter_cons]

private def CodeInvariant (idx : index.KeyIndex) (levels : I32 → Nat) (n : Nat)
    (ids : Vec Usize) (groups : Usize) : Prop :=
  ids.val.length = idx.keys.val.length ∧ groups.val = (livePrefix idx levels n).length ∧
  ∀ j (hj : j < idx.keys.val.length),
    ids.val[j]?.map (fun code => code.val) =
      some (if j < n ∧ live levels idx.keys.val[j] then
        (livePrefix idx levels j).length + 1 else 0)

private theorem code_loop_spec (idx : index.KeyIndex) (levels : I32 → Nat)
    (ids : Vec Usize) (c : q61.Candidates)
    (hc : StagesRep c idx levels)
    (hids : ids.val = List.replicate idx.keys.val.length 0#usize) :
    q61.execute_loop3 {start := 0#usize, «end» := ids.len} c.stages ids 0#usize
      ⦃ r => CodeInvariant idx levels idx.keys.val.length r.1 r.2 ⦄ := by
  unfold q61.execute_loop3
  have hlen : ids.val.length = idx.keys.val.length := by simp [hids]
  apply WP.spec_mono (rangeLoop_spec 0#usize ids.len (ids, 0#usize)
    (fun iter s => q61.execute_loop3.body c.stages iter s.1 s.2) id _
    (fun n s => CodeInvariant idx levels n s.1 s.2) (by intros; rfl)
    (by scalar_tac) ?_ ?_)
  · rintro _ ⟨⟨out, count⟩, rfl, h⟩
    change CodeInvariant idx levels ids.val.length out count at h
    simpa only [hlen, id_eq] using h
  · refine ⟨hlen, by simp [livePrefix], ?_⟩
    intro j hj
    simp [hids, hj]
  · rintro iter i ⟨codes, count⟩ _ hi ⟨hcodes, hcount, hinv⟩
    change codes.val.length = idx.keys.val.length at hcodes
    change count.val = (livePrefix idx levels i.val).length at hcount
    change i.val < ids.val.length at hi
    rw [hlen] at hi
    obtain ⟨stored, hs, hval⟩ := stages_get hc (List.getElem?_eq_getElem hi)
    have hindex : i.val < codes.val.length := by rw [hcodes]; exact hi
    have hstage := (List.getElem?_eq_some_iff.mp hs).1
    have hnext := livePrefix_succ (levels := levels) (List.getElem?_eq_getElem hi)
    have hlimit : (livePrefix idx levels i.val).length ≤ i.val :=
      (List.length_filter_le _ _).trans (List.length_take_le _ _)
    simp only [Vec.index_slice_index]
    step as ⟨atStage, hatStage⟩
    have hat : atStage.val = levels idx.keys.val[i.val] := by grind
    split
    next he =>
      have hl : live levels idx.keys.val[i.val] = true := by simp [live, ← hat, he]
      have hinc : count.val + 1 ≤ Usize.max := by
        have := idx.keys.property
        omega
      step as ⟨count', hcount'⟩
      step as ⟨old, back, hold, hback⟩
      rw [hback]
      refine ⟨(codes.set i count', count'), rfl, ?_⟩
      refine ⟨by simpa, ?_, ?_⟩
      · simp [hnext, hl, hcount', hcount]
      · intro j hj
        change ((codes.val.set i.val count')[j]?).map _ = _
        by_cases heq : j = i.val
        · subst j
          rw [List.getElem?_set_self hindex]
          simp [hl, hcount', hcount]
        · rw [List.getElem?_set_ne (Ne.symm heq), hinv j hj]
          have hlt : (j < i.val + 1) ↔ (j < i.val) := by omega
          simp only [hlt]
    next he =>
      have hl : live levels idx.keys.val[i.val] = false := by
        have hn : atStage.val ≠ 4 := by scalar_tac
        simp [live, ← hat, hn]
      refine ⟨(codes, count), rfl, hcodes, ?_, ?_⟩
      · simpa [hnext, hl] using hcount
      · intro j hj
        rw [hinv j hj]
        by_cases heq : j = i.val
        · subst j
          simp [hl]
        · have hlt : (j < i.val + 1) ↔ (j < i.val) := by omega
          simp only [hlt]

private theorem live_rank {idx levels j key} (hk : idx.keys.val[j]? = some key)
    (hl : live levels key = true) :
    (liveKeys idx levels)[(livePrefix idx levels j).length]? = some key := by
  have htake := livePrefix_succ (levels := levels) hk
  simp only [hl, if_true] at htake
  have hsplit := congrArg (List.filter (live levels))
    (List.take_append_drop (j + 1) idx.keys.val)
  rw [List.filter_append] at hsplit
  change livePrefix idx levels (j + 1) ++ _ = liveKeys idx levels at hsplit
  rw [← hsplit, htake, List.append_assoc, List.getElem?_append_right (by omega)]
  simp

/-- The active index ordinals are numbered consecutively starting at one. -/
theorem codes_spec (idx : index.KeyIndex) (levels : I32 → Nat) (c : q61.Candidates)
    (hc : StagesRep c idx levels) (lookup : LookupRep idx) (hn : idx.keys.val.Nodup) :
    (do
      let initial ← index.filled idx.keys.len 0#usize
      q61.execute_loop3 {start := 0#usize, «end» := initial.len} c.stages initial 0#usize)
      ⦃ r => r.2.val = (liveKeys idx levels).length ∧
        GroupCodeRep idx r.1 (liveKeys idx levels) (fun _ => true) ⦄ := by
  apply WP.spec_bind (filled_spec idx.keys.len 0#usize)
  intro initial hi
  have hz : initial.val = List.replicate idx.keys.val.length 0#usize := hi
  apply WP.spec_mono (code_loop_spec idx levels initial c hc hz)
  rintro ⟨ids, count⟩ ⟨hlen, hcount, hcode⟩
  refine ⟨by simpa [livePrefix, liveKeys] using hcount, ?_⟩
  unfold GroupCodeRep join.group_code
  intro key
  simp only [and_true]
  apply WP.spec_bind (lookup key)
  intro found hf
  cases found with
  | none =>
    have hn := hf.1.mp rfl
    refine ⟨iff_of_true rfl (fun hm => hn (List.mem_filter.mp hm).1), ?_⟩
    intro g
    exact iff_of_false (by change 0 ≠ g + 1; omega) (fun hm => hn (List.mem_filter.mp (List.mem_of_getElem? hm)).1)
  | some j =>
    have hj := (hf.2 j).mp rfl
    obtain ⟨hjlt, hjval⟩ := List.getElem?_eq_some_iff.mp hj
    have hids : j.val < ids.val.length := by rw [hlen]; exact hjlt
    simp only [Vec.index_slice_index]
    step as ⟨stored, hstored⟩
    have he := hcode j.val hjlt
    rw [List.getElem?_eq_getElem hids, Option.map_some, Option.some.injEq, ← hstored,
      hjval] at he
    by_cases hl : live levels key = true
    · have hr := live_rank hj hl
      have hn' : (liveKeys idx levels).Nodup := hn.filter _
      simp only [hl, hjlt, and_self, if_true] at he
      refine ⟨iff_of_false (by omega) (by simpa using List.mem_of_getElem? hr), ?_⟩
      intro g
      constructor
      · intro hg
        rwa [show g = (livePrefix idx levels j.val).length by omega]
      · intro hg
        have ha := (List.getElem?_eq_some_iff.mp hg).1
        have hg' := (List.getElem?_inj ha hn').mp (hg.trans hr.symm)
        omega
    · have hnot : key ∉ liveKeys idx levels :=
        fun hm => hl (List.mem_filter.mp hm).2
      simp only [hl, Bool.false_eq_true, and_false, if_false] at he
      refine ⟨iff_of_true he hnot, fun g => ?_⟩
      exact iff_of_false (by omega) (fun hg => hnot (List.mem_of_getElem? hg))

end JoblightCompactRowQ61_optimized
