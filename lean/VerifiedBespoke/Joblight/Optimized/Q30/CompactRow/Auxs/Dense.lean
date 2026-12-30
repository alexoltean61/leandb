import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Filter
import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.DenseSize
import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Initialize
import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.MarkTitles
import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Execution

open Aeneas Aeneas.Std
open joblight_optimized_compact_q30
open optimized.compact.q30

namespace JoblightCompactRowQ30_optimized

/-- The constructor's range and payload phase after direct addressing has
validated the title keys and marked the occupied slots. -/
def denseBuildRanges (companies : alloc.vec.Vec (I32 × I32))
    (marked : alloc.vec.Vec U32) : Result (Option DenseTitleIndex) := do
  let counts ← DenseTitleIndex.new_loop1 ⟨0#usize, companies.len⟩ companies marked
  let (positions, total, ranges) ← DenseTitleIndex.new_loop2
    ⟨0#usize, counts.len⟩ counts 0#u32 (alloc.vec.Vec.with_capacity CompanyRange counts.len)
  let size ← lift (UScalar.cast .Usize total)
  let values ← DenseTitleIndex.new_loop3
    ⟨0#usize, size⟩ (alloc.vec.Vec.with_capacity I32 size)
  let payloads ← DenseTitleIndex.new_loop4 ⟨0#usize, companies.len⟩ companies positions values
  Result.ok (some ⟨ranges, payloads⟩)

theorem dense_new_of_ranges (db : CompactDb)
    (titles : alloc.vec.Vec (I32 × I32))
    (hbuild : db.movie_companies.val.length < U32.max →
      ∀ size : Nat, size ≤ 4194304 → (∀ t ∈ titles.val, denseSlot t.1 < size) →
      ∀ marked : alloc.vec.Vec U32,
        MarkedTitles size (titles.val.map fun t => denseSlot t.1) marked →
        denseBuildRanges db.movie_companies marked ⦃ found =>
          ∀ idx, found = some idx → DenseMatches db idx ⦄) :
    DenseTitleIndex.new titles db.movie_companies ⦃ found =>
      ∀ idx, found = some idx → DenseMatches db idx ⦄ := by
  unfold DenseTitleIndex.new
  simp only [lift, bind_tc_ok]
  split
  · simp
  · rename_i hcap
    have hcompanies : db.movie_companies.val.length < U32.max := by
      have ht' : (UScalar.cast .Usize core.num.U32.MAX).val = U32.max := by
        rw [U32.cast_Usize_val_eq]
        simp only [ core.num.U32.MAX, UScalar.ofNat, UScalar.val,
          U32.rMax, U32.max, U32.numBits, UScalarTy.U32_numBits_eq]
        rfl
      change ¬ (UScalar.cast .Usize core.num.U32.MAX).val ≤ db.movie_companies.val.length at hcap
      omega
    step with compact_dense_size as ⟨answer, hsize⟩
    cases answer with
    | none => simp
    | some size =>
      obtain ⟨hs, hb⟩ := hsize size rfl
      have hb' : ∀ t ∈ titles.val, denseSlot t.1 < size.val := by
        intro t ht'
        obtain ⟨hn, hlt⟩ := hb t ht'
        have hcast := IScalar.hcast_inBounds_spec .Usize t.1
          ⟨hn, by rw [UScalar.max_USize_eq]; scalar_tac⟩
        simp only [lift, WP.spec_ok] at hcast
        change denseSlot t.1 < size.val
        unfold denseSlot
        omega
      step with dense_zero_positions as ⟨zeros, hz⟩
      step with mark_titles_spec titles zeros size.val hz hb' as ⟨unique, marked, hm⟩
      split
      · rename_i hu
        exact hbuild hcompanies size.val hs hb' marked (hm hu)
      · simp

def densePayloads (slot : Nat) (rows : List (I32 × I32)) : List I32 :=
  (rows.filter fun row => decide (denseSlot row.1 = slot)).map Prod.snd

theorem densePayloads_append (slot : Nat) (rows : List (I32 × I32)) (row : I32 × I32) :
    densePayloads slot (rows ++ [row]) =
      densePayloads slot rows ++ (if denseSlot row.1 = slot then [row.2] else []) := by
  by_cases h : denseSlot row.1 = slot <;> simp [densePayloads, h]

private theorem densePayloads_length_le (slot : Nat) (rows : List (I32 × I32)) :
    (densePayloads slot rows).length ≤ rows.length := by
  simp only [densePayloads, List.length_map]
  exact List.length_filter_le _ _

def DenseCounts (size : Nat) (slots : List Nat) (rows : List (I32 × I32))
    (positions : alloc.vec.Vec U32) : Prop :=
  positions.val.length = size ∧ ∀ i < size,
    (positions.val[i]?).map UScalar.val = some
      (if i ∈ slots then (densePayloads i rows).length + 1 else 0)

private theorem denseCounts_skip {size : Nat} {slots : List Nat} {rows : List (I32 × I32)}
    {p : alloc.vec.Vec U32} {row : I32 × I32} (h : DenseCounts size slots rows p)
    (hmiss : denseSlot row.1 ∉ slots ∨ size ≤ denseSlot row.1) :
    DenseCounts size slots (rows ++ [row]) p := by
  refine ⟨h.1, ?_⟩
  intro i hi
  have hp := h.2 i hi
  by_cases hm : i ∈ slots
  · have hne : denseSlot row.1 ≠ i := by
      intro he
      rw [he] at hmiss
      exact hmiss.elim (fun hn => hn hm) (Nat.not_le_of_gt hi)
    simpa only [if_pos hm, densePayloads_append, if_neg hne, List.append_nil] using hp
  · simpa only [if_neg hm] using hp

private theorem denseCounts_write {size : Nat} {slots : List Nat} {rows : List (I32 × I32)}
    {p : alloc.vec.Vec U32} {row : I32 × I32} (next : U32)
    (h : DenseCounts size slots rows p) (hk : denseSlot row.1 < size) (hm : denseSlot row.1 ∈ slots)
    (hv : next.val = (densePayloads (denseSlot row.1) rows).length + 2) :
    DenseCounts size slots (rows ++ [row]) (p.set (IScalar.hcast .Usize row.1) next) := by
  refine ⟨by simpa using h.1, ?_⟩
  intro i hi
  have hidx : denseSlot row.1 < p.val.length := h.1.symm ▸ hk
  simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set]
  change Option.map UScalar.val
    (if denseSlot row.1 = i then if denseSlot row.1 < p.val.length then some next else none
      else p.val[i]?) = _
  by_cases he : denseSlot row.1 = i
  · subst i
    simp only [hidx, hm, hv, densePayloads_append, if_true, Option.map_some,
      List.length_append, List.length_singleton]
  · simpa only [if_neg he, densePayloads_append, List.append_nil] using h.2 i hi

theorem dense_count_companies (companies : alloc.vec.Vec (I32 × I32)) (p : alloc.vec.Vec U32)
    (size : Nat) (slots : List Nat) (hp : MarkedTitles size slots p)
    (hcap : companies.val.length < U32.max) :
    DenseTitleIndex.new_loop1 ⟨0#usize, companies.len⟩ companies p ⦃ counts =>
      DenseCounts size slots companies.val counts ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun (r, pos) => r.end.val = companies.val.length ∧ r.start.val ≤ r.end.val ∧
      DenseCounts size slots (companies.val.take r.start.val) pos)
    (measure := fun (r, _) => r.end.val - r.start.val)
  · rintro ⟨r, pos⟩ ⟨he, hs, hpos⟩
    unfold DenseTitleIndex.new_loop1.body
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨next, r', hn, he'⟩
    by_cases h : r.start.val < r.end.val
    · simp only [if_pos h] at hn
      obtain ⟨ho, hstep⟩ := hn
      simp only [ho, lift, bind_tc_ok]
      have hi : r.start.val < companies.val.length := by omega
      step as ⟨key, value, hrow⟩
      let k := IScalar.hcast .Usize key
      have htake : companies.val.take r'.start.val = companies.val.take r.start.val ++ [(key, value)] := by
        rw [hstep, List.take_succ_eq_append_getElem hi, ← hrow]
      have hlen := hpos.1
      have hend' : r'.end.val = companies.val.length := by simpa only [he'] using he
      have hstart' : r'.start.val ≤ r'.end.val := by rw [he', hstep]; omega
      have hdecr : r'.end.val - r'.start.val < r.end.val - r.start.val := by rw [he', hstep]; omega
      split
      · rename_i hk'
        have hk'' : k.val < pos.val.length := hk'
        have hk : denseSlot key < size := by change k.val < size; omega
        step as ⟨count, hcount⟩
        have hc : count.val = if denseSlot key ∈ slots then
            (densePayloads (denseSlot key) (companies.val.take r.start.val)).length + 1 else 0 := by
          have hh := hpos.2 (denseSlot key) hk
          change (pos.val[k.val]?).map UScalar.val = _ at hh
          rw [List.getElem?_eq_getElem hk'', Option.map_some, Option.some.injEq] at hh
          simpa only [hcount] using hh
        split
        · rename_i hmark
          have hnonzero : count ≠ 0#u32 := bne_iff_ne.mp hmark
          have hm : denseSlot key ∈ slots := by
            by_contra hmiss
            have hz : count.val = 0 := by simpa only [if_neg hmiss] using hc
            exact hnonzero (UScalar.eq_of_val_eq (by simpa using hz))
          have hcountVal : count.val =
              (densePayloads (denseSlot key) (companies.val.take r.start.val)).length + 1 := by
            simpa only [if_pos hm] using hc
          have hfit : count.val + 1 ≤ U32.max := by
            have hle := densePayloads_length_le (denseSlot key) (companies.val.take r.start.val)
            rw [List.length_take] at hle
            omega
          step as ⟨updated, hu⟩
          step as ⟨_, write, _, hw⟩
          refine ⟨hend', hstart', ?_, hdecr⟩
          rw [hw, htake]
          exact denseCounts_write updated hpos hk hm (by
            change updated.val = (densePayloads (denseSlot key) (companies.val.take r.start.val)).length + 2
            omega)
        · rename_i hmark
          have hzero : count.val = 0 := by
            have hzero : count = 0#u32 := by simpa only [bne_iff_ne, not_not] using hmark
            simp [hzero]
          have hmiss : denseSlot key ∉ slots := by
            intro hm
            simp only [if_pos hm] at hc
            omega
          exact ⟨hend', hstart', htake.symm ▸ denseCounts_skip hpos (Or.inl hmiss), hdecr⟩
      · rename_i hkey
        have hk : size ≤ denseSlot key := by
          change ¬ k.val < pos.val.length at hkey
          change size ≤ k.val
          omega
        exact ⟨hend', hstart', htake.symm ▸ denseCounts_skip hpos (Or.inr hk), hdecr⟩
    · simp only [if_neg h] at hn
      obtain ⟨ho, _⟩ := hn
      simp only [ho, WP.spec_ok]
      have hf : companies.val.take r.start.val = companies.val := List.take_of_length_le (by omega)
      simpa only [hf] using hpos
  · refine ⟨by simp, by simp, hp.1, ?_⟩
    intro i hi
    rw [hp.2.2 i hi]
    by_cases hm : i ∈ slots <;> simp [hm, densePayloads]

def denseWeight (slots : List Nat) (rows : List (I32 × I32)) (i : Nat) : Nat :=
  if i ∈ slots then (densePayloads i rows).length else 0

def denseOffset (slots : List Nat) (rows : List (I32 × I32)) (i : Nat) : Nat :=
  ((List.range i).map (denseWeight slots rows)).sum

theorem denseOffset_succ (slots : List Nat) (rows : List (I32 × I32)) (i : Nat) :
    denseOffset slots rows (i + 1) = denseOffset slots rows i + denseWeight slots rows i := by
  simp only [denseOffset, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton]

theorem denseOffset_mono (slots : List Nat) (rows : List (I32 × I32)) {i j : Nat} (h : i ≤ j) :
    denseOffset slots rows i ≤ denseOffset slots rows j := by
  induction h with
  | refl => rfl
  | step h ih => rw [denseOffset_succ]; omega

private theorem denseWeight_cons (slots : List Nat) (rows : List (I32 × I32)) (i : Nat)
    (row : I32 × I32) :
    denseWeight slots (row :: rows) i = denseWeight slots rows i +
      (if denseSlot row.1 = i ∧ i ∈ slots then 1 else 0) := by
  by_cases hm : i ∈ slots <;> by_cases he : denseSlot row.1 = i <;>
    simp [denseWeight, densePayloads, hm, he, Nat.add_comm]

private theorem denseSum_step (indices slots : List Nat) (h : indices.Nodup)
    (rows : List (I32 × I32)) (row : I32 × I32) :
    ((indices.map (denseWeight slots (row :: rows))).sum) ≤
      (indices.map (denseWeight slots rows)).sum + (if denseSlot row.1 ∈ indices then 1 else 0) := by
  induction indices with
  | nil => simp
  | cons i tail ih =>
    obtain ⟨hnot, hn⟩ := List.nodup_cons.mp h
    have hs := ih hn
    simp only [List.map_cons, List.sum_cons, denseWeight_cons]
    by_cases he : denseSlot row.1 = i
    · subst i
      simp only [List.mem_cons, true_or, if_true, hnot, if_false, Nat.add_zero] at hs ⊢
      split <;> omega
    · simp only [List.mem_cons, he, false_or, false_and, if_false, Nat.add_zero]
      omega

theorem denseOffset_le (slots : List Nat) (rows : List (I32 × I32)) (i : Nat) :
    denseOffset slots rows i ≤ rows.length := by
  induction rows with
  | nil =>
    induction i with
    | zero => rfl
    | succ i ih => rw [denseOffset_succ]; simpa [denseWeight, densePayloads] using ih
  | cons row rows ih =>
    have h := denseSum_step (List.range i) slots List.nodup_range rows row
    change denseOffset slots (row :: rows) i ≤ _ at h
    change denseOffset slots (row :: rows) i ≤ rows.length + 1
    split at h <;> exact h.trans (by unfold denseOffset at ih; omega)

def DenseRanges (slots : List Nat) (rows : List (I32 × I32)) (n : Nat)
    (ranges : alloc.vec.Vec CompanyRange) : Prop :=
  ranges.val.length = n ∧ ∀ i < n,
    (ranges.val[i]?).map (fun r => (r.start.val, r.end.val)) =
      some (denseOffset slots rows i, denseOffset slots rows (i + 1))

def DenseCursors (slots : List Nat) (rows : List (I32 × I32)) (size upto : Nat)
    (cursors : alloc.vec.Vec U32) : Prop :=
  cursors.val.length = size ∧ ∀ i < size,
    (cursors.val[i]?).map UScalar.val = some
      (if i < upto then (if denseWeight slots rows i = 0 then 0 else denseOffset slots rows i + 1)
       else if i ∈ slots then (densePayloads i rows).length + 1 else 0)

private theorem denseCursor_write (slots : List Nat) (rows : List (I32 × I32))
    (size : Nat) (cursors : alloc.vec.Vec U32) (i : Usize) (cursor : U32)
    (h : DenseCursors slots rows size i.val cursors) (hi : i.val < size)
    (hv : cursor.val = if denseWeight slots rows i.val = 0 then 0 else denseOffset slots rows i.val + 1) :
    DenseCursors slots rows size (i.val + 1) (cursors.set i cursor) := by
  refine ⟨by simpa using h.1, ?_⟩
  intro j hj
  by_cases he : i.val = j
  · subst j
    have hfit : i.val < cursors.val.length := h.1.symm ▸ hi
    simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set, if_true, if_pos hfit, Option.map_some,
      hv, if_pos (Nat.lt_succ_self _)]
  · have hiff : j < i.val + 1 ↔ j < i.val := by omega
    simpa only [alloc.vec.Vec.set_val_eq, List.getElem?_set, if_neg he, hiff] using h.2 j hj

private theorem denseRange_push (slots : List Nat) (rows : List (I32 × I32))
    (ranges ranges' : alloc.vec.Vec CompanyRange) (i : Nat) (entry : CompanyRange)
    (h : DenseRanges slots rows i ranges) (hpush : ranges'.val = ranges.val ++ [entry])
    (hf : entry.start.val = denseOffset slots rows i)
    (hl : entry.end.val = denseOffset slots rows (i + 1)) :
    DenseRanges slots rows (i + 1) ranges' := by
  refine ⟨by simp [hpush, h.1], ?_⟩
  intro j hj
  by_cases hs : j < i
  · have hb : j < ranges.val.length := h.1.symm ▸ hs
    simpa only [hpush, List.getElem?_append_left hb] using h.2 _ hs
  · have he : j = i := by omega
    subst j
    simp [hpush, h.1, hf, hl]

theorem dense_ranges (rows : List (I32 × I32)) (slots : List Nat)
    (size : Usize) (counts : alloc.vec.Vec U32) (hc : DenseCounts size.val slots rows counts)
    (hcap : rows.length < U32.max) :
    DenseTitleIndex.new_loop2 ⟨0#usize, size⟩ counts 0#u32
      (alloc.vec.Vec.with_capacity CompanyRange size) ⦃ cursors total ranges =>
        total.val = denseOffset slots rows size.val ∧ DenseRanges slots rows size.val ranges ∧
          DenseCursors slots rows size.val size.val cursors ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun (r, cursors, total, ranges) => r.end = size ∧ r.start.val ≤ size.val ∧
      total.val = denseOffset slots rows r.start.val ∧ DenseRanges slots rows r.start.val ranges ∧
      DenseCursors slots rows size.val r.start.val cursors)
    (measure := fun (r, _, _, _) => r.end.val - r.start.val)
  · rintro ⟨r, cursors, total, ranges⟩ ⟨he, hs, ht, hr, hcur⟩
    unfold DenseTitleIndex.new_loop2.body
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨next, r', hn, he'⟩
    by_cases h : r.start.val < r.end.val
    · simp only [if_pos h] at hn
      obtain ⟨ho, hstep⟩ := hn
      simp only [ho]
      have hkey : r.start.val < size.val := by simpa only [he] using h
      have hcurLen := hcur.1
      have hfit : r.start.val < cursors.val.length := by omega
      step as ⟨count, hcount⟩
      have hval : count.val = if r.start.val ∈ slots then
          (densePayloads r.start.val rows).length + 1 else 0 := by
        simpa only [List.getElem?_eq_getElem hfit, Option.map_some, Option.some.injEq, ← hcount,
          if_neg (Nat.lt_irrefl _)] using hcur.2 _ hkey
      have hweight : denseWeight slots rows r.start.val = count.val - 1 := by
        by_cases hm : r.start.val ∈ slots <;> simp [denseWeight, hm, hval]
      have hsum := denseOffset_le slots rows (r.start.val + 1)
      have hsumEq : denseOffset slots rows (r.start.val + 1) = total.val + (count.val - 1) := by
        rw [denseOffset_succ, ← ht, hweight]
      have hsum' : total.val + (count.val - 1) ≤ rows.length := by
        rwa [denseOffset_succ, ← ht, hweight] at hsum
      have htotal : total.val + 1 ≤ U32.max := by omega
      have hstepBody :
          (if count > 1#u32 then do
            let n ← count - 1#u32
            let total' ← total + n
            let cursor ← total + 1#u32
            let (_, write) ← cursors.index_mut_usize r.start
            Result.ok (write cursor, total')
          else do
            let (_, write) ← cursors.index_mut_usize r.start
            Result.ok (write 0#u32, total)) ⦃ new total' =>
            total'.val = denseOffset slots rows (r.start.val + 1) ∧
              DenseCursors slots rows size.val (r.start.val + 1) new ⦄ := by
        split
        · rename_i hnz
          have hnz' : 1 < count.val := by scalar_tac
          step as ⟨n, hn⟩
          step as ⟨total', ht'⟩
          step as ⟨cursor, hc'⟩
          step as ⟨_, write, _, hw⟩
          refine ⟨by omega, ?_⟩
          rw [hw]
          exact denseCursor_write slots rows size.val cursors r.start cursor hcur hkey
            (by rw [hweight, if_neg (by omega), ← ht]; exact hc')
        · rename_i hnz
          have hnz' : count.val ≤ 1 := by scalar_tac
          step as ⟨_, write, _, hw⟩
          refine ⟨by omega, ?_⟩
          rw [hw]
          exact denseCursor_write slots rows size.val cursors r.start 0#u32 hcur hkey
            (by rw [hweight, if_pos (by omega)]; simp)
      step with hstepBody as ⟨pos, total', ht', hp⟩
      have hmax : size.val ≤ Usize.max := by scalar_tac
      have hpush : ranges.val.length < Usize.max := by have := hr.1; omega
      step as ⟨ranges', happ⟩
      refine ⟨he'.trans he, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hstep]; omega
      · rwa [hstep]
      · rw [hstep]
        exact denseRange_push _ _ ranges ranges' _ _ hr happ ht ht'
      · rwa [hstep]
      · rw [he', hstep]; omega
    · simp only [if_neg h] at hn
      obtain ⟨ho, _⟩ := hn
      simp only [ho, WP.spec_ok]
      have hf : r.start.val = size.val := by rw [he] at h; omega
      simpa only [hf] using And.intro ht (And.intro hr hcur)
  · refine ⟨rfl, by simp, by simp [denseOffset], by simp [DenseRanges, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new], ?_⟩
    refine ⟨hc.1, ?_⟩
    simpa only [show (0#usize : Usize).val = 0 by simp, Nat.not_lt_zero, if_false] using hc.2

end JoblightCompactRowQ30_optimized
