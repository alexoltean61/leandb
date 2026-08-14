import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Index

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_optimized_compact_q30.optimized
open core.slice.index (SliceIndexUsizeSlice)

namespace JoblightCompactRowQ30_optimized

/- Counting and scattering use the same Rust CSR routines as Q24. The loop invariant
tracks the active rows in the consumed prefix and the remaining suffix. -/

set_option maxHeartbeats 2000000

/-- Mathematical prefix sum of the concrete CSR count vector. -/
def prefixSum (counts : List Usize) (n : Nat) : Nat :=
  ((counts.take n).map (fun x => x.val)).sum

theorem prefixSum_le (counts : List Usize) (n : Nat) :
    prefixSum counts n ≤ (counts.map (fun x => x.val)).sum := by
  have h := congrArg (fun xs : List Usize => (xs.map (fun x => x.val)).sum)
    (List.take_append_drop n counts)
  simp only [List.map_append, List.sum_append] at h
  unfold prefixSum
  omega

theorem prefixSum_succ {counts : List Usize} {n : Nat} {value : Usize}
    (h : counts[n]? = some value) :
    prefixSum counts (n + 1) = prefixSum counts n + value.val := by
  simp [prefixSum, List.take_add_one, h, List.map_append, List.sum_append]

/-- Exact CSR offsets, expressed without machine arithmetic in the specification. -/
def OffsetsRep (offsets counts : Vec Usize) : Prop :=
  offsets.val.map (fun x => x.val) =
    (List.range (counts.val.length + 1)).map (prefixSum counts.val)

@[step]
theorem prefix_offsets_spec (counts : Vec Usize)
    (hgroups : counts.val.length < Usize.max)
    (htotal : (counts.val.map (fun x => x.val)).sum ≤ Usize.max) :
    join.prefix_offsets counts ⦃ offsets => OffsetsRep offsets counts ⦄ := by
  unfold join.prefix_offsets
  step as ⟨offsets, hoffsets⟩
  unfold join.prefix_offsets_loop
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, offsets, sum⟩ =>
      iter.end = counts.len ∧ iter.start ≤ iter.end ∧
      offsets.val.map (fun x => x.val) =
        (List.range (iter.start.val + 1)).map (prefixSum counts.val) ∧
      sum.val = prefixSum counts.val iter.start.val)
    (measure := fun (iter, _, _) => iter.end.val - iter.start.val)
  · rintro ⟨iter, offsets, sum⟩ ⟨hend, hstart, hvals, hsum⟩
    dsimp only
    unfold join.prefix_offsets_loop.body
    step
    split
    · simp only [WP.spec_ok]
      have he : iter.start.val = counts.val.length := by grind
      simpa [OffsetsRep, he] using hvals
    next group =>
      simp at o_post1
      step as ⟨value, hvalue⟩
      have hpref : prefixSum counts.val (iter.start.val + 1) = sum.val + value.val := by
        rw [prefixSum_succ (show counts.val[iter.start.val]? = some value by grind), hsum]
      have hsumcap : sum.val + value.val ≤ Usize.max := by
        rw [← hpref]
        exact (prefixSum_le counts.val _).trans htotal
      step as ⟨sum1, hsum1⟩
      have hlen : offsets.val.length = iter.start.val + 1 := by
        have hh := congrArg List.length hvals
        simpa using hh
      have hcap : offsets.val.length < Usize.max := by
        have hi : iter.start.val < counts.val.length := by grind
        omega
      step as ⟨offsets1, hoffsets1⟩
      refine ⟨by grind, by grind, ?_, ?_, by grind⟩
      · simp only [hoffsets1, List.map_append, List.map_cons, List.map_nil]
        rw [hvals, o_post1.2.2]
        have hr : List.range (iter.start.val + 1 + 1) =
            List.range (iter.start.val + 1) ++ [iter.start.val + 1] := List.range_succ
        rw [hr, List.map_append]
        simp only [List.map_cons, List.map_nil]
        rw [hsum1, ← hpref]
      · rw [o_post1.2.2, hpref]
        scalar_tac
  · simp [hoffsets, prefixSum]

section PayloadLayout

variable {α : Type} [DecidableEq α]

theorem payloads_append (xs ys : List (α × I32)) (key : α) :
    payloads (xs ++ ys) key = payloads xs key ++ payloads ys key := by
  simp [payloads, List.filterMap_append]

theorem payloads_length_le (rows : List (α × I32)) (key : α) :
    (payloads rows key).length ≤ rows.length := List.length_filterMap_le _ _

theorem payloads_append_row (rows : List (α × I32)) (row : α × I32) (key : α) :
    (payloads (rows ++ [row]) key).length =
      (payloads rows key).length + if row.1 = key then 1 else 0 := by
  by_cases h : row.1 = key <;> simp [payloads, h]

/-- Updating one group count is exactly adding that row to the filtered lists. -/
theorem payload_counts_update (rows : List (α × I32)) (keys : List α)
    (hn : keys.Nodup) (row : α × I32) (group : Nat)
    (hkey : keys[group]? = some row.1) :
    (keys.map (fun key => (payloads (rows ++ [row]) key).length)) =
      (keys.map (fun key => (payloads rows key).length)).set group
        ((payloads rows row.1).length + 1) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, List.getElem?_set, List.getElem?_map]
  by_cases hi : group = i
  · subst i
    simp only [if_true, hkey, Option.map_some]
    simp [payloads_append_row]
    exact (List.getElem?_eq_some_iff.mp hkey).1
  · simp only [hi, if_false]
    cases hget : keys[i]? with
    | none => simp
    | some key =>
      simp only [Option.map_some]
      have hne : row.1 ≠ key := by
        intro heq
        obtain ⟨hg, hgkey⟩ := List.getElem?_eq_some_iff.mp hkey
        obtain ⟨hi', hikey⟩ := List.getElem?_eq_some_iff.mp hget
        have : group = i := hn.getElem_inj_iff.mp (hgkey.trans (heq.trans hikey.symm))
        exact hi this
      simp [payloads_append_row, hne]

/-- Exact count-vector contents. -/
def CountsRep (counts : Vec Usize) (keys : List α) (rows : List (α × I32)) : Prop :=
  counts.val.map (fun x => x.val) = keys.map (fun key => (payloads rows key).length)

end PayloadLayout

@[step]
theorem count_rows_spec (rows : Vec KeyRow) (idx : index.KeyIndex)
    (ids : Vec Usize) (groups : Usize) (keys : List I32)
    (hn : keys.Nodup) (active : I32 → Bool) (hcodes : GroupCodeRep idx ids keys active)
    (hgroups : groups.val = keys.length) :
    join.count_rows rows idx ids groups
      ⦃ counts => CountsRep counts keys (activeRows active rows.val) ⦄ := by
  unfold join.count_rows
  step as ⟨counts, hcounts⟩
  unfold join.count_rows_loop
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, counts⟩ => iter.end = rows.len ∧ iter.start ≤ iter.end ∧
      CountsRep counts keys (activeRows active (rows.val.take iter.start.val)))
    (measure := fun (iter, _) => iter.end.val - iter.start.val)
  · rintro ⟨iter, counts⟩ ⟨hend, hstart, hrep⟩
    dsimp only
    unfold join.count_rows_loop.body
    step
    split
    · simp only [WP.spec_ok]
      have he : iter.start.val = rows.val.length := by grind
      simpa [he] using hrep
    next i =>
      simp at o_post1
      step as ⟨key, value, hrow⟩
      have hrow' : rows.val[iter.start.val]? = some (key, value) := by grind
      have htake : rows.val.take iter1.start.val =
          rows.val.take iter.start.val ++ [(key, value)] := by
        rw [o_post1.2.2, List.take_add_one, hrow']
        rfl
      have hlen : counts.val.length = keys.length := by
        have hh := congrArg List.length hrep
        simpa [CountsRep] using hh
      apply WP.spec_bind (hcodes key)
      intro code hcode
      split
      next hnonzero =>
        have hpositive : 0 < code.val := by scalar_tac
        have ⟨hkey, hactive⟩ : keys[code.val - 1]? = some key ∧ active key = true := by
          apply (hcode.2 (code.val - 1)).mp
          omega
        have hglt : code.val - 1 < counts.val.length := by
          rw [hlen]
          exact (List.getElem?_eq_some_iff.mp hkey).1
        step as ⟨group, hgroup⟩
        step as ⟨old, back, hold, hback⟩
        have hcount : old.val =
            (payloads (activeRows active (rows.val.take iter.start.val)) key).length := by
          have hh := congrArg (fun xs : List Nat => xs[group.val]?) hrep
          simp only [List.getElem?_map] at hh
          have hgroup' : group.val = code.val - 1 := by scalar_tac
          rw [hgroup', hkey] at hh
          have hold' : counts.val[group.val]? = some old := by grind
          rw [← hgroup', hold'] at hh
          simpa using hh
        have hcap : old.val + 1 ≤ Usize.max := by
          have hp := payloads_length_le (activeRows active (rows.val.take iter.start.val)) key
          have hf := List.length_filter_le (p := fun row : KeyRow => active row.1)
            (rows.val.take iter.start.val)
          change (activeRows active (rows.val.take iter.start.val)).length ≤ _ at hf
          have ht := List.length_take_le iter.start.val rows.val
          have hi : iter.start.val < rows.val.length := by grind
          have hm : rows.val.length ≤ Usize.max := rows.property
          omega
        step as ⟨newcount, hnewcount⟩
        rw [hback]
        refine ⟨by grind, by grind, ?_, by grind⟩
        unfold CountsRep at hrep ⊢
        simp only [Vec.set, List.map_set]
        rw [hrep, htake]
        simp only [activeRows, List.filter_append, List.filter_cons, List.filter_nil,
          hactive, if_true]
        have hgroupKey : keys[group.val]? = some key := by
          simpa [show group.val = code.val - 1 by scalar_tac] using hkey
        rw [payload_counts_update _ _ hn (key, value) group.val hgroupKey]
        congr 1
        exact hnewcount.trans (congrArg (· + 1) hcount)
      next hzero =>
        simp only [bne_iff_ne, not_not] at hzero
        simp only [WP.spec_ok]
        have hskip := hcode.1.mp (by scalar_tac : code.val = 0)
        refine ⟨by grind, by grind, ?_, by grind⟩
        unfold CountsRep at hrep ⊢
        rw [hrep, htake]
        by_cases ha : active key = true
        · have habsent : key ∉ keys := fun hk => hskip ⟨hk, ha⟩
          simp only [activeRows, List.filter_append, List.filter_cons, List.filter_nil, ha, if_true]
          apply List.map_congr_left
          intro key' hkey'
          have hne : key ≠ key' := by intro he; exact habsent (he ▸ hkey')
          simp [payloads_append_row, hne]
        · simp [activeRows, ha]
  · simp [CountsRep, hcounts, hgroups, payloads, activeRows]

@[step]
theorem scatter_zeroes_spec (len : Usize) :
    join.scatter_loop0 {start := 0#usize, «end» := len} (Vec.new _) ⦃ values =>
      values.val = List.replicate len.val 0#i32 ⦄ := by
  unfold join.scatter_loop0
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, values⟩ => iter.end = len ∧ iter.start ≤ len ∧
      values.val = List.replicate iter.start.val 0#i32)
    (measure := fun (iter, _) => len.val - iter.start.val)
  · rintro ⟨iter, values⟩ ⟨hend, hstart, hvals⟩
    dsimp only
    unfold join.scatter_loop0.body
    step
    split
    · simp only [WP.spec_ok]
      have he : iter.start = len := by grind
      simpa [he] using hvals
    next i =>
      simp at o_post1
      have hcap : values.val.length < Usize.max := by
        simp only [hvals, List.length_replicate]
        scalar_tac
      step as ⟨values1, hvalues1⟩
      refine ⟨by grind, by grind, ?_, by grind⟩
      rw [hvalues1, hvals, o_post1.2.2]
      exact List.replicate_succ'.symm
  · simp

@[step]
theorem scatter_positions_spec (offsets : Vec Usize) (groups : Usize)
    (hbound : groups.val ≤ offsets.val.length) :
    join.scatter_loop1 {start := 0#usize, «end» := groups} offsets (Vec.new _) ⦃ positions =>
      positions.val = offsets.val.take groups.val ⦄ := by
  unfold join.scatter_loop1
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, positions⟩ => iter.end = groups ∧ iter.start ≤ groups ∧
      positions.val = offsets.val.take iter.start.val)
    (measure := fun (iter, _) => groups.val - iter.start.val)
  · rintro ⟨iter, positions⟩ ⟨hend, hstart, hvals⟩
    dsimp only
    unfold join.scatter_loop1.body
    step
    split
    · simp only [WP.spec_ok]
      have he : iter.start = groups := by grind
      simpa [he] using hvals
    next i =>
      simp at o_post1
      have hi : i.val < offsets.val.length := by scalar_tac
      step as ⟨value, hvalue⟩
      have hcap : positions.val.length < Usize.max := by
        simp only [hvals, List.length_take]
        scalar_tac
      step as ⟨positions1, hpositions1⟩
      refine ⟨by grind, by grind, ?_, by grind⟩
      have hget : offsets.val[iter.start.val]? = some value := by grind
      rw [hpositions1, hvals, o_post1.2.2, List.take_add_one, hget]
      rfl
  · simp

section PayloadCount

variable {α : Type} [DecidableEq α]

theorem sum_payload_counts_cons (row : α × I32) (rows : List (α × I32)) (keys : List α)
    (hn : keys.Nodup) :
    (keys.map (fun key => (payloads (row :: rows) key).length)).sum =
      (keys.map (fun key => (payloads rows key).length)).sum +
        if row.1 ∈ keys then 1 else 0 := by
  induction keys with
  | nil => simp
  | cons key keys ih =>
    have hnk := List.nodup_cons.mp hn
    have ih := ih hnk.2
    by_cases heq : row.1 = key
    · subst key
      have habsent : row.1 ∉ keys := hnk.1
      simp [payloads, List.filterMap_cons, habsent] at ih ⊢
      omega
    · simp only [List.map_cons, List.sum_cons]
      simp only [payloads, List.filterMap_cons, heq, reduceIte] at ih ⊢
      rw [ih]
      by_cases hm : row.1 ∈ keys <;> simp [hm, heq, Nat.add_assoc]

theorem sum_payload_counts_le (rows : List (α × I32)) (keys : List α) (hn : keys.Nodup) :
    (keys.map (fun key => (payloads rows key).length)).sum ≤ rows.length := by
  induction rows with
  | nil => simp [payloads]
  | cons row rows ih =>
    rw [sum_payload_counts_cons row rows keys hn]
    split <;> simp only [List.length_cons] <;> omega

end PayloadCount

theorem prefixSum_end (counts : List Usize) :
    prefixSum counts counts.length = (counts.map (fun x => x.val)).sum := by
  simp [prefixSum]

theorem offsets_rep_length {offsets counts : Vec Usize} (h : OffsetsRep offsets counts) :
    offsets.val.length = counts.val.length + 1 := by
  have hh := congrArg List.length h
  simpa [OffsetsRep] using hh

theorem offsets_rep_get {offsets counts : Vec Usize} (h : OffsetsRep offsets counts)
    {i : Nat} (hi : i ≤ counts.val.length) :
    ∃ value, offsets.val[i]? = some value ∧ value.val = prefixSum counts.val i := by
  have hh := congrArg (fun xs : List Nat => xs[i]?) h
  simp only [List.getElem?_map] at hh
  rw [List.getElem?_range (by omega), Option.map_some] at hh
  cases hv : offsets.val[i]? with
  | none => simp [hv] at hh
  | some value => exact ⟨value, rfl, by simpa [hv] using hh⟩

section PayloadLayout

variable {α : Type} [DecidableEq α]

/-- The contiguous output payload layout used by the CSR scatter. -/
def packedPayloads (rows : List (α × I32)) (keys : List α) : List I32 :=
  keys.flatMap (payloads rows)

def baseOffset (rows : List (α × I32)) (keys : List α) (group : Nat) : Nat :=
  (packedPayloads rows (keys.take group)).length

/-- Already scattered rows occupy each group's prefix; remaining slots are zero. -/
def scatterState (keys : List α) (before after : List (α × I32)) : List I32 :=
  keys.flatMap (fun key => payloads before key ++ List.replicate (payloads after key).length 0#i32)

theorem scatterState_length (keys : List α) (before after : List (α × I32)) :
    (scatterState keys before after).length = (packedPayloads (before ++ after) keys).length := by
  simp only [scatterState, packedPayloads, List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro key _
  simp [payloads_append]

 @[simp] theorem payloads_nil (key : α) : payloads [] key = [] := by rfl

theorem scatterState_empty_before (keys : List α) (rows : List (α × I32)) :
    scatterState keys [] rows = List.replicate (packedPayloads rows keys).length 0#i32 := by
  induction keys with
  | nil => simp [scatterState, packedPayloads]
  | cons key keys ih =>
    simp only [scatterState, packedPayloads, List.flatMap_cons] at ih ⊢
    simp only [payloads_nil, List.nil_append] at ih ⊢
    rw [ih]
    simp only [List.length_append, List.replicate_add]

theorem scatterState_empty_after (keys : List α) (rows : List (α × I32)) :
    scatterState keys rows [] = packedPayloads rows keys := by
  simp only [scatterState, payloads_nil, List.length_nil, List.replicate_zero,
    List.append_nil, packedPayloads]

theorem scatterState_absent (keys : List α) (before : List (α × I32)) (row : α × I32)
    (after : List (α × I32)) (habsent : row.1 ∉ keys) :
    scatterState keys (before ++ [row]) after = scatterState keys before (row :: after) := by
  unfold scatterState
  apply List.flatMap_congr
  intro key hkey
  have hne : row.1 ≠ key := by intro he; exact habsent (he ▸ hkey)
  simp [payloads, hne]

theorem baseOffset_cons_succ (rows : List (α × I32)) (head : α) (keys : List α) (group : Nat) :
    baseOffset rows (head :: keys) (group + 1) =
      (payloads rows head).length + baseOffset rows keys group := by
  simp [baseOffset, packedPayloads]

theorem scatterState_step (keys : List α) (hn : keys.Nodup)
    (before : List (α × I32)) (row : α × I32) (after : List (α × I32)) (group : Nat)
    (hget : keys[group]? = some row.1) :
    scatterState keys (before ++ [row]) after =
      (scatterState keys before (row :: after)).set
        (baseOffset (before ++ row :: after) keys group + (payloads before row.1).length)
        row.2 := by
  induction keys generalizing group with
  | nil => simp at hget
  | cons head keys ih =>
    have hnk := List.nodup_cons.mp hn
    cases group with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst head
      simp only [scatterState, List.flatMap_cons]
      have htail := scatterState_absent keys before row after hnk.1
      unfold scatterState at htail
      rw [htail]
      simp only [baseOffset, List.take_zero, packedPayloads, List.flatMap_nil, List.length_nil,
        Nat.zero_add]
      rw [List.set_append_left _ _ (by simp [payloads])]
      congr 1
      simp only [payloads, List.filterMap_cons, reduceIte,
        List.length_cons, List.replicate_succ]
      rw [List.set_append_right _ _ (by omega)]
      simp [List.append_assoc]
    | succ group =>
      simp only [List.getElem?_cons_succ] at hget
      have hne : row.1 ≠ head := by
        intro he
        exact hnk.1 (he ▸ List.mem_iff_getElem?.mpr ⟨group, hget⟩)
      have ih := ih hnk.2 group hget
      simp only [scatterState, List.flatMap_cons] at ih ⊢
      have hhead : payloads (before ++ [row]) head = payloads before head := by
        simp [payloads, hne]
      have hhead' : payloads (row :: after) head = payloads after head := by
        simp [payloads, hne]
      rw [hhead, hhead', ih, baseOffset_cons_succ]
      have hlen : (payloads (before ++ row :: after) head).length =
          (payloads before head ++ List.replicate (payloads after head).length 0#i32).length := by
        simp [payloads_append, hhead']
      rw [hlen]
      rw [List.set_append_right _ _ (by omega)]
      congr 1
      congr 1
      omega

theorem baseOffset_payload_bound (rows : List (α × I32)) (keys : List α)
    {group : Nat} {key : α} (hget : keys[group]? = some key) :
    baseOffset rows keys group + (payloads rows key).length ≤
      (packedPayloads rows keys).length := by
  obtain ⟨hg, hkey⟩ := List.getElem?_eq_some_iff.mp hget
  have hsplit : keys = keys.take group ++ key :: keys.drop (group + 1) := by
    rw [← hkey, ← List.drop_eq_getElem_cons hg, List.take_append_drop]
  have hh := congrArg (fun ks => (packedPayloads rows ks).length) hsplit
  simp only [packedPayloads, List.flatMap_append, List.flatMap_cons, List.length_append] at hh
  unfold baseOffset packedPayloads
  omega

/-- The write cursor of each group equals its start plus rows already scattered. -/
def PositionsRep (positions : Vec Usize) (keys : List α) (rows before : List (α × I32)) : Prop :=
  positions.val.length = keys.length ∧
  ∀ group key, keys[group]? = some key → ∃ position : Usize,
    positions.val[group]? = some position ∧
    position.val = baseOffset rows keys group + (payloads before key).length

theorem positions_update (positions : Vec Usize) (keys : List α) (rows before : List (α × I32))
    (row : α × I32) (hn : keys.Nodup) (hrep : PositionsRep positions keys rows before)
    (group : Usize) (position next : Usize)
    (hkey : keys[group.val]? = some row.1)
    (hpos : positions.val[group.val]? = some position)
    (hnext : next.val = position.val + 1) :
    PositionsRep (positions.set group next) keys rows (before ++ [row]) := by
  refine ⟨by simpa [Vec.set] using hrep.1, ?_⟩
  intro g key hg
  by_cases he : group.val = g
  · subst g
    have hk : key = row.1 := by grind
    subst key
    obtain ⟨pos, hp, hv⟩ := hrep.2 _ _ hkey
    have hsame : pos = position := by grind
    subst pos
    refine ⟨next, ?_, ?_⟩
    · simp [Vec.set, (List.getElem?_eq_some_iff.mp hpos).1]
    · rw [payloads_append_row]
      simp only [reduceIte]
      omega
  · obtain ⟨pos, hp, hv⟩ := hrep.2 _ _ hg
    refine ⟨pos, ?_, ?_⟩
    · simpa [Vec.set, List.getElem?_set, he] using hp
    · have hne : row.1 ≠ key := by
        intro heq
        obtain ⟨hi, hik⟩ := List.getElem?_eq_some_iff.mp hkey
        obtain ⟨hj, hjk⟩ := List.getElem?_eq_some_iff.mp hg
        exact he (hn.getElem_inj_iff.mp (hik.trans (heq.trans hjk.symm)))
      simp [payloads_append_row, hne, hv]

theorem positions_absent (positions : Vec Usize) (keys : List α) (rows before : List (α × I32))
    (row : α × I32) (hrep : PositionsRep positions keys rows before) (habsent : row.1 ∉ keys) :
    PositionsRep positions keys rows (before ++ [row]) := by
  refine ⟨hrep.1, ?_⟩
  intro group key hget
  obtain ⟨position, hp, hv⟩ := hrep.2 _ _ hget
  have hne : row.1 ≠ key := by
    intro he
    exact habsent (he ▸ List.mem_iff_getElem?.mpr ⟨group, hget⟩)
  exact ⟨position, hp, by simp [payloads_append_row, hne, hv]⟩

end PayloadLayout

@[step]
theorem scatter_loop_spec (rows : Vec KeyRow) (idx : index.KeyIndex) (ids : Vec Usize)
    (keys : List I32) (values : Vec I32) (positions : Vec Usize)
    (hn : keys.Nodup) (active : I32 → Bool) (hcodes : GroupCodeRep idx ids keys active)
    (hvalues : values.val = scatterState keys [] (activeRows active rows.val))
    (hpositions : PositionsRep positions keys (activeRows active rows.val) []) :
    join.scatter_loop2 {start := 0#usize, «end» := rows.len} rows idx ids values positions
      ⦃ values1 => values1.val = packedPayloads (activeRows active rows.val) keys ⦄ := by
  unfold join.scatter_loop2
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, values, positions⟩ =>
      iter.end = rows.len ∧ iter.start ≤ iter.end ∧
      values.val = scatterState keys
        (activeRows active (rows.val.take iter.start.val))
        (activeRows active (rows.val.drop iter.start.val)) ∧
      PositionsRep positions keys (activeRows active rows.val)
        (activeRows active (rows.val.take iter.start.val)))
    (measure := fun (iter, _, _) => iter.end.val - iter.start.val)
  · rintro ⟨iter, values, positions⟩ ⟨hend, hstart, hvals, hpositions⟩
    dsimp only
    unfold join.scatter_loop2.body
    step
    split
    · simp only [WP.spec_ok]
      have he : iter.start.val = rows.val.length := by grind
      simpa [he, activeRows, scatterState_empty_after] using hvals
    next i =>
      simp at o_post1
      step as ⟨key, value, hrow⟩
      have hrow' : rows.val[iter.start.val]? = some (key, value) := by grind
      have hi : iter.start.val < rows.val.length := by grind
      have htake : rows.val.take iter1.start.val =
          rows.val.take iter.start.val ++ [(key, value)] := by
        rw [o_post1.2.2, List.take_add_one, hrow']
        rfl
      have hdrop : rows.val.drop iter.start.val =
          (key, value) :: rows.val.drop iter1.start.val := by
        rw [List.drop_eq_getElem_cons hi, o_post1.2.2]
        congr 1
        grind
      let before := activeRows active (rows.val.take iter.start.val)
      let after := activeRows active (rows.val.drop iter1.start.val)
      have hsplit : before ++ activeRows active (rows.val.drop iter.start.val) =
          activeRows active rows.val := by
        simp only [before, activeRows, ← List.filter_append, List.take_append_drop]
      have htrue (ha : active key = true) :
          activeRows active (rows.val.take iter1.start.val) = before ++ [(key, value)] ∧
          activeRows active (rows.val.drop iter.start.val) = (key, value) :: after := by
        simp [before, after, activeRows, htake, hdrop, ha]
      apply WP.spec_bind (hcodes key)
      intro code hcode
      split
      next hnonzero =>
        have hpositive : 0 < code.val := by scalar_tac
        have ⟨hkey, ha⟩ : keys[code.val - 1]? = some key ∧ active key = true := by
          apply (hcode.2 _).mp
          omega
        obtain ⟨htake', hdrop'⟩ := htrue ha
        have hfull : before ++ (key, value) :: after = activeRows active rows.val := by
          rw [← hdrop', hsplit]
        step as ⟨group, hgroup⟩
        have hgroup' : group.val = code.val - 1 := by scalar_tac
        have hkey' : keys[group.val]? = some key := by simpa [hgroup'] using hkey
        obtain ⟨position, hposition, hpositionval⟩ := hpositions.2 _ _ hkey'
        have hgbound : group.val < positions.val.length := by
          rw [hpositions.1]
          exact (List.getElem?_eq_some_iff.mp hkey').1
        have hlookup : Vec.index_usize positions group = ok position := by
          simp [Vec.index_usize, hposition]
        rw [hlookup, bind_tc_ok]
        have hposbound : position.val < values.val.length := by
          have hb := baseOffset_payload_bound (activeRows active rows.val) keys hkey'
          have hpref : (payloads (activeRows active rows.val) key).length >
              (payloads (activeRows active (rows.val.take iter.start.val)) key).length := by
            have hpfull : payloads (activeRows active rows.val) key =
                payloads (activeRows active (rows.val.take iter.start.val)) key ++
                  value :: payloads (activeRows active (rows.val.drop iter1.start.val)) key := by
              calc
                _ = payloads (before ++ (key, value) :: after) key :=
                  congrArg (fun rs => payloads rs key) hfull.symm
                _ = _ := by simp [before, after, payloads]
            rw [hpfull]
            simp only [List.length_append, List.length_cons]
            omega
          have hlength : values.val.length =
              (packedPayloads (activeRows active rows.val) keys).length := by
            rw [hvals, scatterState_length, hsplit]
          omega
        step as ⟨old, back, hold, hback⟩
        have hcap : position.val + 1 ≤ Usize.max := by
          have hm : values.val.length ≤ Usize.max := values.property
          omega
        step as ⟨next, hnext⟩
        step as ⟨oldpos, backpos, holdpos, hbackpos⟩
        rw [hback, hbackpos]
        refine ⟨by grind, by grind, ?_, ?_, by grind⟩
        · simp only [Vec.set]
          rw [hvals, htake', hdrop']
          have hh := scatterState_step keys hn (activeRows active (rows.val.take iter.start.val))
            (key, value) (activeRows active (rows.val.drop iter1.start.val)) group.val hkey'
          rw [hfull] at hh
          rw [hh]
          congr 1
        · rw [htake']
          exact positions_update positions keys (activeRows active rows.val)
            (activeRows active (rows.val.take iter.start.val))
            (key, value) hn hpositions group position next hkey' hposition hnext
      next hzero =>
        simp only [bne_iff_ne, not_not] at hzero
        simp only [WP.spec_ok]
        have hskip := hcode.1.mp (by scalar_tac : code.val = 0)
        refine ⟨by grind, by grind, ?_, ?_, by grind⟩
        · by_cases ha : active key = true
          · have habsent : key ∉ keys := fun hk => hskip ⟨hk, ha⟩
            obtain ⟨htake', hdrop'⟩ := htrue ha
            rw [hvals, htake', hdrop', scatterState_absent keys _ (key, value) _ habsent]
          · have ht : activeRows active (rows.val.take iter1.start.val) = before := by
              simp [before, activeRows, htake, ha]
            have hd : activeRows active (rows.val.drop iter.start.val) = after := by
              simp [after, activeRows, hdrop, ha]
            rw [hvals, ht, hd]
        · by_cases ha : active key = true
          · have habsent : key ∉ keys := fun hk => hskip ⟨hk, ha⟩
            rw [(htrue ha).1]
            exact positions_absent positions keys _ _ (key, value) hpositions habsent
          · have ht : activeRows active (rows.val.take iter1.start.val) = before := by
              simp [before, activeRows, htake, ha]
            simpa only [ht] using hpositions
  · simpa [activeRows] using And.intro hvalues hpositions

section PayloadLayout

variable {α : Type} [DecidableEq α]

theorem counts_rep_length {counts : Vec Usize} {keys : List α} {rows : List (α × I32)}
    (h : CountsRep counts keys rows) : counts.val.length = keys.length := by
  have hh := congrArg List.length h
  simpa [CountsRep] using hh

theorem counts_rep_prefix {counts : Vec Usize} {keys : List α} {rows : List (α × I32)}
    (h : CountsRep counts keys rows) (group : Nat) :
    prefixSum counts.val group = baseOffset rows keys group := by
  unfold prefixSum baseOffset packedPayloads
  rw [List.map_take, h, ← List.map_take, List.length_flatMap]

theorem counts_rep_total {counts : Vec Usize} {keys : List α} {rows : List (α × I32)}
    (h : CountsRep counts keys rows) :
    (counts.val.map (fun x => x.val)).sum = (packedPayloads rows keys).length := by
  rw [h]
  simp [packedPayloads, List.length_flatMap]

theorem baseOffset_succ (rows : List (α × I32)) (keys : List α) {group : Nat} {key : α}
    (hget : keys[group]? = some key) :
    baseOffset rows keys (group + 1) = baseOffset rows keys group + (payloads rows key).length := by
  simp [baseOffset, packedPayloads, List.take_add_one, hget]

theorem packedPayloads_slice (rows : List (α × I32)) (keys : List α) {group : Nat} {key : α}
    (hget : keys[group]? = some key) :
    ((packedPayloads rows keys).drop (baseOffset rows keys group)).take (payloads rows key).length =
      payloads rows key := by
  obtain ⟨hg, hkey⟩ := List.getElem?_eq_some_iff.mp hget
  have hsplit : keys = keys.take group ++ key :: keys.drop (group + 1) := by
    rw [← hkey, ← List.drop_eq_getElem_cons hg, List.take_append_drop]
  have hp : packedPayloads rows keys = packedPayloads rows (keys.take group) ++
      payloads rows key ++ packedPayloads rows (keys.drop (group + 1)) := by
    conv_lhs => rw [hsplit]
    simp [packedPayloads, List.append_assoc]
  rw [hp]
  unfold baseOffset
  simp [List.append_assoc]

end PayloadLayout

@[step]
theorem scatter_spec (rows : Vec KeyRow) (idx : index.KeyIndex) (ids : Vec Usize)
    (groups : Usize) (keys : List I32) (counts offsets : Vec Usize)
    (hn : keys.Nodup) (active : I32 → Bool) (hcodes : GroupCodeRep idx ids keys active)
    (hgroups : groups.val = keys.length)
    (hcounts : CountsRep counts keys (activeRows active rows.val))
    (hoffsets : OffsetsRep offsets counts) :
    join.scatter rows idx ids offsets groups
      ⦃ values => values.val = packedPayloads (activeRows active rows.val) keys ⦄ := by
  have hcountlen := counts_rep_length hcounts
  have hofflen := offsets_rep_length hoffsets
  obtain ⟨total, htotal, htotalval⟩ :=
    offsets_rep_get hoffsets (show groups.val ≤ counts.val.length by omega)
  have htotal' : total.val = (packedPayloads (activeRows active rows.val) keys).length := by
    rw [htotalval, hgroups, ← hcountlen, prefixSum_end, counts_rep_total hcounts]
  unfold join.scatter
  have hlookup : Vec.index (SliceIndexUsizeSlice Usize) offsets groups = ok total := by
    simp [Vec.index_usize, htotal]
  rw [hlookup, bind_tc_ok]
  step as ⟨values, hvalues⟩
  step as ⟨positions, hpositions⟩
  apply scatter_loop_spec rows idx ids keys values positions hn active hcodes
  · rw [hvalues, scatterState_empty_before, htotal']
  · refine ⟨?_, ?_⟩
    · rw [hpositions, List.length_take, hgroups]
      omega
    · intro group key hget
      have hg : group < counts.val.length := by
        rw [hcountlen]
        exact (List.getElem?_eq_some_iff.mp hget).1
      obtain ⟨position, hp, hpval⟩ :=
        offsets_rep_get hoffsets (by omega : group ≤ counts.val.length)
      refine ⟨position, ?_, ?_⟩
      · rw [hpositions, List.getElem?_take]
        simp only [show group < groups.val by omega, if_true]
        exact hp
      · rw [hpval, counts_rep_prefix hcounts]
        simp only [payloads_nil, List.length_nil, Nat.add_zero]

theorem columnRep_of_packing {α : Type} [DecidableEq α]
    (rows : List (α × I32)) (keys : List α) (hn : keys.Nodup)
    (counts offsets : Vec Usize) (values : Vec I32)
    (hcounts : CountsRep counts keys rows) (hoffsets : OffsetsRep offsets counts)
    (hvalues : values.val = packedPayloads rows keys) :
    ColumnRep { offsets, values } keys rows := by
  have hcountlen := counts_rep_length hcounts
  refine ⟨?_, ?_, ?_⟩
  · have hlen := offsets_rep_length hoffsets
    simpa [hcountlen] using hlen
  · rw [hvalues]
    simp only [packedPayloads, List.length_flatMap]
    exact sum_payload_counts_le rows keys hn
  · intro group key hget
    have hg : group < counts.val.length := by
      rw [hcountlen]
      exact (List.getElem?_eq_some_iff.mp hget).1
    obtain ⟨lo, hlo, hloval⟩ := offsets_rep_get hoffsets (by omega : group ≤ counts.val.length)
    obtain ⟨hi, hhi, hhival⟩ := offsets_rep_get hoffsets (by omega : group + 1 ≤ counts.val.length)
    rw [counts_rep_prefix hcounts] at hloval hhival
    refine ⟨lo, hi, hlo, hhi, ?_, ?_, ?_⟩
    · have he := baseOffset_succ rows keys hget
      omega
    · rw [hvalues, hhival, baseOffset_succ rows keys hget]
      exact baseOffset_payload_bound rows keys hget
    · rw [hvalues, hloval, hhival, baseOffset_succ rows keys hget]
      simp only [Nat.add_sub_cancel_left]
      exact packedPayloads_slice rows keys hget

/-- Total construction of a duplicate-preserving contiguous payload column. -/
@[step]
theorem group_column_spec (rows : Vec KeyRow) (idx : index.KeyIndex) (ids : Vec Usize)
    (groups : Usize) (keys : List I32) (hn : keys.Nodup)
    (active : I32 → Bool) (hcodes : GroupCodeRep idx ids keys active)
    (hgroups : groups.val = keys.length)
    (hrows : rows.val.length < Usize.max) (hkeys : keys.length < Usize.max) :
    join.group_column rows idx ids groups
      ⦃ column => ColumnRep column keys (activeRows active rows.val) ⦄ := by
  unfold join.group_column
  step as ⟨counts, hcounts⟩
  have hcountlen := counts_rep_length hcounts
  have hgroupcap : counts.val.length < Usize.max := by omega
  have hsumcap : (counts.val.map (fun x => x.val)).sum ≤ Usize.max := by
    rw [hcounts]
    exact (sum_payload_counts_le (activeRows active rows.val) keys hn).trans
      ((List.length_filter_le _ _).trans (Nat.le_of_lt hrows))
  step as ⟨offsets, hoffsets⟩
  step as ⟨values, hvalues⟩
  exact columnRep_of_packing _ _ hn counts offsets values hcounts hoffsets hvalues

end JoblightCompactRowQ30_optimized
