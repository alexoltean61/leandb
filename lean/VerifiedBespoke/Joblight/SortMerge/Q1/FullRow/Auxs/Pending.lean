import VerifiedBespoke.Joblight.SortMerge.Q1.FullRow.Auxs.Groups

open Aeneas Aeneas.Std alloc.vec
open scoped BigOperators

namespace JoblightSortMergeQ1

def InputsSorted (inputs : Vec (Vec KeyRow)) : Prop :=
  ∀ r, r < inputs.val.length → inputs.val[r]!.val.Pairwise (fun a b => rowLE a b)

def PositionsLE (inputs : Vec (Vec KeyRow)) (before after : Vec Usize) : Prop :=
  before.val.length = inputs.val.length ∧ after.val.length = inputs.val.length ∧
    ∀ r, r < inputs.val.length → before.val[r]!.val ≤ after.val[r]!.val

def Pending (inputs : Vec (Vec KeyRow)) (positions : Vec Usize)
    (key : I32) (indices : Nat → Nat) : Prop :=
  ∀ r, r < inputs.val.length → positions.val[r]!.val ≤ indices r ∧
    ∃ id, inputs.val[r]!.val[indices r]? = some (key, id)

def Between (inputs : Vec (Vec KeyRow)) (before after : Vec Usize)
    (indices : Nat → Nat) : Prop :=
  ∀ r, r < inputs.val.length → before.val[r]!.val ≤ indices r ∧
    indices r < after.val[r]!.val

def InGroup (inputs : Vec (Vec KeyRow)) (groups : Vec (Usize × Usize))
    (indices : Nat → Nat) : Prop :=
  ∀ r, r < inputs.val.length → groups.val[r]!.1.val ≤ indices r ∧
    indices r < groups.val[r]!.2.val

theorem CursorAdvance.le {inputs : Vec (Vec KeyRow)} {before after : Vec Usize}
    {P : KeyRow → Prop} (h : CursorAdvance inputs before after P) :
    PositionsLE inputs before after := ⟨h.1, h.2.1, fun r hr => (h.2.2 r hr).1⟩

theorem PositionsLE.refl (inputs : Vec (Vec KeyRow)) (positions : Vec Usize)
    (h : PositionsValid inputs positions) : PositionsLE inputs positions positions :=
  ⟨h.1, h.1, by intros; exact le_rfl⟩

theorem PositionsLE.trans {inputs : Vec (Vec KeyRow)} {a b c : Vec Usize}
    (hab : PositionsLE inputs a b) (hbc : PositionsLE inputs b c) :
    PositionsLE inputs a c :=
  ⟨hab.1, hbc.2.1, fun r hr => Nat.le_trans (hab.2.2 r hr) (hbc.2.2 r hr)⟩

theorem sorted_keys_le (rows : Vec KeyRow)
    (hs : rows.val.Pairwise (fun a b => rowLE a b)) (i j : Nat)
    (hi : i < rows.val.length) (hj : j < rows.val.length) (hij : i ≤ j) :
    rows.val[i]!.1.val ≤ rows.val[j]!.1.val := by
  rw [List.getElem!_of_getElem? (List.getElem?_eq_getElem hi),
    List.getElem!_of_getElem? (List.getElem?_eq_getElem hj)]
  by_cases heq : i = j
  · subst j; exact le_rfl
  · have hrel := List.pairwise_iff_getElem.mp hs i j hi hj (by omega)
    simpa only [rowLE, decide_eq_true_eq] using hrel

theorem Pending.mono {inputs : Vec (Vec KeyRow)} {before after : Vec Usize}
    {key : I32} {indices : Nat → Nat} (h : PositionsLE inputs before after)
    (hp : Pending inputs after key indices) : Pending inputs before key indices := by
  intro r hr
  obtain ⟨hle, id, hget⟩ := hp r hr
  exact ⟨Nat.le_trans (h.2.2 r hr) hle, id, hget⟩

theorem Pending.not_exhausted {inputs : Vec (Vec KeyRow)} {positions : Vec Usize}
    {key : I32} {indices : Nat → Nat} (h : Pending inputs positions key indices) :
    ¬ InputsExhausted inputs positions := by
  rintro ⟨r, hr, heq⟩
  obtain ⟨hle, id, hget⟩ := h r hr
  have := (List.getElem?_eq_some_iff.mp hget).1
  omega

theorem Pending.head_le {inputs : Vec (Vec KeyRow)} {positions : Vec Usize}
    {key : I32} {indices : Nat → Nat} (hs : InputsSorted inputs)
    (hp : Pending inputs positions key indices) (r : Nat) (hr : r < inputs.val.length) :
    HeadKey inputs positions r ≤ key.val := by
  obtain ⟨hle, id, hget⟩ := hp r hr
  have hidx := (List.getElem?_eq_some_iff.mp hget).1
  have hh := sorted_keys_le inputs.val[r]! (hs r hr) positions.val[r]!.val
    (indices r) (by omega) hidx hle
  rw [List.getElem!_of_getElem? hget] at hh
  exact hh

theorem Pending.key_ge_max {inputs : Vec (Vec KeyRow)} {positions : Vec Usize}
    {target key : I32} {indices : Nat → Nat} (hs : InputsSorted inputs)
    (hp : Pending inputs positions key indices)
    (hm : MaxKey inputs positions inputs.val.length target) : target.val ≤ key.val := by
  obtain ⟨r, hr, heq⟩ := hm.2
  have hh := hp.head_le hs r hr
  omega

theorem pending_advance_below {inputs : Vec (Vec KeyRow)} {before after : Vec Usize}
    {target key : I32} {indices : Nat → Nat}
    (ha : CursorAdvance inputs before after (fun x => x.1 < target))
    (hk : target.val ≤ key.val) :
    Pending inputs before key indices ↔ Pending inputs after key indices := by
  constructor
  · intro hp r hr
    obtain ⟨hle, id, hget⟩ := hp r hr
    refine ⟨?_, id, hget⟩
    by_contra hlt
    obtain ⟨x, hx, hbelow⟩ := (ha.2.2 r hr).2.2 (indices r) hle (by omega)
    have heq : x = (key, id) := Option.some.inj (hx.symm.trans hget)
    rw [heq] at hbelow
    have hh : key.val < target.val := by simpa only [IScalar.lt_equiv] using hbelow
    omega
  · exact Pending.mono ha.le

theorem pending_alignment {inputs : Vec (Vec KeyRow)} {before after : Vec Usize}
    {target : I32} (hs : InputsSorted inputs)
    (hm : MaxKey inputs before inputs.val.length target)
    (ha : CursorAdvance inputs before after (fun x => x.1 < target))
    (key : I32) (indices : Nat → Nat) :
    Pending inputs before key indices ↔ Pending inputs after key indices := by
  constructor
  · intro hp
    exact (pending_advance_below ha (hp.key_ge_max hs hm)).mp hp
  · exact Pending.mono ha.le

def cursorMeasure (inputs : Vec (Vec KeyRow)) (positions : Vec Usize) : Nat :=
  ∑ r ∈ Finset.range inputs.val.length, (inputs.val[r]!.val.length - positions.val[r]!.val)

theorem cursorMeasure_lt {inputs : Vec (Vec KeyRow)} {before after : Vec Usize}
    (hv : PositionsValid inputs after) (hm : PositionsLE inputs before after)
    (hstrict : ∃ r, r < inputs.val.length ∧ before.val[r]!.val < after.val[r]!.val) :
    cursorMeasure inputs after < cursorMeasure inputs before := by
  unfold cursorMeasure
  apply Finset.sum_lt_sum
  · intro r hr
    have hh := hm.2.2 r (Finset.mem_range.mp hr)
    omega
  · obtain ⟨r, hr, hlt⟩ := hstrict
    refine ⟨r, Finset.mem_range.mpr hr, ?_⟩
    have hh := hv.2 r hr
    omega

theorem equal_advance_head_ge {inputs : Vec (Vec KeyRow)} {before after : Vec Usize}
    {target : I32} (hs : InputsSorted inputs)
    (ha : CursorAdvance inputs before after (fun x => x.1 = target))
    (hn : ∀ r, r < inputs.val.length → before.val[r]!.val < after.val[r]!.val)
    (r : Nat) (hr : r < inputs.val.length)
    (he : after.val[r]!.val < inputs.val[r]!.val.length) :
    target.val ≤ HeadKey inputs after r := by
  obtain ⟨x, hx, htarget⟩ := (ha.2.2 r hr).2.2 before.val[r]!.val (by omega) (hn r hr)
  have hle := sorted_keys_le inputs.val[r]! (hs r hr) before.val[r]!.val
    after.val[r]!.val (by have := hn r hr; omega) he (ha.2.2 r hr).1
  rw [List.getElem!_of_getElem? hx] at hle
  simpa only [HeadKey, htarget] using hle

theorem pending_partition_run {inputs : Vec (Vec KeyRow)} {before after : Vec Usize}
    {target key : I32} {indices : Nat → Nat} (hs : InputsSorted inputs)
    (ha : CursorAdvance inputs before after (fun x => x.1 = target))
    (hn : ∀ r, r < inputs.val.length → before.val[r]!.val < after.val[r]!.val)
    (ht : ∀ r, r < inputs.val.length →
      after.val[r]!.val = inputs.val[r]!.val.length ∨ HeadKey inputs after r ≠ target.val) :
    Pending inputs before key indices ↔
      (key = target ∧ Between inputs before after indices) ∨
      Pending inputs after key indices := by
  constructor
  · intro hp
    by_cases hk : key = target
    · left
      refine ⟨hk, ?_⟩
      intro r hr
      obtain ⟨hle, id, hget⟩ := hp r hr
      have hidx := (List.getElem?_eq_some_iff.mp hget).1
      refine ⟨hle, ?_⟩
      by_contra hnot
      have hafter : after.val[r]!.val < inputs.val[r]!.val.length := by omega
      have hge := equal_advance_head_ge hs ha hn r hr hafter
      have hle' := sorted_keys_le inputs.val[r]! (hs r hr) after.val[r]!.val
        (indices r) hafter hidx (by omega)
      rw [List.getElem!_of_getElem? hget] at hle'
      rcases ht r hr with he | he
      · omega
      · apply he
        change HeadKey inputs after r ≤ key.val at hle'
        subst key
        omega
    · right
      intro r hr
      obtain ⟨hle, id, hget⟩ := hp r hr
      refine ⟨?_, id, hget⟩
      by_contra hnot
      obtain ⟨x, hx, htarget⟩ := (ha.2.2 r hr).2.2 (indices r) hle (by omega)
      have hxeq : x = (key, id) := Option.some.inj (hx.symm.trans hget)
      rw [hxeq] at htarget
      exact hk htarget
  · rintro (⟨rfl, hi⟩ | hp)
    · intro r hr
      obtain ⟨hlo, hhi⟩ := hi r hr
      obtain ⟨x, hx, hk⟩ := (ha.2.2 r hr).2.2 (indices r) hlo hhi
      refine ⟨hlo, x.2, ?_⟩
      have heq : x = (key, x.2) := Prod.ext hk rfl
      rwa [heq] at hx
    · exact hp.mono ha.le

theorem alignment_false_progress {inputs : Vec (Vec KeyRow)} {before after : Vec Usize}
    {target : I32} (hm : MaxKey inputs before inputs.val.length target)
    (ha : AlignPost inputs before target (some false, after)) :
    ∃ r, r < inputs.val.length ∧ before.val[r]!.val < after.val[r]!.val := by
  obtain ⟨hadv, hhead, hflag⟩ := ha
  dsimp only at hadv hhead hflag
  by_contra hnone
  have hall : ∀ r, r < inputs.val.length → HeadKey inputs after r = target.val := by
    intro r hr
    have hle := (hadv.2.2 r hr).1
    have hlt : ¬ before.val[r]!.val < after.val[r]!.val := by
      intro h
      exact hnone ⟨r, hr, h⟩
    have heq : before.val[r]!.val = after.val[r]!.val := by omega
    have hheadEq : HeadKey inputs before r = HeadKey inputs after r := by
      unfold HeadKey
      rw [heq]
    have hh1 := hm.1 r hr
    have hh2 := (hhead r hr).2
    omega
  have : false = true := hflag.mpr hall
  contradiction

#print axioms pending_advance_below

end JoblightSortMergeQ1
