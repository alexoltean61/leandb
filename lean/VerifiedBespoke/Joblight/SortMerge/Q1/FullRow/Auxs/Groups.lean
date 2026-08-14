import VerifiedBespoke.Joblight.SortMerge.Q1.FullRow.Auxs.Scan

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_sort_merge_q1.sort_merge

open core.ops.range core.iter.range core.slice.index

namespace JoblightSortMergeQ1

/-- Every cursor belongs to an input and lies at or before its end. -/
def PositionsValid (inputs : Vec (Vec KeyRow)) (positions : Vec Usize) : Prop :=
  positions.val.length = inputs.val.length ∧
    ∀ r, r < inputs.val.length → positions.val[r]!.val ≤ inputs.val[r]!.val.length

/-- At least one input has no unprocessed rows. -/
def InputsExhausted (inputs : Vec (Vec KeyRow)) (positions : Vec Usize) : Prop :=
  ∃ r, r < inputs.val.length ∧ positions.val[r]!.val = inputs.val[r]!.val.length

private def ExhaustionInv (inputs : Vec (Vec KeyRow)) (positions : Vec Usize)
    (iter : Range Usize) : Prop :=
  iter.end = inputs.len ∧ iter.start.val ≤ inputs.val.length ∧
    ∀ r, r < iter.start.val → positions.val[r]!.val ≠ inputs.val[r]!.val.length

/-- The extracted exhaustion check is exact, including empty input relations. -/
@[step]
theorem inputs_exhausted_spec (inputs : Vec (Vec KeyRow)) (positions : Vec Usize)
    (hvalid : PositionsValid inputs positions) :
    merge.inputs_exhausted inputs positions ⦃ res =>
      res = true ↔ InputsExhausted inputs positions ⦄ := by
  unfold merge.inputs_exhausted merge.inputs_exhausted_loop
  apply loop.spec_decr_nat
    (inv := ExhaustionInv inputs positions)
    (measure := fun iter => iter.end.val - iter.start.val)
  · intro iter hinv
    obtain ⟨hend, hstart, hall⟩ := hinv
    unfold merge.inputs_exhausted_loop.body
    step
    split
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨r, hr, heq⟩
      exact hall r (by grind) heq
    next r =>
      simp at o_post1
      have hr : r.val < inputs.val.length := by grind
      have hpr : r.val < positions.val.length := by have := hvalid.1; omega
      step as ⟨p, hp⟩
      step as ⟨v, hv⟩
      have hp' : p = positions.val[r.val]! := by
        exact hp.trans (List.getElem!_of_getElem? (List.getElem?_eq_getElem hpr)).symm
      have hv' : v = inputs.val[r.val]! := by
        exact hv.trans (List.getElem!_of_getElem? (List.getElem?_eq_getElem hr)).symm
      split
      next heq =>
        simp only [WP.spec_ok, true_iff]
        refine ⟨r.val, hr, ?_⟩
        rw [← hp', ← hv']
        scalar_tac
      next heq =>
        refine ⟨⟨?_, by grind, ?_⟩, by grind⟩
        · simpa using o_post2.trans hend
        · intro j hj
          by_cases hjold : j < iter.start.val
          · exact hall j hjold
          · have hji : j = r.val := by grind
            rw [hji, ← hp', ← hv']
            scalar_tac
  · simp [ExhaustionInv]

/-- The current join key in one input; validity and non-exhaustion justify access. -/
def HeadKey (inputs : Vec (Vec KeyRow)) (positions : Vec Usize) (r : Nat) : Int :=
  (inputs.val[r]!.val[positions.val[r]!.val]!).1.val

def MaxKey (inputs : Vec (Vec KeyRow)) (positions : Vec Usize)
    (upto : Nat) (key : I32) : Prop :=
  (∀ r, r < upto → HeadKey inputs positions r ≤ key.val) ∧
    ∃ r, r < upto ∧ HeadKey inputs positions r = key.val

private def MaxKeyInv (inputs : Vec (Vec KeyRow)) (positions : Vec Usize) :
    Range Usize × I32 → Prop := fun (iter, key) =>
  iter.end = inputs.len ∧ iter.start.val ≤ inputs.val.length ∧
    MaxKey inputs positions iter.start.val key

/-- The extracted maximum-key loop returns the maximum current input key. -/
@[step]
theorem max_key_spec (inputs : Vec (Vec KeyRow)) (positions : Vec Usize)
    (iter : Range Usize) (key : I32)
    (hvalid : PositionsValid inputs positions) (hnex : ¬ InputsExhausted inputs positions)
    (hend : iter.end = inputs.len) (hstart : iter.start.val ≤ inputs.val.length)
    (hmax : MaxKey inputs positions iter.start.val key) :
    merge.next_group_loop0_loop0 iter inputs positions key ⦃ res =>
      MaxKey inputs positions inputs.val.length res ⦄ := by
  unfold merge.next_group_loop0_loop0
  apply loop.spec_decr_nat
    (inv := MaxKeyInv inputs positions)
    (measure := fun (iter, _) => iter.end.val - iter.start.val)
  · rintro ⟨iter, key⟩ ⟨hend, hstart, hall, hex⟩
    dsimp only
    unfold merge.next_group_loop0_loop0.body
    step
    split
    · change MaxKey inputs positions inputs.val.length key
      simpa only [MaxKey, show iter.start.val = inputs.val.length by grind] using And.intro hall hex
    next r =>
      simp at o_post1
      have hr : r.val < inputs.val.length := by grind
      have hpr : r.val < positions.val.length := by have := hvalid.1; omega
      step as ⟨v, hv⟩
      step as ⟨p, hp⟩
      have hp' : p = positions.val[r.val]! :=
        hp.trans (List.getElem!_of_getElem? (List.getElem?_eq_getElem hpr)).symm
      have hv' : v = inputs.val[r.val]! :=
        hv.trans (List.getElem!_of_getElem? (List.getElem?_eq_getElem hr)).symm
      have hbound : p.val < v.val.length := by
        have hb := hvalid.2 r.val hr
        have hn : positions.val[r.val]!.val ≠ inputs.val[r.val]!.val.length := by
          intro heq
          exact hnex ⟨r.val, hr, heq⟩
        rw [hp', hv']
        omega
      step as ⟨k, id, hrow⟩
      have hhead : k.val = HeadKey inputs positions r.val := by
        unfold HeadKey
        rw [← hp', ← hv', List.getElem!_of_getElem? (List.getElem?_eq_getElem hbound)]
        exact congrArg (fun x : KeyRow => x.1.val) hrow
      change (if k > key then do
        let (k1, _) ← v.index_usize p
        ok (cont (iter1, k1))
      else ok (cont (iter1, key))) ⦃ _ ⦄
      split
      next hk =>
        step as ⟨k1, id1, hrow1⟩
        have heq : k1 = k := congrArg Prod.fst (hrow1.trans hrow.symm)
        refine ⟨⟨by grind, by grind, ?_, ⟨r.val, by grind, ?_⟩⟩, by grind⟩
        · intro j hj
          by_cases hjold : j < iter.start.val
          · have := hall j hjold
            have : key.val < k1.val := by scalar_tac
            omega
          · have : j = r.val := by grind
            rw [this, ← hhead, ← heq]
        · rw [← hhead, heq]
      next hk =>
        refine ⟨⟨by grind, by grind, ?_, ?_⟩, by grind⟩
        · intro j hj
          by_cases hjold : j < iter.start.val
          · exact hall j hjold
          · have : j = r.val := by grind
            rw [this, ← hhead]
            scalar_tac
        · obtain ⟨j, hj, heq⟩ := hex
          exact ⟨j, by grind, heq⟩
  · exact ⟨hend, hstart, hmax⟩

theorem cursor_set_same (positions : Vec Usize) (r cursor : Usize)
    (hr : r.val < positions.val.length) :
    (positions.set r cursor).val[r.val]! = cursor := by
  apply List.getElem!_of_getElem?
  change (positions.val.set r.val cursor)[r.val]? = some cursor
  exact List.getElem?_set_self hr

theorem cursor_set_other (positions : Vec Usize) (r cursor : Usize) (j : Nat)
    (hne : r.val ≠ j) :
    (positions.set r cursor).val[j]! = positions.val[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, Vec.set_val_eq, List.getElem?_set_ne hne]

/-- Cursors advance only past rows satisfying `P`; all other rows remain pending. -/
def CursorAdvance (inputs : Vec (Vec KeyRow)) (before after : Vec Usize)
    (P : KeyRow → Prop) : Prop :=
  before.val.length = inputs.val.length ∧ after.val.length = inputs.val.length ∧
    ∀ r, r < inputs.val.length →
      before.val[r]!.val ≤ after.val[r]!.val ∧
      after.val[r]!.val ≤ inputs.val[r]!.val.length ∧
      ∀ j, before.val[r]!.val ≤ j → j < after.val[r]!.val →
        ∃ x, inputs.val[r]!.val[j]? = some x ∧ P x

theorem CursorAdvance.refl (inputs : Vec (Vec KeyRow)) (positions : Vec Usize)
    (P : KeyRow → Prop) (hv : PositionsValid inputs positions) :
    CursorAdvance inputs positions positions P := by
  refine ⟨hv.1, hv.1, ?_⟩
  intro r hr
  exact ⟨le_rfl, hv.2 r hr, by intros; omega⟩

theorem CursorAdvance.valid {inputs : Vec (Vec KeyRow)} {before after : Vec Usize}
    {P : KeyRow → Prop} (h : CursorAdvance inputs before after P) :
    PositionsValid inputs after := ⟨h.2.1, fun r hr => (h.2.2 r hr).2.1⟩

theorem CursorAdvance.trans {inputs : Vec (Vec KeyRow)} {a b c : Vec Usize}
    {P : KeyRow → Prop} (hab : CursorAdvance inputs a b P)
    (hbc : CursorAdvance inputs b c P) : CursorAdvance inputs a c P := by
  refine ⟨hab.1, hbc.2.1, ?_⟩
  intro r hr
  obtain ⟨habr, hbbound, habskip⟩ := hab.2.2 r hr
  obtain ⟨hbcr, hcbound, hbcskip⟩ := hbc.2.2 r hr
  refine ⟨by omega, hcbound, ?_⟩
  intro j hj hjc
  by_cases hjb : j < b.val[r]!.val
  · exact habskip j hj hjb
  · exact hbcskip j (by omega) hjc

theorem ScanPost.advance {inputs : Vec (Vec KeyRow)} {positions final : Vec Usize}
    {rows : Vec KeyRow} {r start : Usize} {P : KeyRow → Prop}
    (hir : inputs.val[r.val]? = some rows) (hpr : positions.val[r.val]? = some start)
    (hv : PositionsValid inputs positions) (h : ScanPost rows positions r start P final) :
    CursorAdvance inputs positions final P := by
  obtain ⟨cursor, rfl, hstart, hbound, hskip, hstop⟩ := h
  have hr : r.val < positions.val.length := (List.getElem?_eq_some_iff.mp hpr).1
  refine ⟨hv.1, by simpa using hv.1, ?_⟩
  intro j hj
  by_cases hrj : r.val = j
  · subst j
    rw [cursor_set_same positions r cursor hr,
      List.getElem!_of_getElem? hpr, List.getElem!_of_getElem? hir]
    exact ⟨hstart, hbound, hskip⟩
  · rw [cursor_set_other positions r cursor j hrj]
    exact ⟨le_rfl, hv.2 j hj, by intros; omega⟩

theorem HeadKey.set_other (inputs : Vec (Vec KeyRow)) (positions : Vec Usize)
    (r cursor : Usize) (j : Nat) (hne : r.val ≠ j) :
    HeadKey inputs (positions.set r cursor) j = HeadKey inputs positions j := by
  unfold HeadKey
  rw [cursor_set_other positions r cursor j hne]

/-- Alignment advances only past keys below its target, and reports exactly
whether all remaining input heads equal that target. -/
def AlignPost (inputs : Vec (Vec KeyRow)) (before : Vec Usize) (key : I32)
    (result : Option Bool × Vec Usize) : Prop :=
  CursorAdvance inputs before result.2 (fun x => x.1 < key) ∧
  match result.1 with
  | none => InputsExhausted inputs result.2
  | some aligned =>
    (∀ r, r < inputs.val.length → result.2.val[r]!.val < inputs.val[r]!.val.length ∧
      key.val ≤ HeadKey inputs result.2 r) ∧
    (aligned = true ↔ ∀ r, r < inputs.val.length → HeadKey inputs result.2 r = key.val)

private def AlignmentInv (inputs : Vec (Vec KeyRow)) (before : Vec Usize) (key : I32) :
    Range Usize × Vec Usize × Bool → Prop := fun (iter, current, aligned) =>
  iter.end = inputs.len ∧ iter.start.val ≤ inputs.val.length ∧
  CursorAdvance inputs before current (fun x => x.1 < key) ∧
  (∀ r, iter.start.val ≤ r → r < inputs.val.length → current.val[r]! = before.val[r]!) ∧
  (∀ r, r < iter.start.val → current.val[r]!.val < inputs.val[r]!.val.length ∧
    key.val ≤ HeadKey inputs current r) ∧
  (aligned = true ↔ ∀ r, r < iter.start.val → HeadKey inputs current r = key.val)

private theorem alignment_inv_step (inputs : Vec (Vec KeyRow)) (before current : Vec Usize)
    (key : I32) (iter iter1 : Range Usize) (aligned aligned1 : Bool)
    (r cursor : Usize)
    (hinv : AlignmentInv inputs before key (iter, current, aligned))
    (hr : r.val = iter.start.val) (hrbound : r.val < inputs.val.length)
    (hnext : iter1.start.val = iter.start.val + 1) (hend : iter1.end = iter.end)
    (hadv : CursorAdvance inputs current (current.set r cursor) (fun x => x.1 < key))
    (hbound : cursor.val < inputs.val[r.val]!.val.length)
    (hhead : key.val ≤ HeadKey inputs (current.set r cursor) r.val)
    (haligned : aligned1 = true ↔ aligned = true ∧
      HeadKey inputs (current.set r cursor) r.val = key.val) :
    AlignmentInv inputs before key (iter1, current.set r cursor, aligned1) := by
  obtain ⟨hend0, hstart, hadv0, hframe, hprocessed, ha⟩ := hinv
  have hrpos : r.val < current.val.length := by have := hadv.1; omega
  refine ⟨hend.trans hend0, by omega, hadv0.trans hadv, ?_, ?_, ?_⟩
  · intro j hj hjbound
    rw [cursor_set_other current r cursor j (by omega)]
    exact hframe j (by omega) hjbound
  · intro j hj
    by_cases hjold : j < iter.start.val
    · have hneq : r.val ≠ j := by omega
      rw [cursor_set_other current r cursor j hneq,
        HeadKey.set_other inputs current r cursor j hneq]
      exact hprocessed j hjold
    · have hji : j = r.val := by omega
      rw [hji, cursor_set_same current r cursor hrpos]
      exact ⟨hbound, hhead⟩
  · rw [haligned, ha]
    constructor
    · rintro ⟨hold, hnew⟩ j hj
      by_cases hjold : j < iter.start.val
      · rw [HeadKey.set_other inputs current r cursor j (by omega)]
        exact hold j hjold
      · have : j = r.val := by omega
        exact this ▸ hnew
    · intro hall
      refine ⟨?_, hall r.val (by omega)⟩
      intro j hj
      have hh := hall j (by omega)
      rwa [HeadKey.set_other inputs current r cursor j (by omega)] at hh

@[step]
theorem align_to_key_spec (inputs : Vec (Vec KeyRow)) (positions : Vec Usize) (key : I32)
    (hvalid : PositionsValid inputs positions) :
    merge.align_to_key inputs positions key ⦃ AlignPost inputs positions key ⦄ := by
  unfold merge.align_to_key merge.align_to_key_loop0
  apply loop.spec_decr_nat
    (inv := AlignmentInv inputs positions key)
    (measure := fun (iter, _, _) => iter.end.val - iter.start.val)
  · rintro ⟨iter, current, aligned⟩ hinv
    have hinv0 := hinv
    obtain ⟨hend, hstart, hadv, hframe, hprocessed, ha⟩ := hinv
    dsimp only
    unfold merge.align_to_key_loop0.body
    step
    split
    · have hi : iter.start.val = inputs.val.length := by grind
      refine ⟨hadv, ?_, ?_⟩
      · simpa only [hi] using hprocessed
      · simpa only [hi] using ha
    next r =>
      simp at o_post1
      have hr : r.val < inputs.val.length := by grind
      have hrpos : r.val < current.val.length := by have := hadv.valid.1; omega
      let rows := inputs.val[r.val]!
      let start := current.val[r.val]!
      have hir : inputs.val[r.val]? = some rows := by
        rw [List.getElem?_eq_getElem hr]
        exact congrArg some (List.getElem!_of_getElem? (List.getElem?_eq_getElem hr)).symm
      have hpr : current.val[r.val]? = some start := by
        rw [List.getElem?_eq_getElem hrpos]
        exact congrArg some (List.getElem!_of_getElem? (List.getElem?_eq_getElem hrpos)).symm
      have hbound : start.val ≤ rows.val.length := hadv.valid.2 r.val hr
      step with align_scan_spec inputs current rows r start key hir hpr hbound
        as ⟨after, hscan⟩
      obtain ⟨cursor, hafter, hcstart, hcbound, hskip, hstop⟩ := hscan
      have hscan : ScanPost rows current r start (fun x => x.1 < key) after :=
        ⟨cursor, hafter, hcstart, hcbound, hskip, hstop⟩
      change cursor.val ≤ rows.val.length at hcbound
      change cursor.val = rows.val.length ∨
        ∃ x, rows.val[cursor.val]? = some x ∧ ¬ x.1 < key at hstop
      have hadv1 := hscan.advance hir hpr hadv.valid
      have hget : after.val[r.val]? = some cursor := by
        rw [hafter]
        change (current.val.set r.val cursor)[r.val]? = some cursor
        exact List.getElem?_set_self hrpos
      have hindex : after.index_usize r = ok cursor := by
        simp [Vec.index_usize, hget]
      have hiindex : inputs.index_usize r = ok rows := by
        simp [Vec.index_usize, hir]
      rw [hindex, bind_tc_ok, hiindex, bind_tc_ok]
      split
      next heq =>
        refine ⟨hadv.trans hadv1, r.val, hr, ?_⟩
        rw [hafter, cursor_set_same current r cursor hrpos]
        change cursor.val = rows.val.length
        simpa only [Vec.len_val] using congrArg UScalar.val heq
      next heq =>
        have hclt : cursor.val < rows.val.length := by scalar_tac
        step as ⟨k, id, hk⟩
        have hhead : HeadKey inputs after r.val = k.val := by
          unfold HeadKey
          rw [hafter, cursor_set_same current r cursor hrpos]
          change (rows.val[cursor.val]!).1.val = k.val
          rw [List.getElem!_of_getElem? (List.getElem?_eq_getElem hclt), ← hk]
        have hkeyle : key.val ≤ k.val := by
          rcases hstop with hstop | ⟨x, hx, hnot⟩
          · omega
          · have hxeq : x = (k, id) := by grind
            rw [hxeq] at hnot
            scalar_tac
        change (if k != key then ok (cont (iter1, after, false))
          else ok (cont (iter1, after, aligned))) ⦃ _ ⦄
        split
        next hne =>
          refine ⟨?_, by grind⟩
          rw [hafter] at hadv1 hhead ⊢
          apply alignment_inv_step inputs positions current key iter iter1 aligned false r cursor
            hinv0
            (by grind) hr (by grind) (by grind) hadv1 hclt (by omega)
          simp only [Bool.false_eq_true, false_iff, not_and]
          intro _ heq
          have : k.val ≠ key.val := by simpa using hne
          exact this (by omega)
        next hne =>
          refine ⟨?_, by grind⟩
          rw [hafter] at hadv1 hhead ⊢
          apply alignment_inv_step inputs positions current key iter iter1 aligned aligned r cursor
            hinv0
            (by grind) hr (by grind) (by grind) hadv1 hclt (by omega)
          have heq : k.val = key.val := by simpa using hne
          constructor
          · intro hal
            exact ⟨hal, by omega⟩
          · exact And.left
  · refine ⟨rfl, by simp, CursorAdvance.refl inputs positions _ hvalid, ?_, ?_, ?_⟩
    · intros; rfl
    · simp
    · simp

#print axioms inputs_exhausted_spec
#print axioms max_key_spec
#print axioms align_to_key_spec

end JoblightSortMergeQ1
