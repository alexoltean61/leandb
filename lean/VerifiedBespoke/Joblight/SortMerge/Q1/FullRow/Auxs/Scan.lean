import VerifiedBespoke.Joblight.SortMerge.Q1.FullRow.Auxs.Sort

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_sort_merge_q1.sort_merge

open core.ops.range core.iter.range core.slice.index

namespace JoblightSortMergeQ1

private def ScanInv (rows : Vec KeyRow) (positions : Vec Usize) (r start : Usize)
    (P : KeyRow → Prop) (current : Vec Usize) : Prop :=
  ∃ cursor : Usize, current = positions.set r cursor ∧
    start.val ≤ cursor.val ∧ cursor.val ≤ rows.val.length ∧
    ∀ j, start.val ≤ j → j < cursor.val → ∃ x, rows.val[j]? = some x ∧ P x

def ScanPost (rows : Vec KeyRow) (positions : Vec Usize) (r start : Usize)
    (P : KeyRow → Prop) (current : Vec Usize) : Prop :=
  ∃ cursor : Usize, current = positions.set r cursor ∧
    start.val ≤ cursor.val ∧ cursor.val ≤ rows.val.length ∧
    (∀ j, start.val ≤ j → j < cursor.val → ∃ x, rows.val[j]? = some x ∧ P x) ∧
    (cursor.val = rows.val.length ∨
      ∃ x, rows.val[cursor.val]? = some x ∧ ¬ P x)

/-- A cursor scan visits precisely a contiguous prefix satisfying `P`, advances
monotonically, and leaves every other input cursor unchanged. -/
theorem scan_positions_spec (inputs : Vec (Vec KeyRow)) (positions : Vec Usize)
    (rows : Vec KeyRow) (r start : Usize) (P : KeyRow → Prop) [DecidablePred P]
    (body : Vec Usize → Result (ControlFlow (Vec Usize) (Vec Usize)))
    (hbody : ∀ current, body current = do
      let cursor ← Vec.index (SliceIndexUsizeSlice Usize) current r
      let input ← Vec.index (SliceIndexUsizeSlice (Vec KeyRow)) inputs r
      if cursor < input.len then
        let x ← Vec.index (SliceIndexUsizeSlice KeyRow) input cursor
        if P x then
          let (old, back) ← Vec.index_mut (SliceIndexUsizeSlice Usize) current r
          let next ← old + 1#usize
          ok (cont (back next))
        else ok (done current)
      else ok (done current))
    (hir : inputs.val[r.val]? = some rows) (hpr : positions.val[r.val]? = some start)
    (hs : start.val ≤ rows.val.length) :
    loop body positions ⦃ ScanPost rows positions r start P ⦄ := by
  have hr : r.val < positions.val.length := List.getElem?_eq_some_iff.mp hpr |>.1
  have hi : r.val < inputs.val.length := List.getElem?_eq_some_iff.mp hir |>.1
  apply loop.spec_decr_nat
    (inv := ScanInv rows positions r start P)
    (measure := fun current => rows.val.length - (current.val[r.val]!).val)
  · intro current hcurrent
    obtain ⟨cursor, hcur, hstart, hbound, hall⟩ := hcurrent
    have hclen : current.val.length = positions.val.length := by simp [hcur]
    have hget : current.val[r.val]? = some cursor := by
      rw [hcur]
      change (positions.val.set r.val cursor)[r.val]? = some cursor
      exact List.getElem?_set_self hr
    have hindex : Vec.index (SliceIndexUsizeSlice Usize) current r = ok cursor := by
      simp [Vec.index_usize, hget]
    have hiindex : Vec.index (SliceIndexUsizeSlice (Vec KeyRow)) inputs r = ok rows := by
      simp [Vec.index_usize, hir]
    rw [hbody, hindex, bind_tc_ok, hiindex, bind_tc_ok]
    split
    next hlt =>
      step as ⟨x, hx⟩
      have hxget : rows.val[cursor.val]? = some x := by grind
      split
      next hP =>
        step as ⟨old, back, hold, hback⟩
        rw [hback]
        have hold : old = cursor := by grind
        step as ⟨next, hnext⟩
        refine ⟨⟨next, ?_, by scalar_tac, by scalar_tac, ?_⟩, ?_⟩
        · rw [hcur]
          apply Subtype.ext
          exact List.set_set cursor
        · intro j hj hjnext
          by_cases hjold : j < cursor.val
          · exact hall j hj hjold
          · have : j = cursor.val := by scalar_tac
            exact this ▸ ⟨x, hxget, hP⟩
        · have hnget : (current.set r next).val[r.val]? = some next := by
            change (current.val.set r.val next)[r.val]? = some next
            exact List.getElem?_set_self (by omega)
          simp only [List.getElem!_eq_getElem?_getD, hget, hnget, Option.getD_some]
          scalar_tac
      next hP =>
        exact ⟨cursor, hcur, hstart, hbound, hall, Or.inr ⟨x, hxget, hP⟩⟩
    next hlt =>
      exact ⟨cursor, hcur, hstart, hbound, hall, Or.inl (by scalar_tac)⟩
  · refine ⟨start, ?_, le_rfl, hs, ?_⟩
    · simpa only [Vec.getElem_Usize_eq, (List.getElem?_eq_some_iff.mp hpr).2] using
        (Vec.set_getElem_eq Usize positions r hr).symm
    · intro j hj hjlt
      omega

@[step]
theorem align_scan_spec (inputs : Vec (Vec KeyRow)) (positions : Vec Usize)
    (rows : Vec KeyRow) (r start : Usize) (key : I32)
    (hir : inputs.val[r.val]? = some rows) (hpr : positions.val[r.val]? = some start)
    (hs : start.val ≤ rows.val.length) :
    merge.align_to_key_loop0_loop0 inputs positions key r ⦃
      ScanPost rows positions r start (fun x => x.1 < key) ⦄ := by
  unfold merge.align_to_key_loop0_loop0
  exact scan_positions_spec inputs positions rows r start (fun x => x.1 < key)
    (merge.align_to_key_loop0_loop0.body inputs key r) (by intros; rfl) hir hpr hs

@[step]
theorem equal_scan_spec (inputs : Vec (Vec KeyRow)) (positions : Vec Usize)
    (rows : Vec KeyRow) (r start : Usize) (key : I32)
    (hir : inputs.val[r.val]? = some rows) (hpr : positions.val[r.val]? = some start)
    (hs : start.val ≤ rows.val.length) :
    merge.next_group_loop0_loop1_loop0 inputs positions key r ⦃
      ScanPost rows positions r start (fun x => x.1 = key) ⦄ := by
  unfold merge.next_group_loop0_loop1_loop0
  exact scan_positions_spec inputs positions rows r start (fun x => x.1 = key)
    (merge.next_group_loop0_loop1_loop0.body inputs key r) (by intros; rfl) hir hpr hs

#print axioms align_scan_spec
#print axioms equal_scan_spec

end JoblightSortMergeQ1
