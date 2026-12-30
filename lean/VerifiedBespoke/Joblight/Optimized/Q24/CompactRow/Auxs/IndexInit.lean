import VerifiedBespoke.Joblight.Optimized.Q24.CompactRow.Auxs.RangeAppend

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open joblight_optimized_compact_q24.optimized

namespace JoblightCompactRowQ24_optimized

theorem filled_spec (size value : Usize) :
    index.filled size value ⦃ result => result.val = List.replicate size.val value ⦄ := by
  have hstep (i : Usize) (_ : i.val < (List.replicate size.val ()).length)
      (v : alloc.vec.Vec Usize) (hc : v.val.length + ([value] : List Usize).length ≤ Usize.max) :
      v.push value ⦃ result => result.val = v.val ++ [value] ⦄ :=
    alloc.vec.Vec.push_spec _ _ (by simpa using hc)
  have hlist : (List.replicate size.val ()).flatMap (fun _ => [value]) =
      List.replicate size.val value := by simp [List.flatMap_def]
  have h := rangeAppend_spec (List.replicate size.val ()) (fun _ => [value]) (fun _ v => v.push value)
    hstep ⟨0#usize, size⟩ (alloc.vec.Vec.new Usize) (by simp) (by simp)
    (by simpa [hlist] using (show size.val ≤ Usize.max by scalar_tac))
  simp [hlist] at h
  unfold index.filled index.filled_loop index.filled_loop.body
  exact h

private theorem denseScan_spec (rows : alloc.vec.Vec (I32 × I32)) :
    index.dense_size_loop ⟨0#usize, rows.len⟩ rows true 0#i32 ⦃ res =>
      0 ≤ res.2.val ∧ res.2.val < 4194304 ∧
      (res.1 = true → ∀ row ∈ rows.val, 0 ≤ row.1.val ∧ row.1.val ≤ res.2.val) ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun (iter, suitable, largest) =>
      iter.end = rows.len ∧ iter.start.val ≤ rows.val.length ∧
      0 ≤ largest.val ∧ largest.val < 4194304 ∧
      (suitable = true → ∀ i (hi : i < rows.val.length), i < iter.start.val →
        0 ≤ rows.val[i].1.val ∧ rows.val[i].1.val ≤ largest.val))
    (measure := fun (iter, _, _) => iter.end.val - iter.start.val)
  · intro ⟨iter, suitable, largest⟩ ⟨he, hs, h0, hmax, hall⟩
    unfold index.dense_size_loop.body
    by_cases hlt : iter.start.val < iter.end.val
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec _ hlt)
      rintro ⟨o, iter'⟩ ⟨ho, hstart, hend⟩
      simp only [ho]
      have hbound : iter.start.val < rows.val.length := by simpa [he] using hlt
      apply spec_bind (alloc.vec.Vec.index_usize_spec rows iter.start hbound)
      intro row hrow
      simp only [hrow]
      change (if rows.val[iter.start.val].1 < 0#i32 then _ else _) ⦃ _ ⦄
      split
      · simp only [spec_ok]
        refine ⟨⟨hend.trans he, by omega, h0, hmax, by simp⟩, by rw [hend, hstart]; omega⟩
      · split
        · simp only [spec_ok]
          exact ⟨⟨hend.trans he, by omega, h0, hmax, by simp⟩, by rw [hend, hstart]; omega⟩
        · rename_i hneg hlim
          change ¬ rows.val[iter.start.val].1.val < (0#i32).val at hneg
          change ¬ (index.DENSE_LIMIT).val ≤ rows.val[iter.start.val].1.val at hlim
          have ha : 0 ≤ rows.val[iter.start.val].1.val := by scalar_tac
          have hb : rows.val[iter.start.val].1.val < 4194304 := by
            simp only [index.DENSE_LIMIT] at hlim
            scalar_tac
          split
          · rename_i hlarge
            change largest.val < rows.val[iter.start.val].1.val at hlarge
            have hle : largest.val ≤ rows.val[iter.start.val].1.val := by scalar_tac
            simp only [spec_ok]
            refine ⟨⟨hend.trans he, by omega, ha, hb, ?_⟩, by rw [hend, hstart]; omega⟩
            intro ht i hi hpos
            by_cases eq : i = iter.start.val
            · subst i
              exact ⟨ha, le_rfl⟩
            · have ih := hall ht i hi (by omega)
              exact ⟨ih.1, ih.2.trans hle⟩
          · rename_i hsmall
            change ¬ largest.val < rows.val[iter.start.val].1.val at hsmall
            have hle : rows.val[iter.start.val].1.val ≤ largest.val := by scalar_tac
            simp only [spec_ok]
            refine ⟨⟨hend.trans he, by omega, h0, hmax, ?_⟩, by rw [hend, hstart]; omega⟩
            intro ht i hi hpos
            by_cases eq : i = iter.start.val
            · subst i
              exact ⟨ha, hle⟩
            · exact hall ht i hi (by omega)
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec _ (by omega))
      rintro ⟨o, iter'⟩ ⟨ho, _⟩
      simp only [ho]
      refine ⟨h0, hmax, ?_⟩
      intro ht row hm
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
      apply hall ht i hi
      simpa [he] using (show i < iter.end.val from by simpa [he] using hi) |>.trans_le (by omega)
  · simp

theorem denseSize_spec (rows : alloc.vec.Vec (I32 × I32)) :
    index.dense_size rows ⦃ size =>
      size.val ≠ 0 → ∀ row ∈ rows.val, 0 ≤ row.1.val ∧ row.1.val.toNat < size.val ⦄ := by
  unfold index.dense_size
  apply spec_bind (denseScan_spec rows)
  rintro ⟨suitable, largest⟩ ⟨h0, hmax, hall⟩
  change (if suitable = true then _ else _) ⦃ _ ⦄
  split
  · rename_i ht
    apply spec_bind (IScalar.hcast_inBounds_spec .Usize largest (by scalar_tac))
    intro n hn
    apply spec_mono (Usize.add_spec (x := n) (y := 1#usize) (by scalar_tac))
    intro size hsize _ row hm
    obtain ⟨hr, hle⟩ := hall ht row hm
    exact ⟨hr, by scalar_tac⟩
  · simp [spec_ok]

end JoblightCompactRowQ24_optimized
