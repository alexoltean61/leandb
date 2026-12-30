import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Generated

open Aeneas Aeneas.Std
open joblight_optimized_compact_q30
open optimized.compact.q30

namespace JoblightCompactRowQ30_optimized

def rangeRows (v : alloc.vec.Vec α) (first last : Nat) : List α :=
  (v.val.drop first).take (last - first)

private theorem rangeRows_succ (v : alloc.vec.Vec α) {first i : Nat}
    (h₁ : first ≤ i) (h₂ : i < v.val.length) :
    rangeRows v first (i + 1) = rangeRows v first i ++ [v.val[i]] := by
  unfold rangeRows
  rw [show i + 1 - first = i - first + 1 by omega, List.take_succ_eq_append_getElem,
    List.getElem_drop]
  · simp only [show first + (i - first) = i by omega]
  · simp only [List.length_drop]
    omega

private theorem rangeRows_append (v : alloc.vec.Vec α) {first mid last : Nat}
    (h₁ : first ≤ mid) (h₂ : mid ≤ last) :
    rangeRows v first last = rangeRows v first mid ++ rangeRows v mid last := by
  unfold rangeRows
  rw [show last - first = (mid - first) + (last - mid) by omega,
    List.take_add, List.drop_drop, show first + (mid - first) = mid by omega]

private theorem chunk_bound (v : alloc.vec.Vec α) (rows : α → List β)
    {first i last : Nat} (h₁ : first ≤ i) (h₂ : i < last) (h₃ : last ≤ v.val.length) :
    ((rangeRows v first i).flatMap rows).length + (rows v.val[i]).length ≤
      ((rangeRows v first last).flatMap rows).length := by
  rw [rangeRows_append v (first := first) (mid := i + 1) (last := last) (by omega) (by omega),
    rangeRows_succ v (i := i) h₁ (by omega)]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
  omega

/-- A checked range loop that appends one list of rows per input element. -/
theorem appendRange_spec
    (body : core.ops.range.Range Usize → alloc.vec.Vec β →
      Result (ControlFlow (core.ops.range.Range Usize × alloc.vec.Vec β) (alloc.vec.Vec β)))
    (v : alloc.vec.Vec α) (rows : α → List β)
    (iter : core.ops.range.Range Usize) (init : alloc.vec.Vec β)
    (hstart : iter.start.val ≤ iter.end.val) (hend : iter.end.val ≤ v.val.length)
    (hcap : init.val.length + ((rangeRows v iter.start.val iter.end.val).flatMap rows).length ≤
      Usize.max)
    (hdone : ∀ r out, r.end.val ≤ r.start.val → body r out = .ok (.done out))
    (hstep : ∀ r out, ∀ h : r.start.val < v.val.length, r.start.val < r.end.val →
      out.val.length + (rows v.val[r.start.val]).length ≤ Usize.max →
      body r out ⦃ flow => ∃ r' out', flow = .cont (r', out') ∧
        r'.start.val = r.start.val + 1 ∧ r'.end = r.end ∧
        out'.val = out.val ++ rows v.val[r.start.val] ⦄) :
    loop (fun (r, out) => body r out) (iter, init) ⦃ res =>
      res.val = init.val ++ (rangeRows v iter.start.val iter.end.val).flatMap rows ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun (r, out) => r.end = iter.end ∧ iter.start.val ≤ r.start.val ∧
      r.start.val ≤ r.end.val ∧
      out.val = init.val ++ (rangeRows v iter.start.val r.start.val).flatMap rows)
    (measure := fun (r, _) => r.end.val - r.start.val)
  · rintro ⟨r, out⟩ ⟨hrend, hrfirst, hrle, hout⟩
    by_cases h : r.start.val < r.end.val
    · have hi : r.start.val < v.val.length := by rw [hrend] at h; omega
      have hle := chunk_bound v rows hrfirst (last := iter.end.val) (by simpa [hrend] using h) hend
      have hfit : out.val.length + (rows v.val[r.start.val]).length ≤ Usize.max := by
        rw [hout, List.length_append]
        omega
      apply WP.spec_mono (hstep r out hi h hfit)
      rintro _ ⟨r', out', rfl, hnext, hnextEnd, hval⟩
      have hnextLe : r'.start.val ≤ r'.end.val := by rw [hnext, hnextEnd]; omega
      refine ⟨⟨hnextEnd.trans hrend, by omega, hnextLe, ?_⟩, ?_⟩
      · rw [hval, hout, hnext, rangeRows_succ v hrfirst hi, List.flatMap_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      · simp only [hnextEnd, hnext]
        omega
    · have heq : r.start.val = iter.end.val := by rw [hrend] at hrle h; omega
      simp only [hdone r out (by omega), WP.spec_ok]
      simpa only [heq] using hout
  · simp [rangeRows, hstart]

def makeRow (movie cast company : I32) : schema.RowTCiMc :=
  ⟨movie, cast, company⟩

theorem dense_emit_range (v : alloc.vec.Vec I32) (movie cast : I32)
    (iter : core.ops.range.Range Usize) (out : alloc.vec.Vec schema.RowTCiMc)
    (hstart : iter.start.val ≤ iter.end.val) (hend : iter.end.val ≤ v.val.length)
    (hcap : out.val.length + (rangeRows v iter.start.val iter.end.val).length ≤ Usize.max) :
    DenseTitleIndex.execute_loop0_loop0 iter v out movie cast ⦃ res =>
      res.val = out.val ++ (rangeRows v iter.start.val iter.end.val).map (makeRow movie cast) ⦄ := by
  have hmap : ∀ l : List I32, l.flatMap (fun x => [makeRow movie cast x]) =
      l.map (makeRow movie cast) := by
    intro l
    induction l <;> simp_all
  rw [← hmap]
  unfold DenseTitleIndex.execute_loop0_loop0
  apply appendRange_spec (v := v) (rows := fun x => [makeRow movie cast x])
    (hstart := hstart) (hend := hend) (hcap := by simpa only [hmap, List.length_map] using hcap)
  · intro r output hr
    unfold DenseTitleIndex.execute_loop0_loop0.body
    have hn := core.iter.range.IteratorRange.next_Usize_none_spec r hr
    obtain ⟨⟨o, r'⟩, heq, ho, _⟩ := WP.spec_imp_exists hn
    simp [heq, ho]
  · intro r output hi h hfit
    unfold DenseTitleIndex.execute_loop0_loop0.body
    simp only [alloc.vec.Vec.index_slice_index]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, hs, he⟩
    simp only [ho]
    step as ⟨x, hx⟩
    step as ⟨output', hout⟩
    exact ⟨r', output', rfl, hs, he, by simpa only [makeRow, hx] using hout⟩

theorem fallback_emit_range (v : alloc.vec.Vec I32) (movie cast : I32)
    (iter : core.ops.range.Range Usize) (out : alloc.vec.Vec schema.RowTCiMc)
    (hstart : iter.start.val ≤ iter.end.val) (hend : iter.end.val ≤ v.val.length)
    (hcap : out.val.length + (rangeRows v iter.start.val iter.end.val).length ≤ Usize.max) :
    optimized.q30.TitleIndex.emit_loop0_loop0 iter v movie cast out ⦃ res =>
      res.val = out.val ++ (rangeRows v iter.start.val iter.end.val).map (makeRow movie cast) ⦄ :=
  dense_emit_range v movie cast iter out hstart hend hcap

theorem rangeRows_all (v : alloc.vec.Vec α) : rangeRows v 0 v.val.length = v.val := by
  simp [rangeRows]

theorem rangeRows_length (v : alloc.vec.Vec α) {first last : Nat} (h : last ≤ v.val.length) :
    (rangeRows v first last).length = last - first := by
  simp only [rangeRows, List.length_take, List.length_drop]
  omega

theorem length_replicate_flatten (n : Nat) (xs : List α) :
    (List.replicate n xs).flatten.length = n * xs.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

theorem fallback_emit_repeat (v : alloc.vec.Vec I32) (movie cast : I32)
    (out : alloc.vec.Vec schema.RowTCiMc) (first last count : Usize)
    (hstart : first.val ≤ last.val) (hend : last.val ≤ v.val.length)
    (hcap : out.val.length + count.val * (last.val - first.val) ≤ Usize.max) :
    optimized.q30.TitleIndex.emit_loop0 ⟨0#usize, count⟩ v movie cast out first last ⦃ res =>
      res.val = out.val ++
        (List.replicate count.val ((rangeRows v first.val last.val).map (makeRow movie cast))).flatten ⦄ := by
  let chunk := (rangeRows v first.val last.val).map (makeRow movie cast)
  have hlen : chunk.length = last.val - first.val := by
    simp [chunk, rangeRows_length v hend]
  change _ ⦃ (res : alloc.vec.Vec schema.RowTCiMc) => res.val = out.val ++ (List.replicate count.val chunk).flatten ⦄
  apply loop.spec_decr_nat
    (inv := fun (r, acc) => r.end = count ∧ r.start.val ≤ count.val ∧
      acc.val = out.val ++ (List.replicate r.start.val chunk).flatten)
    (measure := fun (r, _) => r.end.val - r.start.val)
  · rintro ⟨r, acc⟩ ⟨hrend, hrle, hacc⟩
    unfold optimized.q30.TitleIndex.emit_loop0.body
    step as ⟨next, r', hnext, he⟩
    by_cases h : r.start.val < r.end.val
    · simp only [h, if_true] at hnext
      obtain ⟨hn, hs⟩ := hnext
      simp only [hn]
      have hmul : (r.start.val + 1) * chunk.length ≤ count.val * chunk.length :=
        Nat.mul_le_mul_right _ (by rw [hrend] at h; omega)
      have hfit : acc.val.length + (rangeRows v first.val last.val).length ≤ Usize.max := by
        rw [hacc, List.length_append, length_replicate_flatten, rangeRows_length v hend, ← hlen]
        rw [Nat.add_mul] at hmul
        rw [← hlen] at hcap
        omega
      step with fallback_emit_range as ⟨res, hres⟩
      refine ⟨he.trans hrend, ?_, ?_, ?_⟩
      · rw [hs, ← hrend]
        omega
      · rw [hres, hacc, hs, List.replicate_add, List.flatten_append]
        simp [chunk, List.append_assoc]
      · simp only [he, hs]
        omega
    · simp only [h, if_false] at hnext
      obtain ⟨hn, _⟩ := hnext
      have hfinish : r.start.val = count.val := by rw [hrend] at h; omega
      simpa only [hn, WP.spec_ok, hfinish] using hacc
  · simp

end JoblightCompactRowQ30_optimized
