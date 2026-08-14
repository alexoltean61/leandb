import VerifiedBespoke.Joblight.Optimized.Q24.CompactRow.Auxs.Prepare

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_optimized_compact_q24.schema joblight_optimized_compact_q24.optimized.compact.q24 joblight_optimized_compact_q24.optimized.q24

namespace JoblightCompactRowQ24_optimized

set_option maxHeartbeats 2000000

/-- A range traversal with an exact append specification for each visit. -/
theorem forRange_spec {β : Type} (lo hi : Usize) (acc : Vec β) (cost : Nat)
    (outputs : Nat → List β)
    (body : core.ops.range.Range Usize → Vec β →
      Result (ControlFlow (core.ops.range.Range Usize × Vec β) (Vec β)))
    (visit : core.ops.range.Range Usize → Usize → Vec β →
      Result (ControlFlow (core.ops.range.Range Usize × Vec β) (Vec β)))
    (hbody : ∀ iter res, body iter res = do
      let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
      match o with
      | none => ok (done res)
      | some i => visit iter1 i res)
    (horder : lo.val ≤ hi.val)
    (hsize : acc.val.length + (hi.val - lo.val) * cost ≤ Usize.max)
    (hvisit : ∀ iter i, lo.val ≤ i.val → i.val < hi.val →
      ∀ res, res.val.length + cost ≤ Usize.max →
      visit iter i res ⦃ r => ∃ res1,
        r = cont (iter, res1) ∧ res1.val.length ≤ res.val.length + cost ∧
        res1.val = res.val ++ outputs i.val ⦄) :
    loop (fun (iter, res) => body iter res)
      ({ start := lo, «end» := hi }, acc) ⦃ res =>
        res.val.length ≤ acc.val.length + (hi.val - lo.val) * cost ∧
        res.val = acc.val ++ (List.range (hi.val - lo.val)).flatMap
          (fun offset => outputs (lo.val + offset)) ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, res⟩ => iter.end = hi ∧ lo.val ≤ iter.start.val ∧
      iter.start.val ≤ hi.val ∧
      res.val.length ≤ acc.val.length + (iter.start.val - lo.val) * cost ∧
      res.val = acc.val ++ (List.range (iter.start.val - lo.val)).flatMap
        (fun offset => outputs (lo.val + offset)))
    (measure := fun (iter, _) => hi.val - iter.start.val)
  · rintro ⟨iter, res⟩ ⟨hend, hlo, hhi, hlen, hres⟩
    dsimp only
    rw [hbody]
    step
    split
    · simp only [WP.spec_ok]
      have heq : iter.start.val = hi.val := by grind
      simpa only [heq] using And.intro hlen hres
    next i =>
      simp at o_post1
      have hival : i.val = iter.start.val := by grind
      have hinext : iter1.start.val = iter.start.val + 1 := by grind
      have hilt : i.val < hi.val := by grind
      have hcap : res.val.length + cost ≤ Usize.max := by
        have hm := Nat.mul_le_mul_right cost
          (show iter.start.val - lo.val + 1 ≤ hi.val - lo.val by omega)
        simp only [Nat.add_mul, Nat.one_mul] at hm
        omega
      apply WP.spec_mono (hvisit iter1 i (by omega) hilt res hcap)
      rintro _ ⟨res1, rfl, hlen1, hres1⟩
      dsimp only
      have hsucc : iter1.start.val - lo.val = (iter.start.val - lo.val) + 1 := by omega
      refine ⟨by grind, by omega, by grind, ?_, ?_, by omega⟩
      · rw [hsucc, Nat.add_mul, Nat.one_mul]
        omega
      · rw [hres1, hres, hsucc, List.range_succ, List.flatMap_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [List.append_assoc]
        congr 2
        congr 1
        omega
  · simp [horder]

/-- Reading a bounded interval by increasing indices gives its list slice. -/
theorem range_slice {α : Type} [Inhabited α] (xs : List α) (lo hi : Nat)
    (horder : lo ≤ hi) (hbound : hi ≤ xs.length) :
    (List.range (hi - lo)).map (fun offset => xs[lo + offset]!) =
      (xs.drop lo).take (hi - lo) := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_take, List.length_drop]
    omega
  · intro i hleft hright
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    have hb : lo + i < xs.length := by
      simp only [List.length_map, List.length_range] at hleft
      omega
    exact List.getElem!_of_getElem? (List.getElem?_eq_getElem hb)

def projectedRows (cast movie : I32) (ids : List I32) : List RowCiTMc :=
  ids.map fun id => ⟨cast, movie, id⟩

def repeatedRows (n : Nat) (rows : List RowCiTMc) : List RowCiTMc :=
  (List.replicate n rows).flatten

private theorem range_repeat (n : Nat) (rows : List RowCiTMc) :
    (List.range n).flatMap (fun _ => rows) = repeatedRows n rows := by
  simp only [List.flatMap_def, List.map_const', List.length_range, repeatedRows]

@[simp]
theorem repeatedRows_length (n : Nat) (rows : List RowCiTMc) :
    (repeatedRows n rows).length = n * rows.length := by
  simp [repeatedRows, List.map_replicate]

def companyRows (titles : List I32) (companies : List KeyRow) (movie cast : I32) :
    List RowCiTMc :=
  repeatedRows (titleCount titles movie) (projectedRows cast movie (payloads companies movie))

private theorem emit_interval_spec (v : Vec I32) (movie cast : I32) (lo hi : Usize)
    (acc : Vec RowCiTMc) (horder : lo.val ≤ hi.val) (hbound : hi.val ≤ v.val.length)
    (hcap : acc.val.length + (hi.val - lo.val) ≤ Usize.max) :
    CompanyIndex.emit_loop0_loop0 {start := lo, «end» := hi} v movie cast acc
      ⦃ out => out.val = acc.val ++ projectedRows cast movie
        ((v.val.drop lo.val).take (hi.val - lo.val)) ⦄ := by
  have h := forRange_spec lo hi acc 1 (fun i => [⟨cast, movie, v.val[i]!⟩])
    (CompanyIndex.emit_loop0_loop0.body v movie cast)
    (fun iter i res => do
      let id ← Vec.index (core.slice.index.SliceIndexUsizeSlice I32) v i
      let out ← Vec.push res (⟨cast, movie, id⟩ : RowCiTMc)
      ok (cont (iter, out)))
    (by intros; rfl) horder (by simpa using hcap) (by
      intro iter i _ hi res hres
      have hb : i.val < v.val.length := hi.trans_le hbound
      step as ⟨id, hid⟩
      step as ⟨out, hout⟩
      refine ⟨out, rfl, by simp [hout], ?_⟩
      rw [hout]
      congr 2
      congr 1
      simpa only [hid] using (List.getElem!_of_getElem? (List.getElem?_eq_getElem hb)).symm)
  apply WP.spec_mono h
  intro out hout
  rw [hout.2, ← List.map_eq_flatMap]
  unfold projectedRows
  rw [← range_slice v.val lo.val hi.val horder hbound, List.map_map]
  rfl

private theorem emit_repeated_spec (v : Vec I32) (movie cast : I32) (lo hi count : Usize)
    (acc : Vec RowCiTMc) (horder : lo.val ≤ hi.val) (hbound : hi.val ≤ v.val.length)
    (hcap : acc.val.length + count.val * (hi.val - lo.val) ≤ Usize.max) :
    CompanyIndex.emit_loop0 {start := 0#usize, «end» := count} v movie cast acc lo hi
      ⦃ out => out.val = acc.val ++ repeatedRows count.val
        (projectedRows cast movie ((v.val.drop lo.val).take (hi.val - lo.val))) ⦄ := by
  let chunk := projectedRows cast movie ((v.val.drop lo.val).take (hi.val - lo.val))
  have hlen : chunk.length = hi.val - lo.val := by
    simp [chunk, projectedRows]
    omega
  have h := forRange_spec 0#usize count acc chunk.length (fun _ => chunk)
    (CompanyIndex.emit_loop0.body v movie cast lo hi)
    (fun iter _ res => do
      let out ← CompanyIndex.emit_loop0_loop0 {start := lo, «end» := hi} v movie cast res
      ok (cont (iter, out)))
    (by intros; rfl) (by scalar_tac) (by simpa [hlen] using hcap) (by
      intro iter _ _ _ res hres
      rw [hlen] at hres
      apply WP.spec_bind (emit_interval_spec v movie cast lo hi res horder hbound hres)
      intro out hout
      exact ⟨out, rfl, by rw [hout, List.length_append], hout⟩)
  apply WP.spec_mono h
  intro out hout
  simpa [range_repeat] using hout.2

theorem company_emit_spec (idx : CompanyIndex) (titles : List I32)
    (companies : List KeyRow) (hr : CompanyIndexRep idx titles companies)
    (movie cast : I32) (acc : Vec RowCiTMc)
    (hcap : acc.val.length + (companyRows titles companies movie cast).length ≤ Usize.max) :
    idx.emit movie cast acc ⦃ out => out.val = acc.val ++ companyRows titles companies movie cast ⦄ := by
  unfold CompanyIndex.emit
  apply WP.spec_bind (hr.keys.1 movie)
  intro found hf
  cases found with
  | none =>
    have habsent := hf.1.mp rfl
    have hp : payloads companies movie = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro id h
      apply habsent
      apply (hr.keys.2.2 movie).mpr
      refine ⟨id, ?_⟩
      simp only [payloads, List.mem_filterMap] at h
      obtain ⟨⟨key, value⟩, hv, he⟩ := h
      split at he <;> simp_all
    simp [WP.spec_ok, companyRows, hp, projectedRows, repeatedRows]
  | some group =>
    simp only [Vec.index_slice_index]
    have hk := (hf.2 group).mp rfl
    obtain ⟨lo, hi, hlo, hhi, horder, hbound, hslice⟩ := hr.column.2.2 group.val movie hk
    obtain ⟨count, hc, hcval⟩ := title_counts_get hr.counts hk
    have hgetlo : Vec.index_usize idx.companies.offsets group = ok lo := by
      simp [Vec.index_usize, hlo]
    rw [hgetlo, bind_tc_ok]
    have hgb := (List.getElem?_eq_some_iff.mp hk).1
    have hgmax := idx.keys.keys.property
    step as ⟨next, hnext⟩
    have hgethi : Vec.index_usize idx.companies.offsets next = ok hi := by
      simp [Vec.index_usize, hnext, hhi]
    have hgetc : Vec.index_usize idx.title_counts group = ok count := by
      simp [Vec.index_usize, hc]
    rw [hgethi, bind_tc_ok, hgetc, bind_tc_ok]
    rw [payloads_active] at hslice
    have hlen : hi.val - lo.val =
        ((idx.companies.values.val.drop lo.val).take (hi.val - lo.val)).length := by
      simp
      omega
    have heq : repeatedRows count.val
        (projectedRows cast movie
          ((idx.companies.values.val.drop lo.val).take (hi.val - lo.val))) =
        companyRows titles companies movie cast := by
      by_cases h : 0 < titleCount titles movie
      · simpa [hasTitle, h, hcval, companyRows] using
          congrArg (fun ids => repeatedRows count.val (projectedRows cast movie ids)) hslice
      · have hz : titleCount titles movie = 0 := by omega
        simp [hcval, hz, companyRows, repeatedRows]
    apply WP.spec_mono (emit_repeated_spec _ _ _ _ _ _ _ horder hbound (by
      rw [← heq, repeatedRows_length, projectedRows, List.length_map, ← hlen] at hcap
      exact hcap))
    intro out hout
    simpa only [heq] using hout

end JoblightCompactRowQ24_optimized
