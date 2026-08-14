import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Range

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_optimized_compact_q30.schema joblight_optimized_compact_q30.optimized.compact.q30

namespace JoblightCompactRowQ30_optimized

set_option maxHeartbeats 2000000

/-- Both paths scan the casts in order. The invariant tracks the exact answer
list for the scanned prefix, so the full answer bound pays for each append. -/
theorem probe_spec (casts : Vec KeyRow) (rows : KeyRow → List RowTCiMc)
    (body : core.ops.range.Range Usize → Vec RowTCiMc →
      Result (ControlFlow (core.ops.range.Range Usize × Vec RowTCiMc) (Vec RowTCiMc)))
    (visit : core.ops.range.Range Usize → KeyRow → Vec RowTCiMc →
      Result (ControlFlow (core.ops.range.Range Usize × Vec RowTCiMc) (Vec RowTCiMc)))
    (hbody : ∀ iter res, body iter res = do
      let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
      match o with
      | none => ok (done res)
      | some i =>
        let cast ← Vec.index (core.slice.index.SliceIndexUsizeSlice KeyRow) casts i
        visit iter1 cast res)
    (hvisit : ∀ iter cast out, out.val.length + (rows cast).length ≤ Usize.max →
      visit iter cast out ⦃ result => ∃ out1, result = cont (iter, out1) ∧
        out1.val = out.val ++ rows cast ⦄)
    (hcap : (casts.val.flatMap rows).length ≤ Usize.max) :
    loop (fun (iter, res) => body iter res)
      ({start := 0#usize, «end» := casts.len}, Vec.new RowTCiMc)
      ⦃ out => out.val = casts.val.flatMap rows ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, out⟩ => iter.end = casts.len ∧ iter.start ≤ iter.end ∧
      out.val = (casts.val.take iter.start.val).flatMap rows)
    (measure := fun (iter, _) => iter.end.val - iter.start.val)
  · rintro ⟨iter, out⟩ ⟨hend, hstart, hout⟩
    dsimp only
    rw [hbody]
    step
    split
    · simp only [WP.spec_ok]
      have he : iter.start.val = casts.val.length := by grind
      simpa [he] using hout
    next i =>
      simp at o_post1
      step as ⟨cast, hcast⟩
      have hg : casts.val[iter.start.val]? = some cast := by grind
      have ht : casts.val.take iter1.start.val =
          casts.val.take iter.start.val ++ [cast] := by
        rw [o_post1.2.2, List.take_add_one, hg]
        rfl
      have hnext : (casts.val.take iter1.start.val).flatMap rows = out.val ++ rows cast := by
        simp [ht, hout]
      have hsize : out.val.length + (rows cast).length ≤ Usize.max := by
        rw [← List.length_append, ← hnext]
        have h := congrArg (fun ls => (ls.flatMap rows).length)
          (List.take_append_drop iter1.start.val casts.val)
        simp only [List.flatMap_append, List.length_append] at h
        omega
      apply WP.spec_mono (hvisit iter1 cast out hsize)
      rintro _ ⟨out1, rfl, hout1⟩
      exact ⟨by grind, by grind, hout1.trans hnext.symm, by grind⟩
  · simp

private def denseVisit (idx : DenseTitleIndex) (iter : core.ops.range.Range Usize)
    (cast : KeyRow) (output : Vec RowTCiMc) :
    Result (ControlFlow (core.ops.range.Range Usize × Vec RowTCiMc) (Vec RowTCiMc)) := do
  let key ← lift (IScalar.hcast .Usize cast.1)
  if key < idx.ranges.len
  then
    let range ← Vec.index (core.slice.index.SliceIndexUsizeSlice CompanyRange) idx.ranges key
    let start ← lift (UScalar.cast .Usize range.start)
    let «end» ← lift (UScalar.cast .Usize range.end)
    let output1 ← DenseTitleIndex.execute_loop0_loop0
      {start, «end»} idx.companies output cast.1 cast.2
    ok (cont (iter, output1))
  else ok (cont (iter, output))

theorem dense_execute_spec (idx : DenseTitleIndex) (titles companies : List KeyRow)
    (hidx : DenseRep idx titles companies) (casts : Vec KeyRow)
    (hcap : (casts.val.flatMap (castRows titles companies)).length ≤ Usize.max) :
    idx.execute casts ⦃ out => out.val = casts.val.flatMap (castRows titles companies) ⦄ := by
  unfold DenseTitleIndex.execute DenseTitleIndex.execute_loop0
  apply probe_spec casts (castRows titles companies) _ (denseVisit idx) _ _ hcap
  · intro iter out
    unfold DenseTitleIndex.execute_loop0.body
    rfl
  · intro iter cast out hsize
    have hrows : castRows titles companies cast = projectedRows cast.1 cast.2
        (if 0 < titleCount titles cast.1 then payloads companies cast.1 else []) := by
      have hn := hidx.1 cast.1
      by_cases hp : 0 < titleCount titles cast.1
      · have he : titleCount titles cast.1 = 1 := by omega
        simp [castRows, repeatedRows, he]
      · have he : titleCount titles cast.1 = 0 := by omega
        simp [castRows, repeatedRows, projectedRows, he]
    unfold denseVisit lift
    simp only [bind_tc_ok]
    split
    next hkey =>
      simp only [Vec.index_slice_index]
      step as ⟨range, hrange⟩
      have hk : denseKey cast.1 < idx.ranges.val.length := by
        unfold denseKey
        scalar_tac
      have hin : idx.ranges.val[denseKey cast.1]? = some range :=
        List.getElem?_eq_some_iff.mpr ⟨hk, hrange.symm⟩
      obtain ⟨horder, hbound, hslice⟩ := hidx.2.2 cast.1 range hin
      let lo := UScalar.cast .Usize range.start
      let hi := UScalar.cast .Usize range.end
      have hlo : lo.val = range.start.val := U32.cast_Usize_val_eq _
      have hhi : hi.val = range.end.val := U32.cast_Usize_val_eq _
      have hslice' : projectedRows cast.1 cast.2
          ((idx.companies.val.drop lo.val).take (hi.val - lo.val)) =
          castRows titles companies cast := by rw [hlo, hhi, hslice, hrows]
      have hlen : (castRows titles companies cast).length = hi.val - lo.val := by
        rw [← hslice', projectedRows, List.length_map, List.length_take, List.length_drop]
        omega
      rw [hlen] at hsize
      apply WP.spec_bind (emit_interval_spec idx.companies cast.1 cast.2 lo hi out
        (DenseTitleIndex.execute_loop0_loop0.body idx.companies cast.1 cast.2)
        (by intros; rfl) (by omega) (by omega) hsize)
      intro out1 hout1
      exact ⟨out1, rfl, by rwa [hslice'] at hout1⟩
    next hkey =>
      have hp : ¬ 0 < titleCount titles cast.1 := by
        intro hp
        have hk := hidx.2.1 cast.1 hp
        change (IScalar.hcast .Usize cast.1).val < idx.ranges.val.length at hk
        exact hkey (by scalar_tac)
      exact ⟨out, rfl, by simp [hrows, hp, projectedRows]⟩

end JoblightCompactRowQ30_optimized
