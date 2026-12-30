import VerifiedBespoke.Joblight.Optimized.Q24.CompactRow.Contract
import VerifiedBespoke.Joblight.Optimized.Q24.CompactRow.Auxs.CompanyIndex

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open joblight_optimized_compact_q24.schema
open joblight_optimized_compact_q24.optimized
open joblight_optimized_compact_q24.optimized.compact.q24

namespace JoblightCompactRowQ24_optimized
open scoped JoblightCompactRowQ24_optimized

private theorem castLoop_spec (db : CompactDb) (index : q24.CompanyIndex)
    (hm : CompanyIndexMatches db index) (hcap : AnswerCapacity db) :
    q24_compact_loop ⟨0#usize, alloc.vec.Vec.len db.cast_infos⟩ db.cast_infos index
      (alloc.vec.Vec.new RowCiTMc) ⦃ out => out.val = answers db ⦄ := by
  let append (i : Usize) (out : alloc.vec.Vec RowCiTMc) : Result (alloc.vec.Vec RowCiTMc) := do
    let cast ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice CastRow) db.cast_infos i
    if cast.role_id = q24.ROLE_ID then index.emit cast.movie_id cast.id out else ok out
  have hstep (i : Usize) (hi : i.val < db.cast_infos.val.length) (out : alloc.vec.Vec RowCiTMc)
      (hc : out.val.length + (castAnswers db db.cast_infos.val[i.val]).length ≤ Usize.max) :
      append i out ⦃ next => next.val = out.val ++ castAnswers db db.cast_infos.val[i.val] ⦄ := by
    unfold append
    apply spec_bind (alloc.vec.Vec.index_usize_spec db.cast_infos i hi)
    intro cast heq
    simp only [heq]
    simp only [q24.ROLE_ID]
    split
    · next hr =>
      rw [castAnswers, if_pos hr]
      exact emit_spec db index hm _ _ out (by simpa only [castAnswers, if_pos hr] using hc)
    · next hr =>
      simp [spec_ok, castAnswers, hr]
  have capacity : (answers db).length ≤ Usize.max := answers_length db ▸ hcap
  have h := rangeAppend_spec db.cast_infos.val (castAnswers db) append hstep
    ⟨0#usize, db.cast_infos.len⟩ (alloc.vec.Vec.new RowCiTMc) (by simp)
    (by simp) (by simpa [answers] using capacity)
  have bindIf {α β : Type} (p : Prop) [Decidable p] (a b : Result α) (f : α → Result β) :
      (if p then a else b) >>= f = (if p then a >>= f else b >>= f) := by
    split <;> rfl
  simp at h
  simp only [q24_compact_loop, q24_compact_loop.body, append, bind_assoc, bindIf, bind_tc_ok] at h ⊢
  exact h

/-- The cast scan refines the FOL query given a company index with the stated lookup behavior. -/
theorem q24_refines_of_index (db : CompactDb) (hcap : AnswerCapacity db)
    (hindex : q24.CompanyIndex.new db.title_ids db.movie_companies ⦃ index =>
      CompanyIndexMatches db index ⦄) :
    q24_compact db ⦃ res => ↟res = q24_fol.output ↟db ⦄ := by
  unfold q24_compact
  apply spec_bind hindex
  intro index hm
  apply spec_mono (castLoop_spec db index hm hcap)
  intro res hres
  ext tuple
  simpa only [RecordAbs.relAbs, List.mem_toFinset, List.mem_map, hres] using q24_membership db tuple

def q24_solution : JoblightCompactRowQ24_optimized.ProofContract.ExpectedSolution where
  hyp := JoblightCompactRowQ24_optimized.ProofContract.expectedHyp
  refines := fun db h => q24_refines_of_index db h.2 (companyIndex_spec db h.1)

end JoblightCompactRowQ24_optimized
