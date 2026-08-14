import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Contract
import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Answers
import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.DenseNew
import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Probe
import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Sparse

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_optimized_compact_q30.schema joblight_optimized_compact_q30.optimized.compact.q30
open joblight_optimized_compact_q30.optimized.q30 (TitleIndex)

namespace JoblightCompactRowQ30_optimized

set_option maxHeartbeats 2000000

private theorem sparse_probe_spec (idx : TitleIndex) (titles companies : List KeyRow)
    (hr : SparseTitleIndexRep idx titles companies) (casts : Vec KeyRow)
    (hcap : (joinedRows titles companies casts.val).length ≤ Usize.max) :
    q30_compact_loop1 {start := 0#usize, «end» := casts.len} casts idx (Vec.new RowTCiMc)
      ⦃ out => out.val = joinedRows titles companies casts.val ⦄ := by
  unfold q30_compact_loop1
  apply probe_spec casts (castRows titles companies) _
    (fun iter cast res => do
      let out ← idx.emit cast.1 cast.2 res
      ok (cont (iter, out))) _ _ hcap
  · intro iter res
    rfl
  · intro iter cast res hsize
    apply WP.spec_bind (sparse_emit_spec idx titles companies hr cast.1 cast.2 res hsize)
    intro out hout
    exact ⟨out, rfl, hout⟩

private theorem joined_rows_empty_titles (companies casts : List KeyRow) :
    joinedRows [] companies casts = [] := by
  simp [joinedRows, castRows, titleCount, payloads, repeatedRows]

private theorem joined_rows_empty_companies (titles casts : List KeyRow) :
    joinedRows titles [] casts = [] := by
  simp [joinedRows, castRows, payloads, projectedRows, repeatedRows]

private theorem q30_rows_spec (db : CompactDb) (hinput : InputCapacity db)
    (hanswer : AnswerCapacity db) :
    q30_compact db ⦃ out =>
      out.val = joinedRows (qualifiedTitles db.titles.val) db.movie_companies.val
        db.cast_infos.val ⦄ := by
  unfold q30_compact
  apply WP.spec_bind (qualified_titles_spec db.titles)
  intro titles htitles
  have hcap : (joinedRows titles.val db.movie_companies.val db.cast_infos.val).length ≤
      Usize.max := by
    simpa only [htitles, joined_rows_length, AnswerCapacity] using hanswer
  rw [← htitles]
  dsimp only
  split
  next hempty =>
    have hnil : titles.val = [] := List.length_eq_zero_iff.mp (by scalar_tac)
    simp [WP.spec_ok, hnil, joined_rows_empty_titles]
  next =>
    split
    next hempty =>
      have hnil : db.movie_companies.val = [] := List.length_eq_zero_iff.mp (by scalar_tac)
      simp [WP.spec_ok, hnil, joined_rows_empty_companies]
    next =>
      apply WP.spec_bind (dense_new_spec titles db.movie_companies)
      intro found hfound
      cases found with
      | none =>
        have htcap : titles.val.length < Usize.max := by
          rw [htitles]
          exact (qualifiedTitles_length_le db.titles.val).trans_lt hinput.1
        apply WP.spec_bind (sparse_new_spec titles db.movie_companies htcap hinput.2.2)
        intro idx hidx
        exact sparse_probe_spec idx titles.val db.movie_companies.val hidx db.cast_infos hcap
      | some idx =>
        exact dense_execute_spec idx titles.val db.movie_companies.val
          (hfound idx rfl) db.cast_infos hcap

/-- Soundness sends each emitted tuple to a satisfying FOL assignment.
Completeness takes the witnesses of any satisfying assignment to a row the
implementation emits. Both directions hold in the successfully returned result. -/
theorem q30_membership (db : CompactDb) (hinput : InputCapacity db)
    (hanswer : AnswerCapacity db) :
    q30_compact db ⦃ res => ∀ tuple : DBTuple (sorts q30_fol),
      tuple ∈ ↟res ↔ tuple ∈ q30_fol.output ↟db ⦄ := by
  apply WP.spec_mono (q30_rows_spec db hinput hanswer)
  intro out hout tuple
  simp only [RecordAbs.relAbs, List.mem_toFinset, List.mem_map, hout]
  exact joined_rows_membership db tuple

/-- Total correctness of the extracted optimized Q30 compact entry point. -/
def q30_solution : ProofContract.ExpectedSolution where
  hyp := ProofContract.expectedHyp
  refines := by
    intro db h
    obtain ⟨hinput, hanswer⟩ := h
    apply WP.spec_mono (q30_membership db hinput hanswer)
    intro out hmem
    exact Finset.ext hmem

end JoblightCompactRowQ30_optimized
