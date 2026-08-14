import VerifiedBespoke.Joblight.Optimized.Q24.CompactRow.Contract
import VerifiedBespoke.Joblight.Optimized.Q24.CompactRow.Auxs.Emit
import VerifiedBespoke.Joblight.Optimized.Q24.CompactRow.Auxs.Fol

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_optimized_compact_q24.schema joblight_optimized_compact_q24.optimized.compact.q24 joblight_optimized_compact_q24.optimized.q24

namespace JoblightCompactRowQ24_optimized

set_option maxHeartbeats 2000000

private def castAnswers (db : CompactDb) (cast : CastRow) : List RowCiTMc :=
  if cast.role_id = 4#i32 then
    companyRows db.title_ids.val db.movie_companies.val cast.movie_id cast.id
  else []

private def answers (db : CompactDb) : List RowCiTMc :=
  db.cast_infos.val.flatMap (castAnswers db)

private theorem payloads_eq_map_filter (rows : List KeyRow) (key : I32) :
    payloads rows key = (rows.filter fun row => decide (row.1 = key)).map Prod.snd := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    by_cases h : row.1 = key <;> simp [payloads, h] at ih ⊢ <;> try rw [ih]

private theorem answers_length (db : CompactDb) :
    (answers db).length = answerCount db := by
  rw [answers, List.length_flatMap]
  unfold answerCount
  congr 1
  apply List.map_congr_left
  intro cast _
  by_cases h : cast.role_id = 4#i32 <;>
    simp [castAnswers, h, companyRows, titleCount, projectedRows, payloads_eq_map_filter]

private theorem cast_scan_spec (db : CompactDb) (idx : CompanyIndex)
    (hidx : CompanyIndexRep idx db.title_ids.val db.movie_companies.val)
    (hcap : AnswerCapacity db) :
    q24_compact_loop {start := 0#usize, «end» := db.cast_infos.len}
      db.cast_infos idx (Vec.new RowCiTMc) ⦃ out => out.val = answers db ⦄ := by
  have htotal : (answers db).length ≤ Usize.max := by rwa [answers_length]
  unfold q24_compact_loop
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, out⟩ => iter.end = db.cast_infos.len ∧ iter.start ≤ iter.end ∧
      out.val = (db.cast_infos.val.take iter.start.val).flatMap (castAnswers db))
    (measure := fun (iter, _) => iter.end.val - iter.start.val)
  · rintro ⟨iter, out⟩ ⟨hend, hstart, hout⟩
    dsimp only
    unfold q24_compact_loop.body
    step
    split
    · simp only [WP.spec_ok]
      have he : iter.start.val = db.cast_infos.val.length := by grind
      simpa [he, answers] using hout
    next i =>
      simp at o_post1
      step as ⟨cast, hcast⟩
      have hg : db.cast_infos.val[iter.start.val]? = some cast := by grind
      have ht : db.cast_infos.val.take iter1.start.val =
          db.cast_infos.val.take iter.start.val ++ [cast] := by
        rw [o_post1.2.2, List.take_add_one, hg]
        rfl
      have hnext : (db.cast_infos.val.take iter1.start.val).flatMap (castAnswers db) =
          out.val ++ castAnswers db cast := by
        simp [ht, hout]
      have hsize : out.val.length + (castAnswers db cast).length ≤ Usize.max := by
        rw [← List.length_append, ← hnext]
        have h := congrArg (fun rows : List CastRow => (rows.flatMap (castAnswers db)).length)
          (List.take_append_drop iter1.start.val db.cast_infos.val)
        simp only [List.flatMap_append, List.length_append] at h
        unfold answers at htotal
        omega
      simp only [ROLE_ID]
      split
      next hrole =>
        have he : castAnswers db cast =
            companyRows db.title_ids.val db.movie_companies.val cast.movie_id cast.id := by
          simp [castAnswers, hrole]
        rw [he] at hsize hnext
        apply WP.spec_bind (company_emit_spec idx _ _ hidx _ _ out hsize)
        intro out1 hout1
        exact ⟨by grind, by grind, hout1.trans hnext.symm, by grind⟩
      next hrole =>
        simp only [castAnswers, hrole, if_false, List.append_nil] at hnext
        exact ⟨by grind, by grind, hnext.symm, by grind⟩
  · simp

private theorem payloads_membership (companies : List KeyRow) (movie id : I32) :
    id ∈ payloads companies movie ↔ (movie, id) ∈ companies := by
  simp only [payloads, List.mem_filterMap]
  constructor
  · rintro ⟨⟨key, value⟩, hmem, h⟩
    split at h
    · simp_all
    · cases h
  · intro h
    exact ⟨(movie, id), h, by simp⟩

private theorem answers_membership (db : CompactDb) (tuple : DBTuple (sorts q24_fol)) :
    (∃ row ∈ answers db, (↟row : DBTuple (sorts q24_fol)) = tuple) ↔
      tuple ∈ q24_fol.output ↟db := by
  rw [q24_fol_membership]
  simp only [answers, List.mem_flatMap]
  constructor
  · rintro ⟨row, ⟨cast, hcast, hrow⟩, htuple⟩
    by_cases hrole : cast.role_id = 4#i32
    · simp [castAnswers, hrole, companyRows, repeatedRows, List.mem_replicate,
        projectedRows] at hrow
      obtain ⟨hn, id, hid, rfl⟩ := hrow
      exact ⟨cast, hcast, id, hrole, (titleCount_pos _ _).mp (by omega),
        (payloads_membership _ _ _).mp hid, htuple⟩
    · simp [castAnswers, hrole] at hrow
  · rintro ⟨cast, hcast, id, hrole, htitle, hcompany, htuple⟩
    have hn := (titleCount_pos _ _).mpr htitle
    have hid := (payloads_membership _ _ _).mpr hcompany
    refine ⟨⟨cast.id, cast.movie_id, id⟩, ⟨cast, hcast, ?_⟩, htuple⟩
    simp [castAnswers, hrole, companyRows, repeatedRows, List.mem_replicate,
      projectedRows, Nat.ne_of_gt hn, hid]

/-- Every emitted tuple has FOL witnesses, and every satisfying FOL assignment
has a representative in the successfully returned vector. -/
theorem q24_membership (db : CompactDb) (hinput : InputCapacity db)
    (hanswer : AnswerCapacity db) :
    q24_compact db ⦃ res => ∀ tuple : DBTuple (sorts q24_fol),
      tuple ∈ ↟res ↔ tuple ∈ q24_fol.output ↟db ⦄ := by
  unfold q24_compact
  apply WP.spec_bind (company_index_spec db.title_ids db.movie_companies hinput.2.2)
  intro idx hidx
  apply WP.spec_mono (cast_scan_spec db idx hidx hanswer)
  intro out hout tuple
  simp only [RecordAbs.relAbs, List.mem_toFinset, List.mem_map, hout]
  exact answers_membership db tuple

/-- Total correctness for the extracted compact implementation under the fixed
input and answer capacity hypotheses. -/
def q24_solution : ProofContract.ExpectedSolution where
  hyp := ProofContract.expectedHyp
  refines := by
    intro db h
    obtain ⟨hinput, hanswer⟩ := h
    apply WP.spec_mono (q24_membership db hinput hanswer)
    intro out hmem
    exact Finset.ext hmem

end JoblightCompactRowQ24_optimized
