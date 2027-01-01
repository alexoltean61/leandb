import VerifiedBespoke.Joblight.Demo.Q18.FullRow.Contract

open Aeneas Aeneas.Std Result ControlFlow WP
open VerifiedBespoke.GenericRows

namespace JoblightDemoQ18

private theorem usize_max_gt_two : 2 < Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;>
    norm_num [Usize.max, Usize.numBits, h]

private def keywordCount : Nat := Usize.max / 2 + 1

private theorem keywordCount_lt_max : keywordCount < Usize.max := by
  have := usize_max_gt_two
  unfold keywordCount
  omega

private def keywordRow : alloc.vec.Vec DemoQuery.Cell :=
  ⟨[.Int 0#i64, .Int 0#i64, .Int 8200#i64], by
    simpa using Nat.succ_le_of_lt usize_max_gt_two⟩

/-- All keyword rows pass the initial filter. The other two relations are empty. -/
def q18_counterexample : DemoQuery.Db :=
  { movie_keyword := ⟨List.replicate keywordCount keywordRow, by
      simpa using keywordCount_lt_max.le⟩
    title := alloc.vec.Vec.new _
    cast_info := alloc.vec.Vec.new _ }

theorem q18_counterexample_expected_hyp :
    ProofContract.expectedHyp q18_counterexample := by
  have emptyValid : validTable 2 0 (alloc.vec.Vec.new (alloc.vec.Vec DemoQuery.Cell)) := by
    have := usize_max_gt_two
    simp [validTable]
    omega
  refine ⟨⟨?_, emptyValid, emptyValid⟩, ?_⟩
  · refine ⟨by simpa [q18_counterexample] using keywordCount_lt_max, ?_⟩
    intro row hrow
    have : row = keywordRow := List.eq_of_mem_replicate hrow
    subst row
    simp [keywordRow, validCell, intAt, cellInt]
  · simp [answerCount, q18_counterexample]

private theorem collect_keywords :
    DemoQuery.candidate.query_loop0 q18_counterexample (alloc.vec.Vec.new _) 0#usize
      ⦃ res => res.2.2.2.val.length = keywordCount ⦄ := by
  apply loop.spec_decr_nat (measure := fun (keywords, i) => keywordCount - i.val)
    (inv := fun (keywords, i) => i.val ≤ keywordCount ∧ keywords.val.length = i.val)
  · intro ⟨keywords, i⟩ ⟨hi, hlen⟩
    change WP.spec (DemoQuery.candidate.query_loop0.body q18_counterexample keywords i) _
    unfold DemoQuery.candidate.query_loop0.body
    have htable : (q18_counterexample.movie_keyword.len).val = keywordCount := by
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, q18_counterexample,
        List.length_replicate]
    by_cases h : i < q18_counterexample.movie_keyword.len
    · simp only [if_pos h]
      have hidx : i.val < keywordCount := by
        change i.val < (q18_counterexample.movie_keyword.len).val at h
        rwa [htable] at h
      have hrow : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
          q18_counterexample.movie_keyword i = .ok keywordRow := by
        have hb : i.val < q18_counterexample.movie_keyword.val.length := by
          simpa [q18_counterexample] using hidx
        rw [alloc.vec.Vec.index_slice_index]
        obtain ⟨row, hrow, hr⟩ :=
          spec_imp_exists (alloc.vec.Vec.index_usize_spec _ i hb)
        rw [hrow, hr]
        exact congrArg Result.ok (List.getElem_replicate _)
      have hkeyword : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
          keywordRow 2#usize = .ok (.Int 8200#i64) := by
        rfl
      have hmovie : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
          keywordRow 1#usize = .ok (.Int 0#i64) := by
        rfl
      have hpush : keywords.val.length < Usize.max := by
        have := keywordCount_lt_max
        omega
      obtain ⟨pushed, hpushed, hpushedLen⟩ :=
        spec_imp_exists (alloc.vec.Vec.push_spec keywords
          (⟨i, 0#usize⟩ : DemoQuery.candidate.Keyword) hpush)
      have hnext : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [core.num.Usize.wrapping_add_val_eq, UScalar.size_UScalarTyUsize]
        have hmax : Usize.max < Usize.size := by
          rw [Usize.max, Usize.size]
          have : 0 < 2 ^ Usize.numBits := Nat.two_pow_pos _
          omega
        have hone : (1#usize).val = 1 := by scalar_tac
        rw [hone, Nat.mod_eq_of_lt (by omega)]
      simp only [hrow, hkeyword, hmovie, Aeneas.Std.bind_tc_ok, hpushed, lift]
      change WP.spec (.ok (ControlFlow.cont (pushed, core.num.Usize.wrapping_add i 1#usize))) _
      simp only [WP.spec_ok, hnext, hpushedLen, List.length_append, List.length_singleton]
      omega
    · simp only [if_neg h]
      change ¬ i.val < (q18_counterexample.movie_keyword.len).val at h
      rw [htable] at h
      simpa only [WP.spec_ok] using (show keywords.val.length = keywordCount by omega)
  · simp

private theorem capacity_loop_diverges
    (keywords : alloc.vec.Vec DemoQuery.candidate.Keyword)
    (hlen : keywords.val.length = keywordCount) (capacity : Usize) :
    DemoQuery.candidate.query_loop1 keywords capacity = .div := by
  have hbody (cap : Usize) : DemoQuery.candidate.query_loop1.body keywords cap =
      .ok (.cont (core.num.Usize.wrapping_mul cap 2#usize)) := by
    have htwo : (2#usize).val = 2 := by scalar_tac
    obtain ⟨half, hdiv, hhalf⟩ :=
      spec_imp_exists (Usize.div_spec cap (y := 2#usize) (by rw [htwo]; decide))
    have hlt : half < keywords.len := by
      change half.val < (keywords.len).val
      rw [alloc.vec.Vec.len_val]
      change half.val < keywords.val.length
      change half.val = cap.val / (2#usize).val at hhalf
      rw [htwo] at hhalf
      have hcap : cap.val ≤ Usize.max := by scalar_tac
      unfold keywordCount at hlen
      omega
    simp only [DemoQuery.candidate.query_loop1.body, hdiv, Aeneas.Std.bind_tc_ok, if_pos hlt, lift]
  -- Every approximation of the Aeneas loop stays at divergence.
  unfold DemoQuery.candidate.query_loop1
  apply loop.fixpoint_induct (motive := fun f => ∀ cap, f cap = .div)
  · exact Lean.Order.admissible_pi_apply (fun (_ : Usize) (r : Result Usize) => r = .div)
      (fun _ => Lean.Order.admissible_flatOrder _ rfl)
  · intro f ih cap
    simpa [hbody] using ih (core.num.Usize.wrapping_mul cap 2#usize)

theorem q18_counterexample_run_diverges : DemoQuery.run q18_counterexample = .div := by
  obtain ⟨⟨mk, title, ci, keywords⟩, hcollect, hlen⟩ := spec_imp_exists collect_keywords
  have hnz : keywords.len ≠ 0#usize := by
    intro h
    have hzero : (0#usize).val = 0 := by scalar_tac
    have hlenVal := alloc.vec.Vec.len_val keywords
    rw [h, hzero] at hlenVal
    change 0 = keywords.val.length at hlenVal
    change keywords.val.length = keywordCount at hlen
    unfold keywordCount at hlen
    omega
  simp [DemoQuery.run, DemoQuery.candidate.query, hcollect, hnz,
    capacity_loop_diverges keywords hlen]

theorem q18_no_solution_with_expected_hyp :
    ¬ ∃ solution : ProofContract.ExpectedSolution, solution.hyp = ProofContract.expectedHyp := by
  rintro ⟨solution, hhyp⟩
  have h := solution.refines q18_counterexample (hhyp ▸ q18_counterexample_expected_hyp)
  have hchecked : checkedRun q18_counterexample = .div := by
    rw [checkedRun, q18_counterexample_run_diverges]
    rfl
  rw [hchecked] at h
  exact WP.spec_div.mp h

end JoblightDemoQ18
