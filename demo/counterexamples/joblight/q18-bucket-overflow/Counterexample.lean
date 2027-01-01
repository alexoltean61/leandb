import VerifiedBespoke.Joblight.Demo.Q18.FullRow.Contract

open Aeneas Aeneas.Std DemoQuery
open Aeneas.Std.alloc.vec (Vec)
open VerifiedBespoke.GenericRows
open scoped JoblightDemoQ18

namespace JoblightDemoQ18

private theorem usize_max_ge_four : 4 ≤ Usize.max := by
  have := Usize.cMax_bound_concrete.1
  omega

-- This exceeds the largest value obtainable by halving a Usize.
private def keywordCount : Nat := Usize.max / 2 + 1

private theorem keywordCount_lt_max : keywordCount < Usize.max := by
  unfold keywordCount
  have := usize_max_ge_four
  omega

private def keywordRow : Vec Cell :=
  ⟨[.Int 0#i64, .Int 0#i64, .Int 8200#i64], by
    have := usize_max_ge_four
    simp only [List.length_cons, List.length_nil]
    omega⟩

/-- A well-formed database with enough qualifying keywords to defeat bucket sizing. -/
def q18_counterexample : DemoQuery.Db where
  movie_keyword := ⟨List.replicate keywordCount keywordRow, by
    simpa only [List.length_replicate] using keywordCount_lt_max.le⟩
  title := Vec.new _
  cast_info := Vec.new _

private theorem keyword_length : q18_counterexample.movie_keyword.val.length = keywordCount :=
  List.length_replicate

theorem q18_counterexample_meets_hyp : ProofContract.expectedHyp q18_counterexample := by
  have hpositive : 0 < Usize.max := by have := usize_max_ge_four; omega
  refine ⟨⟨⟨keyword_length ▸ keywordCount_lt_max, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro row hrow
    change row ∈ List.replicate keywordCount keywordRow at hrow
    have : row = keywordRow := List.eq_of_mem_replicate hrow
    subst row
    simp [keywordRow, validCell, intAt, cellInt]
  · simp [validTable, q18_counterexample, hpositive]
  · simp [validTable, q18_counterexample, hpositive]
  · simp [answerCount, q18_counterexample]

private theorem keyword_at (i : Usize)
    (hi : i.val < q18_counterexample.movie_keyword.val.length) :
    q18_counterexample.movie_keyword.index_usize i = .ok keywordRow := by
  obtain ⟨row, hr, hrow⟩ := WP.spec_imp_exists
    (Vec.index_usize_spec q18_counterexample.movie_keyword i hi)
  rw [hr, hrow]
  congr 1
  exact List.getElem_replicate _

private theorem keyword_cell_at_one : keywordRow.index_usize 1#usize = .ok (.Int 0#i64) := by
  obtain ⟨cell, hc, hcell⟩ := WP.spec_imp_exists
    (Vec.index_usize_spec keywordRow 1#usize (by simp [keywordRow]))
  rw [hc, hcell]
  rfl

private theorem keyword_cell_at_two : keywordRow.index_usize 2#usize = .ok (.Int 8200#i64) := by
  obtain ⟨cell, hc, hcell⟩ := WP.spec_imp_exists
    (Vec.index_usize_spec keywordRow 2#usize (by simp [keywordRow]))
  rw [hc, hcell]
  rfl

-- Loop 0 terminates and pushes one keyword per input row.
private theorem collect_keywords :
    (candidate.query_loop0 q18_counterexample (Vec.new _) 0#usize) ⦃ res =>
      res.2.2.2.val.length = keywordCount ⦄ := by
  unfold candidate.query_loop0
  apply loop.spec_decr_nat
    (inv := fun (keywords, i) => keywords.val.length = i.val ∧ i.val ≤ keywordCount)
    (measure := fun (_, i) => keywordCount - i.val)
  · intro ⟨keywords, i⟩ ⟨hlen, hi⟩
    unfold candidate.query_loop0.body
    dsimp only
    by_cases h : i < Vec.len q18_counterexample.movie_keyword
    · have hi' : i.val < keywordCount := by
        simpa only [UScalar.lt_equiv, Vec.len_val, keyword_length] using h
      have hiMax : i.val + 1 < Usize.max := by have := keywordCount_lt_max; omega
      have hpush : keywords.val.length < Usize.max := by omega
      obtain ⟨nextKeywords, hp, hnext⟩ := WP.spec_imp_exists (Vec.push_spec keywords
        ({ movie_id := 0#i64, row_index := i, next := 0#usize } : candidate.KeywordRow) hpush)
      have hincr : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [core.num.Usize.wrapping_add_val_eq]
        change (i.val + 1) % UScalar.size .Usize = i.val + 1
        apply Nat.mod_eq_of_lt
        rw [UScalar.size, UScalarTy.Usize_numBits_eq, ← Usize.max_succ_eq_pow]
        omega
      simp only [if_pos h, Vec.index_slice_index, keyword_at i (keyword_length.symm ▸ hi'),
        keyword_cell_at_one, keyword_cell_at_two, bind_tc_ok]
      change (do
        let keywords1 ← keywords.push
          ({ movie_id := 0#i64, row_index := i, next := 0#usize } : candidate.KeywordRow)
        let i2 ← lift (core.num.Usize.wrapping_add i 1#usize)
        Result.ok (ControlFlow.cont
          (β := Vec (Vec Cell) × Vec (Vec Cell) × Vec (Vec Cell) × Vec candidate.KeywordRow)
          (keywords1, i2))) ⦃ _ ⦄
      simp only [hp, lift, bind_tc_ok, WP.spec_ok, hincr]
      simp only [hnext, List.length_append, List.length_singleton]
      omega
    · have hi' : ¬ i.val < keywordCount := by
        simpa only [UScalar.lt_equiv, Vec.len_val, keyword_length] using h
      simp only [if_neg h, WP.spec_ok]
      omega
  · simp [keywordCount]

-- Every machine-sized bucket count has half-size strictly below the keyword count.
private theorem bucket_sizing_diverges (keywords : Vec candidate.KeywordRow)
    (hlen : keywords.val.length = keywordCount) (start : Usize) :
    candidate.query_loop1 keywords start = .div := by
  unfold candidate.query_loop1
  refine loop.fixpoint_induct _ (fun run => ∀ count, run count = .div) ?_ ?_ start
  · exact Lean.Order.admissible_pi_apply (fun _ (result : Result Usize) => result = .div)
      (fun _ => Lean.Order.admissible_flatOrder _ rfl)
  · intro run ih count
    obtain ⟨half, hdiv, hhalf⟩ := UScalar.div_spec count (y := 2#usize) (by simp)
    have hlt : half < Vec.len keywords := by
      rw [UScalar.lt_equiv, Vec.len_val]
      change half.val < keywords.val.length
      rw [hlen, hhalf]
      change count.val / 2 < Usize.max / 2 + 1
      have hc : count.val ≤ Usize.max := by scalar_tac
      omega
    simpa only [candidate.query_loop1.body, hdiv, bind_tc_ok, if_pos hlt, lift] using
      ih (core.num.Usize.wrapping_mul count 2#usize)

theorem q18_counterexample_diverges : DemoQuery.run q18_counterexample = .div := by
  obtain ⟨⟨mk, titles, castInfo, keywords⟩, hcollect, hlen⟩ :=
    WP.spec_imp_exists collect_keywords
  change keywords.val.length = keywordCount at hlen
  have hnonempty : Vec.len keywords ≠ 0#usize := by
    rw [ne_eq, UScalar.eq_equiv, Vec.len_val]
    change keywords.val.length ≠ 0
    rw [hlen]
    simp [keywordCount]
  simp only [DemoQuery.run, candidate.query, hcollect, bind_tc_ok]
  change (if Vec.len keywords = 0#usize then Result.ok (Vec.new _) else _) = .div
  rw [if_neg hnonempty, bucket_sizing_diverges keywords hlen, bind_tc_div]

theorem q18_counterexample_checkedRun_diverges : checkedRun q18_counterexample = .div := by
  rw [checkedRun, q18_counterexample_diverges]
  rfl

theorem q18_no_solution_with_expected_hyp :
    ¬ ∃ solution : ProofContract.ExpectedSolution, solution.hyp = ProofContract.expectedHyp := by
  rintro ⟨solution, hhyp⟩
  have hwitness : solution.hyp q18_counterexample := hhyp.symm ▸ q18_counterexample_meets_hyp
  obtain ⟨output, hout, _⟩ := WP.spec_imp_exists (solution.refines q18_counterexample hwitness)
  rw [q18_counterexample_checkedRun_diverges] at hout
  cases hout

end JoblightDemoQ18
