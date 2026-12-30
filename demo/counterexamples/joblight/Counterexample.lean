import VerifiedBespoke.Joblight.Optimized.Q24.CompactRow.Contract

open Aeneas Aeneas.Std Result
open joblight_optimized_compact_q24.optimized.compact.q24
open scoped JoblightCompactRowQ24_optimized

namespace JoblightCompactRowQ24_optimized

private abbrev companyCount : Nat := Usize.size / 2

private theorem companyCount_pos : 0 < companyCount := by
  unfold companyCount
  have := Usize.size_scalarTac_eq.1
  have := Usize.cMax_bound_concrete.1
  omega

private theorem companyCount_lt_max : companyCount < Usize.max := by
  unfold companyCount
  have := Usize.size_scalarTac_eq.1
  have := Usize.cMax_bound_concrete.1
  omega

private theorem double_companyCount : companyCount * 2 = Usize.size := by
  have h := Usize.size_scalarTac_eq.2
  rcases System.Platform.numBits_eq with hBits | hBits <;> simp [companyCount, h, hBits]

private def companies : alloc.vec.Vec (I32 × I32) :=
  ⟨List.replicate companyCount (0#i32, 0#i32),
    by simpa only [List.length_replicate] using companyCount_lt_max.le⟩

private def counterexample : CompactDb where
  title_ids := ⟨[0#i32], by have := Usize.cMax_bound_concrete.1; simp; omega⟩
  cast_infos := ⟨[⟨0#i32, 0#i32, 4#i32⟩], by
    have := Usize.cMax_bound_concrete.1
    simp
    omega⟩
  movie_companies := companies

private theorem counterexample_hyp : ProofContract.expectedHyp counterexample := by
  have hmax := Usize.cMax_bound_concrete.1
  constructor
  · simpa [InputCapacity, counterexample, companies, companyCount_lt_max] using
      (show 1 < Usize.max by omega)
  · simpa [AnswerCapacity, answerCount, counterexample, companies] using
      companyCount_lt_max.le

private theorem companies_len : (alloc.vec.Vec.len companies).val = companyCount := by
  simp [companies]

private theorem companies_index (i : Usize) (hi : i.val < companyCount) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (I32 × I32))
      companies i = ok (0#i32, 0#i32) := by
  rw [alloc.vec.Vec.index_slice_index]
  have hb : i.val < companies.val.length := by simpa [companies] using hi
  obtain ⟨row, h, hr⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec companies i hb)
  rw [h, hr]
  simp [companies]

private theorem company_bounds :
    q24_compact_loop1 companies (alloc.vec.Vec.len companies) 0#i32 0#i32 1#usize =
      ok (0#i32, 0#i32) := by
  have h :
      q24_compact_loop1 companies (alloc.vec.Vec.len companies) 0#i32 0#i32 1#usize
        ⦃ pair => pair = (0#i32, 0#i32) ⦄ := by
    unfold q24_compact_loop1
    apply loop.spec_decr_nat
      (inv := fun (lo, hi, _) => lo = 0#i32 ∧ hi = 0#i32)
      (measure := fun (_, _, i) => companyCount - i.val)
    · rintro ⟨lo, hi, i⟩ ⟨hlo, hhi⟩
      dsimp only at hlo hhi ⊢
      simp only [hlo, hhi]
      unfold q24_compact_loop1.body
      split
      next hlt =>
        have hi : i.val < companyCount := by
          change i.val < (alloc.vec.Vec.len companies).val at hlt
          rwa [companies_len] at hlt
        have hinc : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
          rw [core.num.Usize.wrapping_add_val_eq, UScalar.size_UScalarTyUsize]
          simp only [Usize.size_scalarTac_eq.1]
          have := companyCount_lt_max
          simp_scalar
        simp [companies_index i hi, lift, hinc]
        omega
      next => simp
    · exact ⟨rfl, rfl⟩
  obtain ⟨pair, heq, rfl⟩ := WP.spec_imp_exists h
  exact heq

private theorem zero_sparse_length :
    core.num.Usize.wrapping_mul (alloc.vec.Vec.len companies) 2#usize = 0#usize := by
  apply UScalar.eq_of_val_eq
  rw [core.num.Usize.wrapping_mul_val_eq, UScalar.size_UScalarTyUsize, companies_len]
  have htwo : (2#usize : Usize).val = 2 := by simp
  have hzero : (0#usize : Usize).val = 0 := by simp
  rw [htwo, hzero, double_companyCount, Nat.mod_self]

private theorem first_cast :
    q24_compact_loop0 counterexample.cast_infos (alloc.vec.Vec.len counterexample.cast_infos)
      0#usize = ok 0#usize := by
  unfold q24_compact_loop0
  rw [loop]
  have hbody :
      q24_compact_loop0.body counterexample.cast_infos
        (alloc.vec.Vec.len counterexample.cast_infos) 0#usize = ok (.done 0#usize) := by
    have hlt : (0#usize : Usize) < alloc.vec.Vec.len counterexample.cast_infos := by
      change (0#usize : Usize).val < (alloc.vec.Vec.len counterexample.cast_infos).val
      simp [counterexample]
    have hrow :
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice CastRow)
          counterexample.cast_infos 0#usize = ok ⟨0#i32, 0#i32, 4#i32⟩ := by
      rw [alloc.vec.Vec.index_slice_index]
      simp [alloc.vec.Vec.index_usize, counterexample]
    simp [q24_compact_loop0.body, hlt, hrow]
  rw [hbody]

private theorem no_buckets :
    q24_compact_loop2 0#usize (alloc.vec.Vec.new Bucket) 0#usize =
      ok (alloc.vec.Vec.new Bucket) := by
  unfold q24_compact_loop2
  rw [loop]
  simp [q24_compact_loop2.body]

private theorem usize_zero_to_u64 : UScalar.cast .U64 (0#usize : Usize) = 0#u64 := by
  apply UScalar.eq_of_val_eq
  simp [UScalar.cast_val_eq]

private theorem sparse_lookup_failure :
    company_slot 0#i32 0#i32 false (alloc.vec.Vec.new Bucket) companies =
      fail .divisionByZero := by
  have hlen : alloc.vec.Vec.len (alloc.vec.Vec.new Bucket) = 0#usize := by
    apply UScalar.eq_of_val_eq
    simp
  have hrem (x : U64) : x % (0#u64 : U64) = fail .divisionByZero := by
    change UScalar.rem x 0#u64 = _
    simp [UScalar.rem]
  have hshift :
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (IScalar.hcast .U32 0#i32))
        2654435761#u64 >>> 16#i32) = ok (0#u64 : U64) := by rfl
  simp only [company_slot, hlen, Bool.false_eq_true, if_false, lift, bind_tc_ok,
    hshift, usize_zero_to_u64, hrem, bind_tc_fail]

private theorem company_index_failure :
    q24_compact_loop3 companies (alloc.vec.Vec.len companies) 0#i32 0#usize false
      (alloc.vec.Vec.new Bucket) (alloc.vec.Vec.new Usize) = fail .divisionByZero := by
  unfold q24_compact_loop3
  rw [loop]
  have hlt : (0#usize : Usize) < alloc.vec.Vec.len companies := by
    change (0#usize : Usize).val < (alloc.vec.Vec.len companies).val
    rw [companies_len]
    simpa using companyCount_pos
  have hzero : (0#usize : Usize).val < companyCount := by simpa using companyCount_pos
  simp [q24_compact_loop3.body, hlt, companies_index _ hzero, sparse_lookup_failure]

private theorem counterexample_fails : q24_compact counterexample = fail .divisionByZero := by
  have hcompanies : alloc.vec.Vec.len counterexample.movie_companies ≠ 0#usize := by
    intro h
    have hv := congrArg UScalar.val h
    change (alloc.vec.Vec.len companies).val = (0#usize : Usize).val at hv
    rw [companies_len] at hv
    exact (Nat.ne_of_gt companyCount_pos) (by simpa using hv)
  have htitles : alloc.vec.Vec.len counterexample.title_ids ≠ 0#usize := by
    intro h
    have hv := congrArg UScalar.val h
    simp [counterexample] at hv
  have hcast : (0#usize : Usize) ≠ alloc.vec.Vec.len counterexample.cast_infos := by
    intro h
    have hv := congrArg UScalar.val h
    simp [counterexample] at hv
  have hzero : (0#usize : Usize).val < companyCount := by simpa using companyCount_pos
  have hindex := companies_index _ hzero
  simp only [q24_compact, if_neg hcompanies, if_neg htitles, first_cast, bind_tc_ok,
    if_neg hcast]
  have hdb : counterexample.movie_companies = companies := rfl
  rw [hdb, hindex]
  simp only [bind_tc_ok]
  change (q24_compact_loop1 companies (alloc.vec.Vec.len companies) 0#i32 0#i32 1#usize
    >>= _) = _
  rw [company_bounds]
  simp only [bind_tc_ok, lift, zero_sparse_length]
  let span := IScalar.hcast .U64
    (core.num.I64.wrapping_add
      (core.num.I64.wrapping_sub (IScalar.cast .I64 0#i32) (IScalar.cast .I64 0#i32))
      1#i64)
  have hsparse : ¬ span ≤ UScalar.cast .U64 (0#usize : Usize) := by
    rw [usize_zero_to_u64]
    decide
  change ((if span ≤ UScalar.cast .U64 (0#usize : Usize) then
      ok (true, UScalar.cast .Usize span) else ok (false, 0#usize)) >>= _) = _
  rw [if_neg hsparse, bind_tc_ok]
  change (q24_compact_loop2 0#usize (alloc.vec.Vec.new Bucket) 0#usize >>= _) = _
  rw [no_buckets, bind_tc_ok]
  change (q24_compact_loop3 companies (alloc.vec.Vec.len companies) 0#i32 0#usize false
    (alloc.vec.Vec.new Bucket) (alloc.vec.Vec.new Usize) >>= _) = _
  rw [company_index_failure, bind_tc_fail]

/-- The fixed capacity hypotheses admit an input that fails before producing output. -/
theorem q24_total_correctness_counterexample :
    ∃ db, ProofContract.expectedHyp db ∧ q24_compact db = fail .divisionByZero :=
  ⟨counterexample, counterexample_hyp, counterexample_fails⟩

/-- No solution with the contract's prescribed hypothesis can refine the FOL query. -/
theorem q24_no_solution_with_expected_hyp :
    ¬ ∃ solution : ProofContract.ExpectedSolution,
        solution.hyp = ProofContract.expectedHyp := by
  rintro ⟨solution, h⟩
  obtain ⟨db, hdb, hfail⟩ := q24_total_correctness_counterexample
  have hpost := solution.refines db (h.symm ▸ hdb)
  rw [hfail] at hpost
  exact hpost

end JoblightCompactRowQ24_optimized
