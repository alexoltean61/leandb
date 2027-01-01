import VerifiedBespoke.Joblight.Demo.Q18.FullRow.Contract
import Mathlib.Data.Nat.Bitwise

open Aeneas Aeneas.Std Aeneas.Std.WP
open DemoQuery VerifiedBespoke.GenericRows
open scoped JoblightDemoQ18

namespace JoblightDemoQ18

local notation "wordBits" => System.Platform.numBits

private theorem wordBits_ge_three : 3 ≤ wordBits := by
  rcases System.Platform.numBits_eq with h | h <;> omega

private theorem shift_one_spec (x : Usize) :
    (x <<< 1#i32) ⦃ y => y.val = x.val * 2 % 2 ^ wordBits ⦄ := by
  have h := Usize.ShiftLeft_IScalar_spec x 1#i32 (by decide)
    (by have := wordBits_ge_three; simpa using (show (1 : Int) < wordBits by omega))
  apply spec_mono h
  intro y hy
  simpa [Nat.shiftLeft_eq, Usize.size, Usize.numBits] using hy.1

private theorem and_single_bit (x n : Nat) :
    x &&& 2 ^ n = if x.testBit n then 2 ^ n else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : n = i
  · subst i
    cases hx : x.testBit n <;> simp [Nat.testBit_and, hx]
  · cases x.testBit n <;> simp [Nat.testBit_and, h]

private theorem xor_single_bit (x n : Nat) (hmod : x % 2 ^ n = 0) :
    x ^^^ 2 ^ n = (x / 2 ^ n ^^^ 1) * 2 ^ n := by
  have hp : 0 < 2 ^ n := by positivity
  conv_lhs => rw [← Nat.div_add_mod (x ^^^ 2 ^ n) (2 ^ n)]
  simp [Nat.xor_div_two_pow, Nat.xor_mod_two_pow, hmod, hp, Nat.mul_comm]

private theorem increment_spec (original : Usize) (bound : original.val + 1 < 2 ^ wordBits) :
    candidate.increment original ⦃ out => out.val = original.val + 1 ⦄ := by
  have runLoop :
      candidate.increment_loop original 1#usize ⦃ p =>
        p.1.val + p.2.val = original.val + 1 ∧
        (p.1.val ^^^ p.2.val) = p.1.val + p.2.val ⦄ := by
    unfold candidate.increment_loop
    apply loop.spec_decr_nat
      (inv := fun (x, bit) => ∃ n : Nat,
        bit.val = 2 ^ n ∧ x.val % 2 ^ n = 0 ∧
        x.val + bit.val = original.val + 1)
      (measure := fun (_, bit) => 2 ^ wordBits - bit.val)
    · intro ⟨x, bit⟩ ⟨n, hbit, hmod, hsum⟩
      unfold candidate.increment_loop.body
      have hx : (x.val / 2 ^ n) * 2 ^ n = x.val := by
        simpa [Nat.mul_comm, hmod] using Nat.div_add_mod x.val (2 ^ n)
      have hp : 0 < 2 ^ n := by positivity
      have hand : (x &&& bit).val = if x.val.testBit n then 2 ^ n else 0 := by
        rw [UScalar.val_and, hbit, and_single_bit]
      have hxor : (x ^^^ bit).val = (x.val / 2 ^ n ^^^ 1) * 2 ^ n := by
        rw [UScalar.val_xor, hbit, xor_single_bit x.val n hmod]
      cases hb : x.val.testBit n with
      | false =>
        have hz : x &&& bit = 0#usize := UScalar.eq_of_val_eq (by simp [hand, hb])
        have heven : Even (x.val / 2 ^ n) := by
          rw [Nat.testBit_eq_decide_div_mod_eq] at hb
          exact Nat.even_iff.mpr (by simp at hb; omega)
        simpa [lift, hz, ← UScalar.val_xor, hxor, Nat.xor_one_of_even heven,
          Nat.add_mul, hx, hbit] using (show x.val + 2 ^ n = original.val + 1 by omega)
      | true =>
        have handnz : x.val &&& bit.val ≠ 0 := by
          rw [← UScalar.val_and, hand]
          simp [hb]
        have hodd : Odd (x.val / 2 ^ n) := by
          rw [Nat.testBit_eq_decide_div_mod_eq] at hb
          exact Nat.odd_iff.mpr (of_decide_eq_true hb)
        obtain ⟨k, hk⟩ := hodd
        have hx' : x.val = k * (2 ^ n * 2) + 2 ^ n := by
          rw [← hx, hk]; ring
        have hxor' : (x ^^^ bit).val = k * (2 ^ n * 2) := by
          rw [hxor, Nat.xor_one_of_odd (show Odd (x.val / 2 ^ n) from ⟨k, hk⟩), hk]
          simp only [Nat.add_sub_cancel]
          ring
        have hdouble : bit.val * 2 < 2 ^ wordBits := by omega
        obtain ⟨shifted, hshiftEq, hshift⟩ := spec_imp_exists (shift_one_spec bit)
        rw [Nat.mod_eq_of_lt hdouble, hbit] at hshift
        simp [lift, handnz, hshiftEq]
        simp only [UScalar.val_xor] at hxor'
        refine ⟨⟨n + 1, by simpa [pow_succ] using hshift, ?_, by omega⟩, by omega⟩
        rw [hxor', pow_succ, Nat.mul_mod_left]
    · exact ⟨0, by simp, by simp only [pow_zero, Nat.mod_one], by simp⟩
  obtain ⟨⟨x, bit⟩, hloop, hsum, hxor⟩ := spec_imp_exists runLoop
  simp [candidate.increment, hloop, UScalar.val_xor, hxor, hsum]

/-- A capacity above the highest representable power of two is unreachable
by doubling from one. The next shift wraps to zero, which loops forever. -/
private theorem capacity_diverges (target : Usize)
    (htarget : 2 ^ (wordBits - 1) < target.val) :
    candidate.query_loop1 target 1#usize = .div := by
  let reachable (capacity : Usize) :=
    capacity.val = 0 ∨ ∃ n < wordBits, capacity.val = 2 ^ n
  unfold candidate.query_loop1
  suffices h : ∀ capacity, reachable capacity →
      loop (candidate.query_loop1.body target) capacity = .div by
    apply h
    exact Or.inr ⟨0, by have := wordBits_ge_three; omega, by simp⟩
  apply loop.fixpoint_induct (motive := fun f => ∀ capacity, reachable capacity →
    f capacity = .div)
  · refine (@Lean.Order.admissible_pi_apply Usize (fun _ => Result Usize) _
      (fun capacity res => reachable capacity → res = .div) ?_)
    intro capacity
    apply Lean.Order.admissible_flatOrder
    exact fun _ => rfl
  · intro recur ih capacity hcap
    have hlt : capacity < target := by
      rw [UScalar.lt_equiv]
      rcases hcap with hz | ⟨n, hn, he⟩
      · rw [hz]
        exact Nat.zero_lt_of_lt htarget
      · rw [he]
        exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) htarget
    obtain ⟨next, hshiftEq, hshift⟩ := spec_imp_exists (shift_one_spec capacity)
    simp [candidate.query_loop1.body, hlt, hshiftEq]
    apply ih
    rcases hcap with hz | ⟨n, hn, he⟩
    · exact Or.inl (by simp [hshift, hz])
    · rw [he, ← pow_succ] at hshift
      by_cases hnext : n + 1 < wordBits
      · exact Or.inr ⟨n + 1, hnext,
          hshift.trans (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hnext))⟩
      · have hwidth : n + 1 = wordBits := by omega
        exact Or.inl (by simp [hshift, hwidth])

private def keywordCount : Nat := 2 ^ (wordBits - 2) + 1

private theorem keywordCount_lt_max : keywordCount < Usize.max := by
  rw [keywordCount, Usize.max, Usize.numBits_eq]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num

private theorem target_gt_largest_power :
    2 ^ (wordBits - 1) < keywordCount * 2 % 2 ^ wordBits := by
  unfold keywordCount
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num

private def keywordRow : alloc.vec.Vec Cell :=
  ⟨[.Int 1#i64, .Int 1#i64, .Int 8200#i64], by simp; scalar_tac⟩

/-- All keyword rows pass the filter. The empty title and cast tables give
zero answers, even though the keyword table exceeds the sizing loop's limit. -/
def q18_counterexample : Db where
  movie_keyword := ⟨List.replicate keywordCount keywordRow,
    by simpa using keywordCount_lt_max.le⟩
  title := alloc.vec.Vec.new _
  cast_info := alloc.vec.Vec.new _

theorem q18_counterexample_expectedHyp : ProofContract.expectedHyp q18_counterexample := by
  have hmax : 0 < Usize.max := Nat.zero_lt_of_lt keywordCount_lt_max
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · simpa [q18_counterexample] using keywordCount_lt_max
  · intro row hrow
    change row ∈ List.replicate keywordCount keywordRow at hrow
    obtain rfl := (List.mem_replicate.mp hrow).2
    simp [keywordRow, validCell, intAt, cellInt]
  · simp [validTable, q18_counterexample, alloc.vec.Vec.new, hmax]
  · simp [validTable, q18_counterexample, alloc.vec.Vec.new, hmax]
  · simp [answerCount, q18_counterexample, alloc.vec.Vec.new]

private theorem scan_counterexample :
    candidate.query_loop0 q18_counterexample
      (alloc.vec.Vec.new candidate.KeywordRow) 0#usize ⦃ out =>
        out.2.2.2.val.length = keywordCount ⦄ := by
  unfold candidate.query_loop0
  apply loop.spec_decr_nat
    (inv := fun (keywords, row) => keywords.val.length = row.val ∧ row.val ≤ keywordCount)
    (measure := fun (_, row) => keywordCount - row.val)
  · intro ⟨keywords, row⟩ ⟨hcount, hrow⟩
    have hlen : (alloc.vec.Vec.len q18_counterexample.movie_keyword).val = keywordCount := by
      simp [q18_counterexample]
    by_cases hlt : row < alloc.vec.Vec.len q18_counterexample.movie_keyword
    · have hidx : row.val < keywordCount := by
        simpa only [UScalar.lt_equiv, hlen] using hlt
      have hindex : row.val < q18_counterexample.movie_keyword.val.length := by
        simpa [q18_counterexample] using hidx
      obtain ⟨r, hr, hrval⟩ := spec_imp_exists
        (alloc.vec.Vec.index_usize_spec q18_counterexample.movie_keyword row hindex)
      have helem : r = keywordRow := by
        simpa [q18_counterexample] using hrval
      subst r
      obtain ⟨next, hinc, hnext⟩ := spec_imp_exists (increment_spec row (by
        have h := keywordCount_lt_max
        rw [Usize.max, Usize.numBits_eq] at h
        omega))
      obtain ⟨more, hpush, hmore⟩ := spec_imp_exists
        (alloc.vec.Vec.push_spec keywords
          { movie_id := 1#i64, row_index := row, next := 0#usize }
          (by have := keywordCount_lt_max; omega))
      simp only [candidate.query_loop0.body, if_pos hlt, alloc.vec.Vec.index_slice_index,
        hr, bind_tc_ok]
      have hkw : keywordRow.index_usize 2#usize = .ok (.Int 8200#i64) := by
        simp [alloc.vec.Vec.index_usize, keywordRow]
      have hmovie : keywordRow.index_usize 1#usize = .ok (.Int 1#i64) := by
        simp [alloc.vec.Vec.index_usize, keywordRow]
      simp [helem, hkw, hmovie, hinc, hpush]
      change more.val.length = next.val ∧ next.val ≤ keywordCount ∧
        keywordCount - next.val < keywordCount - row.val
      simp only [hmore, List.length_append, List.length_singleton, hcount, hnext, true_and]
      omega
    · have hle : keywordCount ≤ row.val := by
        simpa only [UScalar.lt_equiv, hlen, not_lt] using hlt
      simpa [candidate.query_loop0.body, hlt] using
        (show keywords.val.length = keywordCount by omega)
  · simp

theorem q18_counterexample_diverges : DemoQuery.run q18_counterexample = .div := by
  obtain ⟨⟨movieKeyword, title, castInfo, keywords⟩, hscan, hcount⟩ :=
    spec_imp_exists scan_counterexample
  have hlen : (alloc.vec.Vec.len keywords).val = keywordCount := by simpa using hcount
  have hne : alloc.vec.Vec.len keywords ≠ 0#usize := by
    intro h
    have hz := congrArg UScalar.val h
    rw [hlen] at hz
    simp [keywordCount] at hz
  obtain ⟨target, hshift, htarget⟩ := spec_imp_exists (shift_one_spec (alloc.vec.Vec.len keywords))
  rw [hlen] at htarget
  have hdiv := capacity_diverges target (htarget ▸ target_gt_largest_power)
  simp only [DemoQuery.run, candidate.query, hscan, bind_tc_ok, uncurry_apply_pair,
    if_neg hne, hshift, hdiv, bind_tc_div]

theorem q18_no_solution_with_expected_hyp :
    ¬ ∃ solution : ProofContract.ExpectedSolution, solution.hyp = ProofContract.expectedHyp := by
  rintro ⟨solution, hhyp⟩
  have h := solution.refines q18_counterexample (hhyp ▸ q18_counterexample_expectedHyp)
  obtain ⟨rows, hrows, _⟩ := spec_imp_exists h
  simp [checkedRun, q18_counterexample_diverges] at hrows

end JoblightDemoQ18
