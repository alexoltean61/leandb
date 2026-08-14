import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.DensePacking
import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.DenseScatter

open Aeneas Aeneas.Std alloc.vec Result
open joblight_optimized_compact_q30
open optimized.compact.q30 core.num

namespace JoblightCompactRowQ30_optimized

@[step]
theorem dense_new_spec (titles companies : Vec KeyRow) :
    DenseTitleIndex.new titles companies ⦃ opt =>
      ∀ idx, opt = some idx → DenseRep idx titles.val companies.val ⦄ := by
  unfold DenseTitleIndex.new
  simp only [lift, bind_tc_ok]
  split
  · simp
  next hguard =>
    have hmax : (UScalar.cast .Usize U32.MAX).val = U32.max := by
      rw [U32.cast_Usize_val_eq, U32.max_eq]
      decide
    have hcap : companies.val.length < U32.max := by
      change ¬ (UScalar.cast .Usize U32.MAX).val ≤ companies.val.length at hguard
      omega
    apply WP.spec_bind (dense_size_spec titles)
    intro opt hsize
    cases opt with
    | none => simp
    | some size =>
      obtain ⟨_, hslots⟩ := hsize size rfl
      apply WP.spec_bind (dense_init_positions_spec size)
      intro zeros hzero
      apply WP.spec_bind (dense_mark_titles_spec titles size.val zeros hslots hzero)
      rintro ⟨suitable, marked⟩ hmarked
      cases suitable with
      | false => simp
      | true =>
        have hmark := hmarked rfl
        apply WP.spec_bind
          (dense_count_rows_spec companies size.val marked (denseSlots titles.val)
            hmark hslots hcap)
        intro counts hcounts
        apply WP.spec_bind
          (dense_ranges_spec companies.val size.val counts (denseSlots titles.val) hcounts hcap)
        rintro ⟨cursors, stop, ranges⟩ ⟨hcursors, hstop, hranges⟩
        apply WP.spec_bind (dense_init_payloads_spec (UScalar.cast .Usize stop))
        intro zeros hzero
        have hz : zeros.val = List.replicate
            (packedPayloads (denseRows (denseSlots titles.val) companies.val)
              (List.range size.val)).length 0#i32 := by
          simpa only [U32.cast_Usize_val_eq, hstop] using hzero
        apply WP.spec_bind
          (dense_scatter_spec companies (denseSlots titles.val) size.val cursors zeros
            hslots hcap hcursors hz)
        intro packed hpacked
        simp only [WP.spec_ok]
        intro idx hidx
        cases hidx
        exact dense_rep_of_packing titles.val companies.val size.val _ hmark.2.1 hslots
          hranges hpacked

end JoblightCompactRowQ30_optimized
