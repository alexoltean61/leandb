import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Groups
import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Range

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_optimized_compact_q30.schema joblight_optimized_compact_q30.optimized
open joblight_optimized_compact_q30.optimized.q30

namespace JoblightCompactRowQ30_optimized

set_option maxHeartbeats 2000000

private theorem sparse_group_ids_spec (groups : Usize) :
    TitleIndex.new_loop0 { start := 0#usize, «end» := groups } (Vec.new Usize)
      ⦃ ids => ids.val.map (·.val) = (List.range groups.val).map (· + 1) ⦄ := by
  unfold TitleIndex.new_loop0
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, ids⟩ => iter.end = groups ∧ iter.start ≤ groups ∧
      ids.val.map (·.val) = (List.range iter.start.val).map (· + 1))
    (measure := fun (iter, _) => groups.val - iter.start.val)
  · rintro ⟨iter, ids⟩ ⟨hend, hstart, hids⟩
    dsimp only
    unfold TitleIndex.new_loop0.body
    step
    split
    · simp only [WP.spec_ok]
      have he : iter.start = groups := by grind
      simpa only [he] using hids
    next i =>
      simp at o_post1
      have hlen : ids.val.length = iter.start.val := by
        simpa only [List.length_map, List.length_range] using congrArg List.length hids
      have hcap : ids.val.length < Usize.max := by scalar_tac
      step as ⟨code, hcode⟩
      step as ⟨ids1, hids1⟩
      refine ⟨by grind, by grind, ?_, by grind⟩
      rw [hids1, List.map_append, hids, o_post1.2.2, List.range_succ, List.map_append]
      simp only [List.map_cons, List.map_nil]
      congr 2
      grind
  · simp

private theorem sparse_title_counts_get {keys : List I32} {titles : List KeyRow}
    {counts : Vec Usize} {group : Nat} {key : I32} (h : CountsRep counts keys titles)
    (hk : keys[group]? = some key) :
    ∃ n : Usize, counts.val[group]? = some n ∧ n.val = titleCount titles key := by
  have hh := congrArg (fun xs : List Nat => xs[group]?) h
  simp only [List.getElem?_map, hk, Option.map_some] at hh
  cases hg : counts.val[group]? with
  | none => simp [hg] at hh
  | some n => exact ⟨n, rfl, by simpa [hg, titleCount] using hh⟩

private theorem sparse_title_counts_spec (titles : Vec KeyRow) (keys : index.KeyIndex)
    (zeroes : Vec Usize) (hl : LookupRep keys) (hn : keys.keys.val.Nodup)
    (hz : zeroes.val = List.replicate keys.keys.val.length 0#usize) :
    TitleIndex.new_loop1 { start := 0#usize, «end» := titles.len } titles keys zeroes
      ⦃ counts => CountsRep counts keys.keys.val titles.val ⦄ := by
  unfold TitleIndex.new_loop1
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, counts⟩ => iter.end = titles.len ∧ iter.start ≤ iter.end ∧
      CountsRep counts keys.keys.val (titles.val.take iter.start.val))
    (measure := fun (iter, _) => iter.end.val - iter.start.val)
  · rintro ⟨iter, counts⟩ ⟨hend, hstart, hcounts⟩
    dsimp only
    unfold TitleIndex.new_loop1.body
    step
    split
    · simp only [WP.spec_ok]
      have he : iter.start.val = titles.val.length := by grind
      simpa [he] using hcounts
    next i =>
      simp at o_post1
      step as ⟨key, value, hget⟩
      have hrow : titles.val[iter.start.val]? = some (key, value) := by grind
      have ht : titles.val.take iter1.start.val =
          titles.val.take iter.start.val ++ [(key, value)] := by
        rw [o_post1.2.2, List.take_add_one, hrow]
        rfl
      apply WP.spec_bind (hl key)
      intro found hf
      cases found with
      | none =>
        have habsent := hf.1.mp rfl
        refine ⟨by grind, by grind, ?_, by grind⟩
        unfold CountsRep at hcounts ⊢
        rw [ht, hcounts]
        apply List.map_congr_left
        intro other hmem
        have hne : key ≠ other := fun h => habsent (h ▸ hmem)
        simp [payloads_append_row, hne]
      | some group =>
        have hk := (hf.2 group).mp rfl
        obtain ⟨old, hold, holdval⟩ := sparse_title_counts_get hcounts hk
        have hb := (List.getElem?_eq_some_iff.mp hold).1
        step as ⟨prev, back, hprev, hback⟩
        have he : prev = old := by grind
        subst prev
        have hcap : old.val + 1 ≤ Usize.max := by
          have hp := payloads_length_le (titles.val.take iter.start.val) key
          have htlen := List.length_take_le iter.start.val titles.val
          have hi : iter.start.val < titles.val.length := by grind
          have hm := titles.property
          unfold titleCount at holdval
          omega
        step as ⟨count, hcount⟩
        rw [hback]
        refine ⟨by grind, by grind, ?_, by grind⟩
        unfold CountsRep at hcounts ⊢
        simp only [Vec.set, List.map_set, hcounts, ht]
        rw [payload_counts_update _ _ hn (key, value) group.val hk]
        congr 1
        rw [(List.getElem?_eq_some_iff.mp hold).2] at hcount
        exact hcount.trans (congrArg (· + 1) holdval)
  · simp [CountsRep, hz, payloads]

/-- A sparse index counts title occurrences and stores company payloads for its keys. -/
structure SparseTitleIndexRep (idx : TitleIndex) (titles companies : List KeyRow) : Prop where
  keys : IndexRep idx.keys titles
  counts : CountsRep idx.title_counts idx.keys.keys.val titles
  column : ColumnRep idx.companies idx.keys.keys.val companies

theorem sparse_new_spec (titles companies : Vec KeyRow)
    (htitles : titles.val.length < Usize.max) (hcompanies : companies.val.length < Usize.max) :
    TitleIndex.new titles companies
      ⦃ idx => SparseTitleIndexRep idx titles.val companies.val ⦄ := by
  unfold TitleIndex.new
  step with index_new_spec as ⟨keys, hkeys, hlen, _⟩
  unfold index.KeyIndex.len
  rw [bind_tc_ok]
  step with filled_spec as ⟨zeroes, hz⟩
  step with sparse_group_ids_spec as ⟨ids, hids⟩
  step with sparse_title_counts_spec titles keys zeroes hkeys.1 hkeys.2.1 hz as ⟨counts, hcounts⟩
  have hkeycap : keys.keys.val.length < Usize.max := hlen.trans_lt htitles
  have hcodes := ordinal_group_codes keys ids hkeys.1 hkeys.2.1 hids
  step with group_column_spec companies keys ids keys.keys.len keys.keys.val hkeys.2.1
    (fun _ => true) hcodes rfl hcompanies hkeycap as ⟨column, hcolumn⟩
  exact ⟨hkeys, hcounts, by simpa [activeRows] using hcolumn⟩

private theorem sparse_emit_repeated_spec (v : Vec I32) (movie cast : I32)
    (lo hi count : Usize) (acc : Vec RowTCiMc)
    (horder : lo.val ≤ hi.val) (hbound : hi.val ≤ v.val.length)
    (hcap : acc.val.length + count.val * (hi.val - lo.val) ≤ Usize.max) :
    TitleIndex.emit_loop0 { start := 0#usize, «end» := count } v movie cast acc lo hi
      ⦃ out => out.val = acc.val ++ repeatedRows count.val
        (projectedRows movie cast ((v.val.drop lo.val).take (hi.val - lo.val))) ⦄ := by
  let chunk := projectedRows movie cast ((v.val.drop lo.val).take (hi.val - lo.val))
  have hlen : chunk.length = hi.val - lo.val := by
    simp [chunk, projectedRows]
    omega
  have h := forRange_spec 0#usize count acc chunk.length (fun _ => chunk)
    (TitleIndex.emit_loop0.body v movie cast lo hi)
    (fun iter _ res => do
      let out ← TitleIndex.emit_loop0_loop0 { start := lo, «end» := hi } v movie cast res
      ok (cont (iter, out)))
    (by intros; rfl) (by scalar_tac) (by simpa [hlen] using hcap) (by
      intro iter _ _ _ res hres
      rw [hlen] at hres
      have hemit := emit_interval_spec v movie cast lo hi res
        (TitleIndex.emit_loop0_loop0.body v movie cast) (by intros; rfl) horder hbound hres
      apply WP.spec_bind hemit
      intro out hout
      exact ⟨out, rfl, by rw [hout, List.length_append], hout⟩)
  apply WP.spec_mono h
  intro out hout
  simpa [range_repeat] using hout.2

theorem sparse_emit_spec (idx : TitleIndex) (titles companies : List KeyRow)
    (hr : SparseTitleIndexRep idx titles companies) (movie cast : I32) (acc : Vec RowTCiMc)
    (hcap : acc.val.length + (castRows titles companies (movie, cast)).length ≤ Usize.max) :
    idx.emit movie cast acc
      ⦃ out => out.val = acc.val ++ castRows titles companies (movie, cast) ⦄ := by
  unfold TitleIndex.emit
  apply WP.spec_bind (hr.keys.1 movie)
  intro found hf
  cases found with
  | none =>
    have habsent := hf.1.mp rfl
    have hp : payloads titles movie = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro id h
      apply habsent
      apply (hr.keys.2.2 movie).mpr
      refine ⟨id, ?_⟩
      simp only [payloads, List.mem_filterMap] at h
      obtain ⟨⟨key, value⟩, hmem, he⟩ := h
      split at he <;> simp_all
    simp [WP.spec_ok, castRows, titleCount, hp, repeatedRows]
  | some group =>
    simp only [Vec.index_slice_index]
    have hk := (hf.2 group).mp rfl
    obtain ⟨lo, hi, hlo, hhi, horder, hbound, hslice⟩ := hr.column.2.2 group.val movie hk
    obtain ⟨count, hc, hcval⟩ := sparse_title_counts_get hr.counts hk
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
    have hlen : hi.val - lo.val =
        ((idx.companies.values.val.drop lo.val).take (hi.val - lo.val)).length := by
      simp
      omega
    have heq : repeatedRows count.val
        (projectedRows movie cast
          ((idx.companies.values.val.drop lo.val).take (hi.val - lo.val))) =
        castRows titles companies (movie, cast) := by
      simp [castRows, hcval, hslice]
    apply WP.spec_mono (sparse_emit_repeated_spec _ _ _ _ _ _ _ horder hbound (by
      rw [← heq, repeatedRows_length, projectedRows, List.length_map, ← hlen] at hcap
      exact hcap))
    intro out hout
    simpa only [heq] using hout

end JoblightCompactRowQ30_optimized
