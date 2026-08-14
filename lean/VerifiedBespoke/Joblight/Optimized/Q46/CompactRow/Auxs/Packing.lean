import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.GroupIds

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_optimized_compact_q46.optimized

namespace JoblightCompactRowQ46_optimized

set_option maxHeartbeats 1500000

private def ordPrefix (keys : List Usize) (i : Nat) : List Usize :=
  keys.filter (fun o => decide (o.val < i))

private theorem ordPrefix_succ (keys : List Usize)
    (hp : keys.Pairwise (fun a b : Usize => a.val < b.val)) (o : Usize) :
    ordPrefix keys (o.val + 1) = ordPrefix keys o.val ++ if o ∈ keys then [o] else [] := by
  induction keys with
  | nil => simp [ordPrefix]
  | cons k ks ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hp
    by_cases he : k = o
    · subst k
      have h1 : ordPrefix ks (o.val + 1) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j hj h
        have hh : j.val < o.val + 1 := of_decide_eq_true h
        have ho := hhead j hj
        omega
      have h0 : ordPrefix (o::ks) o.val = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j hj h
        have hh : j.val < o.val := of_decide_eq_true h
        rcases List.mem_cons.mp hj with rfl | hj
        · exact (Nat.lt_irrefl _) hh
        · have ho := hhead j hj
          omega
      rw [h0, if_pos List.mem_cons_self, List.nil_append]
      unfold ordPrefix at h1 ⊢
      rw [List.filter_cons_of_pos (p := fun j : Usize => decide (j.val < o.val + 1)) (decide_eq_true (Nat.lt_succ_self o.val)), h1]
    · have hv : k.val ≠ o.val := fun h => he (UScalar.eq_of_val_eq h)
      have hk : (k.val < o.val + 1) ↔ k.val < o.val := by omega
      have h := ih htail
      unfold ordPrefix at h ⊢
      simp only [List.filter_cons, decide_eq_true_eq, List.mem_cons, Ne.symm he, false_or, hk]
      rw [h]
      split <;> rfl

private theorem matched_counts_spec (m : q46.MatchedRows) (ids : Vec Usize) (keys : List Usize)
    (hn : OrdinalIds ids keys ids.val.length)
    (horder : keys.Pairwise (fun a b : Usize => a.val < b.val))
    (hb : ∀ o ∈ keys, o.val < ids.val.length)
    (hm : OrdinalCounts m.counts ids.val.length m.rows.val) :
    q46.group_matched_loop0 {start := 0#usize, «end» := ids.len} m ids (Vec.new _)
      ⦃ r => r.1 = m ∧ CountsRep r.2 keys m.rows.val ⦄ := by
  unfold q46.group_matched_loop0
  apply WP.spec_mono (rangeLoop_spec 0#usize ids.len (Vec.new Usize)
    (q46.group_matched_loop0.body m ids) (fun counts => (m,counts)) _
    (fun i counts => CountsRep counts (ordPrefix keys i) m.rows.val)
    (by intros; rfl) (Nat.zero_le _) ?_ ?_)
  · rintro _ ⟨counts, rfl, hc⟩
    have he : ordPrefix keys ids.len.val = keys := by
      apply List.filter_eq_self.mpr
      intro o ho
      exact decide_eq_true (by simpa only [Vec.len_val] using hb o ho)
    exact ⟨rfl, he ▸ hc⟩
  · simp [CountsRep, ordPrefix]
  · intro next o counts _ hi hc
    have ho : o.val < ids.val.length := by simpa only [Vec.len_val] using hi
    apply bind_eq_spec (readAt_default_spec ids o ho)
    let c := ids.val[o.val]!
    have hcode := hn.code_at o ho
    change CodeAt keys o c at hcode
    have hp := ordPrefix_succ keys horder o
    split
    next hnonzero =>
      have hmem : o ∈ keys := by
        by_contra ha
        have hz : c = 0#usize := UScalar.eq_of_val_eq (hcode.1.mpr ha)
        exact (bne_iff_ne.mp hnonzero) hz
      rw [if_pos hmem] at hp
      apply bind_eq_spec (readAt_default_spec m.counts o (hm.length_eq ▸ ho))
      have hsize : counts.val.length < Usize.max := by
        have h1 := counts_rep_length hc
        have h4 := increasing_length (ordPrefix keys o.val)
          (horder.filter _) 0 o.val (by
            intro j hj
            exact ⟨Nat.zero_le _, of_decide_eq_true (List.mem_filter.mp hj).2⟩)
        rw [Nat.sub_zero] at h4
        have hmax := ids.property
        omega
      step as ⟨counts', hpush⟩
      refine ⟨counts', rfl, ?_⟩
      unfold CountsRep at hc ⊢
      rw [hp, hpush, List.map_append, List.map_append, hc]
      simp only [List.map_singleton]
      rw [hm.count_eq o ho]
    next hzero =>
      have hz : c = 0#usize := Classical.not_not.mp (fun h => hzero (bne_iff_ne.mpr h))
      have hnot : o ∉ keys := hcode.1.mp (congrArg UScalar.val hz)
      refine ⟨counts, rfl, ?_⟩
      simpa only [hp, if_neg hnot, List.append_nil] using hc


private def ordinalScatterBody (force : Bool) (rows : Vec OrdinalRow) (ids : Vec Usize)
    (iter : Range) (positions : Vec Usize) (values : Vec I32) :
    Result (ControlFlow (Range × Vec Usize × Vec I32) (Vec I32)) := do
  let (o, iter') ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let (ordinal, payload) ← readAt rows i
    let code ← readAt ids ordinal
    if force || code != 0#usize then
      let group ← code - 1#usize
      let position ← readAt positions group
      let (_, putValue) ← Vec.index_mut (core.slice.index.SliceIndexUsizeSlice I32) values position
      let next ← position + 1#usize
      let (_, putPosition) ← Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) positions group
      ok (cont (iter', putPosition next, putValue payload))
    else ok (cont (iter', positions, values))

private theorem ordinal_scatter_spec (force : Bool) (rows : Vec OrdinalRow) (ids : Vec Usize)
    (keys : List Usize) (values : Vec I32) (positions : Vec Usize) (hn : keys.Nodup)
    (hcodes : OrdinalIds ids keys ids.val.length)
    (hb : ∀ r ∈ rows.val, (r : OrdinalRow).1.val < ids.val.length)
    (hforce : force = true → ∀ r ∈ rows.val, (r : OrdinalRow).1 ∈ keys)
    (hvalues : values.val = scatterState keys [] rows.val)
    (hpositions : PositionsRep positions keys rows.val []) :
    loop (fun (iter, pos, vs) => ordinalScatterBody force rows ids iter pos vs)
      ({start := 0#usize, «end» := rows.len}, positions, values)
      ⦃ result => result.val = packedPayloads rows.val keys ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, positions, values⟩ =>
      iter.end = rows.len ∧ iter.start ≤ iter.end ∧
      values.val = scatterState keys (rows.val.take iter.start.val) (rows.val.drop iter.start.val) ∧
      PositionsRep positions keys rows.val (rows.val.take iter.start.val))
    (measure := fun (iter, _, _) => iter.end.val - iter.start.val)
  · rintro ⟨iter, positions, values⟩ ⟨hend, hstart, hvals, hpositions⟩
    dsimp only
    unfold ordinalScatterBody
    simp only [readAt]
    step
    split
    · simp only [WP.spec_ok]
      have he : iter.start.val = rows.val.length := by grind
      simpa [he, scatterState_empty_after] using hvals
    next i =>
      simp at o_post1
      step as ⟨key, value, hrow⟩
      have hrow' : rows.val[iter.start.val]? = some (key, value) := by grind
      have hi : iter.start.val < rows.val.length := by grind
      have htake : rows.val.take iter'.start.val = rows.val.take iter.start.val ++ [(key,value)] := by
        rw [o_post1.2.2, List.take_add_one, hrow']
        rfl
      have hdrop : rows.val.drop iter.start.val = (key,value) :: rows.val.drop iter'.start.val := by
        rw [List.drop_eq_getElem_cons hi, o_post1.2.2]
        congr 1
        grind
      let before := rows.val.take iter.start.val
      let after := rows.val.drop iter'.start.val
      have hsplit : before ++ rows.val.drop iter.start.val = rows.val :=
        List.take_append_drop _ _
      have ho : key.val < ids.val.length := hb (key,value) (List.mem_of_getElem? hrow')
      have hcode := hcodes.code_at key ho
      apply bind_eq_spec (readAt_default_spec ids key ho)
      let code := ids.val[key.val]!
      change CodeAt keys key code at hcode
      change WP.spec (if force || code != 0#usize then _ else _) _
      split
      next hnonzero =>
        have hpositive : 0 < code.val := by
          apply Nat.pos_of_ne_zero
          intro hz
          have hz' : code = 0#usize := UScalar.eq_of_val_eq hz
          have he : force = true := by
            by_contra h
            have hf := Bool.eq_false_of_not_eq_true h
            rw [hf, hz'] at hnonzero
            exact absurd hnonzero (by decide)
          exact (hcode.1.mp hz) (hforce he (key,value) (List.mem_of_getElem? hrow'))
        have hkey : keys[code.val - 1]? = some key := (hcode.2 _).mp (by omega)
        have hfull : before ++ (key,value) :: after = rows.val := by
          rw [← hdrop, hsplit]
        step as ⟨group, hgroup⟩
        have hgroup' : group.val = code.val - 1 := by scalar_tac
        have hkey' : keys[group.val]? = some key := by simpa [hgroup'] using hkey
        obtain ⟨position, hposition, hpositionval⟩ := hpositions.2 _ _ hkey'
        have hgbound : group.val < positions.val.length := by
          rw [hpositions.1]
          exact (List.getElem?_eq_some_iff.mp hkey').1
        have hlookup : Vec.index_usize positions group = ok position := by
          simp [Vec.index_usize, hposition]
        rw [hlookup, bind_tc_ok]
        have hposbound : position.val < values.val.length := by
          have hb := baseOffset_payload_bound rows.val keys hkey'
          have hpref : (payloads rows.val key).length >
              (payloads (rows.val.take iter.start.val) key).length := by
            have hpfull : payloads rows.val key =
                payloads (rows.val.take iter.start.val) key ++
                  value :: payloads (rows.val.drop iter'.start.val) key := by
              calc
                _ = payloads (before ++ (key,value) :: after) key := congrArg (fun rs => payloads rs key) hfull.symm
                _ = _ := by simp [before, after, payloads]
            rw [hpfull]
            simp only [List.length_append, List.length_cons]
            omega
          have hlength : values.val.length = (packedPayloads rows.val keys).length := by
            rw [hvals, scatterState_length, hsplit]
          omega
        step as ⟨old, back, hold, hback⟩
        have hcap : position.val + 1 ≤ Usize.max := by
          have hm : values.val.length ≤ Usize.max := values.property
          omega
        step as ⟨next, hnext⟩
        step as ⟨oldpos, backpos, holdpos, hbackpos⟩
        rw [hback, hbackpos]
        refine ⟨by grind, by grind, ?_, ?_, by grind⟩
        · simp only [Vec.set]
          rw [hvals, htake, hdrop]
          have hh := scatterState_step keys hn (rows.val.take iter.start.val)
            (key,value) (rows.val.drop iter'.start.val) group.val hkey'
          rw [hfull] at hh
          rw [hh]
          congr 1
        · rw [htake]
          exact positions_update positions keys rows.val (rows.val.take iter.start.val)
            (key,value) hn hpositions group position next hkey' hposition hnext
      next hzero =>
        have hz : code = 0#usize := Classical.not_not.mp (fun h =>
          hzero (by rw [bne_iff_ne.mpr h, Bool.or_true]))
        have hskip := hcode.1.mp (congrArg UScalar.val hz)
        simp only [WP.spec_ok]
        refine ⟨by grind, by grind, ?_, ?_, by grind⟩
        · rw [hvals, htake, hdrop, scatterState_absent keys _ (key,value) _ hskip]
        · rw [htake]
          exact positions_absent positions keys _ _ (key,value) hpositions hskip
  · simpa using And.intro hvalues hpositions


private theorem packed_length_eq (rows : List OrdinalRow) (keys : List Usize)
    (hn : keys.Nodup) (hm : ∀ r ∈ rows, (r : OrdinalRow).1 ∈ keys) :
    (packedPayloads rows keys).length = rows.length := by
  simp only [packedPayloads, List.length_flatMap]
  induction rows with
  | nil => simp [payloads]
  | cons r rs ih =>
    rw [sum_payload_counts_cons r rs keys hn, if_pos (hm r List.mem_cons_self)]
    rw [ih (fun r hr => hm r (List.mem_cons_of_mem _ hr))]
    rfl

private theorem initial_positions {keys : List Usize} {rows : List OrdinalRow}
    {counts offsets positions : Vec Usize}
    (hc : CountsRep counts keys rows) (ho : OffsetsRep offsets counts)
    (hp : positions.val = offsets.val.take counts.len.val) :
    PositionsRep positions keys rows [] := by
  have hlen : counts.len.val = keys.length := (Vec.len_val counts).trans (counts_rep_length hc)
  have hof := offsets_rep_length ho
  refine ⟨?_, ?_⟩
  · rw [hp, List.length_take, hlen]
    have he : counts.val.length = keys.length := counts_rep_length hc
    omega
  · intro g o hg
    have hlt := (List.getElem?_eq_some_iff.mp hg).1
    obtain ⟨pos, hgpos, hv⟩ := offsets_rep_get ho
      (by have he := counts_rep_length hc; omega : g ≤ counts.val.length)
    refine ⟨pos, ?_, ?_⟩
    · rw [hp, List.getElem?_take, hlen, if_pos hlt]
      exact hgpos
    · rw [hv, counts_rep_prefix hc]
      rfl

private theorem prefix_offsets_for (counts : Vec Usize) (keys : List Usize) (rows : List OrdinalRow)
    (hn : keys.Nodup) (hc : CountsRep counts keys rows) (hkeys : keys.length < Usize.max)
    (hrows : rows.length ≤ Usize.max) :
    join.prefix_offsets counts ⦃ offsets => OffsetsRep offsets counts ⦄ := by
  have hcap : counts.val.length < Usize.max := counts_rep_length hc ▸ hkeys
  have hsum : (counts.val.map fun x => x.val).sum ≤ Usize.max := by
    rw [hc]
    exact (sum_payload_counts_le rows keys hn).trans hrows
  exact prefix_offsets_spec counts hcap hsum

private theorem positions_for {counts offsets : Vec Usize} (ho : OffsetsRep offsets counts) :
    join.scatter_loop1 {start := 0#usize, «end» := counts.len} offsets (Vec.new _)
      ⦃ pos => pos.val = offsets.val.take counts.len.val ⦄ := by
  apply scatter_positions_spec
  have hlen := offsets_rep_length ho
  rw [Vec.len_val]
  change counts.val.length ≤ _
  omega

theorem group_cast_spec (rows : Vec OrdinalRow) (counts ids : Vec Usize)
    (hc : OrdinalCounts counts ids.val.length rows.val)
    (hinit : ids.val = List.replicate ids.val.length 0#usize)
    (hsize : ids.val.length < Usize.max)
    (hbound : ∀ r ∈ rows.val, (r : OrdinalRow).1.val < ids.val.length) :
    q46.group_cast rows counts ids ⦃ out => ∃ keys,
      LiveOrdinals counts keys ∧ OrdinalIds out.2 keys ids.val.length ∧
        ColumnRep out.1 keys rows.val ⦄ := by
  unfold q46.group_cast
  apply WP.spec_bind (cast_ids_spec counts ids rows.val hc hinit)
  rintro ⟨ids', groupCounts⟩ ⟨keys, hlive, hids, hcounts⟩
  have hb (o : Usize) (hm : o ∈ keys) : o.val < ids.val.length := by
    rw [← hc.length_eq]
    exact ((hlive.mem_iff o).mp hm).1
  have hk : keys.length < Usize.max := by
    have h := increasing_length keys hlive.increasing 0 ids.val.length
      (fun o ho => ⟨Nat.zero_le _, hb o ho⟩)
    omega
  have hmem : ∀ r ∈ rows.val, (r : OrdinalRow).1 ∈ keys := by
    rintro ⟨o,id⟩ hr
    have ho := hbound _ hr
    refine (hlive.mem_iff o).mpr ⟨hc.length_eq ▸ ho, ?_⟩
    rw [hc.count_eq o ho]
    apply List.length_pos_of_mem (a := id)
    exact List.mem_filterMap.mpr ⟨(o,id), hr, by simp⟩
  apply WP.spec_bind (prefix_offsets_for groupCounts keys rows.val hlive.nodup hcounts hk rows.property)
  intro offsets hoffsets
  apply WP.spec_bind (positions_for hoffsets)
  intro positions hpositions
  apply WP.spec_bind (scatter_zeroes_spec rows.len)
  intro values hvalues
  have hval : values.val = scatterState keys [] rows.val := by
    rw [hvalues, scatterState_empty_before, packed_length_eq rows.val keys hlive.nodup hmem, Vec.len_val]
  have hids' : OrdinalIds ids' keys ids'.val.length := hids.length_eq.symm ▸ hids
  have hscatter := ordinal_scatter_spec true rows ids' keys values positions hlive.nodup hids'
    (fun r hr => hids.length_eq ▸ hbound r hr) (fun _ => hmem) hval
    (initial_positions hcounts hoffsets hpositions)
  apply WP.spec_bind (show q46.group_cast_loop3 {start := 0#usize, «end» := rows.len} rows ids' positions values
    ⦃ result => result.val = packedPayloads rows.val keys ⦄ from hscatter)
  intro result hresult
  exact ⟨keys, hlive, hids, columnRep_of_packing _ _ hlive.nodup _ _ _ hcounts hoffsets hresult⟩

theorem group_matched_spec (matched : q46.MatchedRows) (ids : Vec Usize) (keys : List Usize)
    (hid : OrdinalIds ids keys ids.val.length)
    (horder : keys.Pairwise (fun a b : Usize => a.val < b.val))
    (hn : keys.Nodup) (hbound : ∀ o ∈ keys, o.val < ids.val.length)
    (hcount : OrdinalCounts matched.counts ids.val.length matched.rows.val)
    (hsmall : keys.length < Usize.max)
    (hrows : ∀ r ∈ matched.rows.val, (r : OrdinalRow).1.val < ids.val.length) :
    q46.group_matched matched ids ⦃ col => ColumnRep col keys matched.rows.val ⦄ := by
  unfold q46.group_matched
  apply WP.spec_bind (matched_counts_spec matched ids keys hid horder hbound hcount)
  rintro ⟨matched', counts⟩ ⟨heq, hc⟩
  change matched' = matched at heq
  subst matched'
  apply WP.spec_bind (prefix_offsets_for counts keys matched.rows.val hn hc hsmall matched.rows.property)
  intro offsets hoffsets
  apply WP.spec_bind (positions_for hoffsets)
  intro positions hpositions
  obtain ⟨total, htotal, hval⟩ := offsets_rep_get hoffsets (by
    simp only [Vec.len_val, Nat.le_refl] : counts.len.val ≤ counts.val.length)
  apply bind_eq_spec (readAt_spec offsets counts.len total htotal)
  apply WP.spec_bind (scatter_zeroes_spec total)
  intro values hvalues
  have hval' : values.val = scatterState keys [] matched.rows.val := by
    rw [hvalues, scatterState_empty_before, hval, Vec.len_val]
    change List.replicate (prefixSum counts.val counts.val.length) 0#i32 = _
    rw [prefixSum_end, counts_rep_total hc]
  have hscatter := ordinal_scatter_spec false matched.rows ids keys values positions hn hid hrows
    (fun h => nomatch h) hval' (initial_positions hc hoffsets hpositions)
  apply WP.spec_bind (show q46.group_matched_loop3 {start := 0#usize, «end» := matched.rows.len}
      matched.rows ids positions values
      ⦃ result => result.val = packedPayloads matched.rows.val keys ⦄ from hscatter)
  intro result hresult
  exact columnRep_of_packing _ _ hn _ _ _ hc hoffsets hresult

end JoblightCompactRowQ46_optimized
