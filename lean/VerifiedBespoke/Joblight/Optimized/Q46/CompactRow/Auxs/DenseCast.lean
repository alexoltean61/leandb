import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Scans

open Aeneas Aeneas.Std WP Result ControlFlow
open joblight_optimized_compact_q46 optimized.q46 optimized.index

namespace JoblightCompactRowQ46_optimized

/-- The maximum used to allocate the direct cast membership table
bounds every seed key. -/
theorem cast_largest_spec (seed : alloc.vec.Vec (I32 × I32)) (largest : I32)
    (hseed : 0 < seed.val.length) (hnonnegative : 0 ≤ largest.val)
    (hfirst : ∀ row, seed.val[0]? = some row → row.1.val ≤ largest.val) :
    scan_cast_loop0 ⟨1#usize, alloc.vec.Vec.len seed⟩ seed largest ⦃ maxKey =>
      0 ≤ maxKey.val ∧ ∀ row ∈ seed.val, row.1.val ≤ maxKey.val ⦄ := by
  unfold scan_cast_loop0
  apply loop.spec_decr_nat
    (measure := fun (it, _) => it.end.val - it.start.val)
    (inv := fun (it, current) => it.end.val = seed.val.length ∧ it.start.val ≤ it.end.val ∧
      0 ≤ current.val ∧ ∀ row ∈ seed.val.take it.start.val, row.1.val ≤ current.val)
  · rintro ⟨it, current⟩ ⟨hend, hstart, hnonneg, hinv⟩
    unfold scan_cast_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
      rintro ⟨opt, next⟩ h
      change opt = some it.start ∧ next.start.val = it.start.val + 1 ∧ next.end = it.end at h
      rcases h with ⟨hopt, hnext, he⟩
      simp only [hopt, alloc.vec.Vec.index_slice_index]
      have hi : it.start.val < seed.val.length := hend ▸ hlt
      apply spec_bind (alloc.vec.Vec.index_usize_spec seed it.start hi)
      rintro ⟨key, id⟩ hrow
      have hstep : seed.val.take next.start.val = seed.val.take it.start.val ++ [(key, id)] := by
        rw [hnext, List.take_succ_eq_append_getElem hi, ← hrow]
      have hnextLen : next.end.val = seed.val.length := he ▸ hend
      have hnextLe : next.start.val ≤ next.end.val := by rw [he, hnext]; omega
      have hdec : next.end.val - next.start.val < it.end.val - it.start.val := by rw [he, hnext]; omega
      change WP.spec (if key > current then ok (cont (next, key)) else ok (cont (next, current))) _
      split
      · next hk =>
        have hl : current.val < key.val := hk
        apply (spec_ok _).mpr
        refine ⟨⟨hnextLen, hnextLe, le_trans hnonneg (le_of_lt hl), ?_⟩, hdec⟩
        intro row hr
        rw [hstep, List.mem_append, List.mem_singleton] at hr
        exact hr.elim (fun h => le_trans (hinv row h) (le_of_lt hl)) (fun h => h ▸ le_rfl)
      · next hk =>
        have hl : key.val ≤ current.val := by change ¬ current.val < key.val at hk; omega
        apply (spec_ok _).mpr
        refine ⟨⟨hnextLen, hnextLe, hnonneg, ?_⟩, hdec⟩
        intro row hr
        rw [hstep, List.mem_append, List.mem_singleton] at hr
        exact hr.elim (hinv row) (fun h => h ▸ hl)
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
      rintro ⟨opt, next⟩ h
      change opt = none ∧ next = it at h
      simp only [h.1]
      apply (spec_ok _).mpr
      have he : it.start.val = seed.val.length := by omega
      rw [he, List.take_length] at hinv
      exact ⟨hnonneg, hinv⟩
  · refine ⟨rfl, hseed, hnonnegative, ?_⟩
    intro row hr
    change row ∈ seed.val.take (0 + 1) at hr
    rw [List.take_succ_eq_append_getElem hseed, List.take_zero, List.nil_append, List.mem_singleton] at hr
    subst row
    exact hfirst _ (List.getElem?_eq_getElem hseed)


private def candidateOrdinal (index : KeyIndex) (candidates : alloc.vec.Vec Usize) (key : I32) :
    Option Usize :=
  (keyOrdinal index key).bind fun ord => if liveOrdinal candidates ord then some ord else none

private def ordinalCode : Option Usize → Nat
  | none => 0
  | some i => i.val + 1

private def membershipCode (index : KeyIndex) (candidates : alloc.vec.Vec Usize)
    (seed : List (I32 × I32)) (key : I32) : Nat :=
  if key ∈ seed.map Prod.fst then ordinalCode (candidateOrdinal index candidates key) else 0

private def MembershipTable (index : KeyIndex) (candidates : alloc.vec.Vec Usize)
    (seed : List (I32 × I32)) (table : alloc.vec.Vec Usize) : Prop :=
  ∀ key : I32, 0 ≤ key.val → (IScalar.hcast .Usize key).val < table.val.length →
    Option.map (UScalar.val (ty := .Usize)) table.val[(IScalar.hcast .Usize key).val]? =
      some (membershipCode index candidates seed key)

private theorem candidate_ordinal_key (index : KeyIndex) (candidates : alloc.vec.Vec Usize)
    (key : I32) (ord : Usize) (h : candidateOrdinal index candidates key = some ord) :
    keyOrdinal index key = some ord := by
  unfold candidateOrdinal at h
  cases hk : keyOrdinal index key with
  | none => simp [hk] at h
  | some i =>
    rw [hk] at h
    change (if liveOrdinal candidates i then some i else none) = some ord at h
    split at h
    · cases h
      rfl
    · cases h

private theorem membership_step (index : KeyIndex) (candidates : alloc.vec.Vec Usize)
    (prior : List (I32 × I32)) (key id k : I32) :
    membershipCode index candidates (prior ++ [(key, id)]) k =
      if key = k then ordinalCode (candidateOrdinal index candidates k)
      else membershipCode index candidates prior k := by
  unfold membershipCode
  simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
  by_cases he : key = k
  · simp [he]
  · have hn : k ≠ key := Ne.symm he
    simp only [he, hn, or_false, if_false]

private theorem membership_empty (index : KeyIndex) (candidates table : alloc.vec.Vec Usize)
    (n : Usize) (h : table.val = List.replicate n.val 0#usize) :
    MembershipTable index candidates [] table := by
  intro key _ hb
  rw [h, List.length_replicate] at hb
  rw [h]
  rw [List.getElem?_replicate, if_pos hb]
  rfl

/-- The direct-address membership table records the surviving seed ordinals
at the positions used by the dense cast scan. -/
theorem cast_membership_spec (index : KeyIndex) (candidates table : alloc.vec.Vec Usize)
    (seed : alloc.vec.Vec (I32 × I32)) (hidx : IndexFor seed.val index)
    (hcandidates : candidates.val.length = index.keys.val.length)
    (hfit : ∀ row ∈ seed.val, 0 ≤ row.1.val ∧
      (IScalar.hcast .Usize row.1).val < table.val.length)
    (hinit : MembershipTable index candidates [] table) :
    scan_cast_loop1 ⟨0#usize, alloc.vec.Vec.len seed⟩ index candidates seed table
      ⦃ table' => table'.val.length = table.val.length ∧ MembershipTable index candidates seed.val table' ⦄ := by
  obtain ⟨hvalid, _, hnodup, hkeys⟩ := hidx
  unfold scan_cast_loop1
  apply loop.spec_decr_nat
    (measure := fun (it, _) => it.end.val - it.start.val)
    (inv := fun (it, mem) => it.end.val = seed.val.length ∧ it.start.val ≤ it.end.val ∧
      mem.val.length = table.val.length ∧ MembershipTable index candidates (seed.val.take it.start.val) mem)
  · rintro ⟨it, mem⟩ ⟨hend, hstart, hlen, hmem⟩
    unfold scan_cast_loop1.body
    by_cases hlt : it.start.val < it.end.val
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
      rintro ⟨opt, next⟩ h
      change opt = some it.start ∧ next.start.val = it.start.val + 1 ∧ next.end = it.end at h
      rcases h with ⟨hopt, hnext, he⟩
      simp only [hopt, alloc.vec.Vec.index_slice_index]
      have hi : it.start.val < seed.val.length := hend ▸ hlt
      apply spec_bind (alloc.vec.Vec.index_usize_spec seed it.start hi)
      rintro ⟨key, id⟩ hrow
      have hr : (key, id) ∈ seed.val := hrow ▸ List.getElem_mem _
      have hkey : key ∈ index.keys.val := (hkeys key).mpr ⟨(key, id), hr, rfl⟩
      have hstep : seed.val.take next.start.val = seed.val.take it.start.val ++ [(key, id)] := by
        rw [hnext, List.take_succ_eq_append_getElem hi, ← hrow]
      have hnextLen : next.end.val = seed.val.length := he ▸ hend
      have hnextLe : next.start.val ≤ next.end.val := by rw [he, hnext]; omega
      have hdec : next.end.val - next.start.val < it.end.val - it.start.val := by rw [he, hnext]; omega
      have hskip (h : candidateOrdinal index candidates key = none) :
          MembershipTable index candidates (seed.val.take next.start.val) mem := by
        intro k hk hb
        rw [hstep, membership_step]
        have hp := hmem k hk hb
        by_cases eq : key = k
        · subst k
          rw [if_pos rfl]
          simpa only [membershipCode, h, ordinalCode, ite_self] using hp
        · rwa [if_neg eq]
      apply spec_bind (lookup_full index key hvalid hnodup)
      intro o hout
      cases o with
      | none =>
        unfold keyOrdinal at hout
        simp [hkey] at hout
      | some ord =>
        have hkeyAt := hout.2 ord rfl
        have hb := (List.getElem?_eq_some_iff.mp hkeyAt).choose
        have hc : ord.val < candidates.val.length := by rw [hcandidates]; exact hb
        apply spec_bind (alloc.vec.Vec.index_usize_spec candidates ord hc)
        intro count hcount
        have hlive : liveOrdinal candidates ord ↔ count ≠ 0#usize := by
          unfold liveOrdinal
          simp [List.getElem?_eq_getElem hc, hcount]
        simp only [bne_iff_ne]
        split
        · next hc' =>
          obtain ⟨hk0, hkpos⟩ := hfit (key, id) hr
          change 0 ≤ key.val at hk0
          have hkpos' : (IScalar.hcast .Usize key).val < mem.val.length := by simpa only [hlen] using hkpos
          have hcap : ord.val + (1#usize).val ≤ UScalar.max .Usize := by
            have hmax := index.keys.property
            rw [UScalar.max_USize_eq]
            change ord.val + 1 ≤ Usize.max
            omega
          apply spec_bind (UScalar.add_spec hcap)
          intro code hcode
          simp only [lift, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index]
          apply spec_bind (alloc.vec.Vec.index_mut_usize_spec mem _ hkpos')
          rintro ⟨old, back⟩ hback
          change old = _ ∧ back = _ at hback
          apply (spec_ok _).mpr
          rw [hback.2]
          refine ⟨⟨hnextLen, hnextLe, by simp [hlen], ?_⟩, hdec⟩
          intro k hk bound
          change (IScalar.hcast .Usize k).val <
            (mem.val.set (IScalar.hcast .Usize key).val code).length at bound
          rw [List.length_set] at bound
          change ((mem.val.set (IScalar.hcast .Usize key).val code)[(IScalar.hcast .Usize k).val]?).map
            (UScalar.val (ty := .Usize)) = _
          rw [hstep, membership_step]
          by_cases eq : key = k
          · subst k
            rw [if_pos rfl, List.getElem?_set, if_pos rfl, if_pos hkpos']
            simpa [candidateOrdinal, ← hout.1, hlive.mpr hc', ordinalCode] using congrArg some hcode
          · have hn : (IScalar.hcast .Usize key).val ≠ (IScalar.hcast .Usize k).val := by
              intro hh
              rw [densePos_eq key hk0, densePos_eq k hk] at hh
              apply eq
              apply IScalar.eq_of_val_eq
              omega
            rw [if_neg eq, List.getElem?_set_ne hn]
            exact hmem k hk bound
        · next hc' =>
          have hm : candidateOrdinal index candidates key = none := by
            simp [candidateOrdinal, ← hout.1, hlive, hc']
          exact (spec_ok _).mpr ⟨⟨hnextLen, hnextLe, hlen, hskip hm⟩, hdec⟩
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
      rintro ⟨opt, next⟩ h
      change opt = none ∧ next = it at h
      simp only [h.1]
      apply (spec_ok _).mpr
      have he : it.start.val = seed.val.length := by omega
      rw [he, List.take_length] at hmem
      exact ⟨hlen, hmem⟩
  · exact ⟨rfl, Nat.zero_le _, rfl, hinit⟩


private abbrev compactInput := optimized.compact.q46.CompactDb.Insts.JoblightOptimizedQ46Q46Input

private theorem castMatch_candidate (index : KeyIndex) (candidates : alloc.vec.Vec Usize)
    (row : optimized.compact.q46.CastInfo) :
    castMatch index candidates row =
      (candidateOrdinal index candidates row.movie_id).map (fun ord => (ord, row.id)) := by
  unfold castMatch candidateOrdinal
  cases h : keyOrdinal index row.movie_id with
  | none => rfl
  | some ord =>
    change (if liveOrdinal candidates ord then some (ord, row.id) else none) =
      (if liveOrdinal candidates ord then some ord else none).map _
    split <;> rfl

private theorem candidate_of_absent_key (index : KeyIndex) (candidates : alloc.vec.Vec Usize)
    (key : I32) (h : key ∉ index.keys.val) :
    candidateOrdinal index candidates key = none := by
  unfold candidateOrdinal keyOrdinal
  rw [if_neg h]
  rfl

private theorem candidate_bound (index : KeyIndex) (candidates : alloc.vec.Vec Usize)
    (key : I32) (ord : Usize) (h : candidateOrdinal index candidates key = some ord) :
    ord.val < index.keys.val.length := by
  have he := candidate_ordinal_key index candidates key ord h
  unfold keyOrdinal at he
  split at he
  · next hm =>
    have ho := congrArg (UScalar.val (ty := .Usize)) (Option.some.inj he)
    rw [UScalar.ofNatCore_val_eq] at ho
    rw [← ho]
    exact List.idxOf_lt_length_iff.mpr hm
  · cases he

private theorem membershipCode_full (index : KeyIndex) (candidates : alloc.vec.Vec Usize)
    (seed : List (I32 × I32)) (hidx : IndexFor seed index) (key : I32) :
    membershipCode index candidates seed key = ordinalCode (candidateOrdinal index candidates key) := by
  unfold membershipCode
  split
  · rfl
  · next h =>
    have hn : key ∉ index.keys.val := by
      intro hk
      obtain ⟨row, hr, he⟩ := (hidx.2.2.2 key).mp hk
      exact h (List.mem_map.mpr ⟨row, hr, he⟩)
    rw [candidate_of_absent_key index candidates key hn]
    rfl

/-- The dense scan uses the membership table to retain the same cast rows as
lookup in the seed index and the candidate counts. -/
theorem scan_cast_dense_loop_spec (db : optimized.compact.q46.CompactDb) (index : KeyIndex)
    (candidates table counts : alloc.vec.Vec Usize) (seed : List (I32 × I32))
    (hidx : IndexFor seed index)
    (hc : RowCounts index.keys.val.length [] counts)
    (htable : MembershipTable index candidates seed table)
    (hfit : ∀ key ∈ index.keys.val, 0 ≤ key.val ∧
      (IScalar.hcast .Usize key).val < table.val.length) :
    scan_cast_loop2 compactInput ⟨0#usize, alloc.vec.Vec.len db.cast_infos⟩ db
      (alloc.vec.Vec.new (Usize × I32)) counts table ⦃ rows counts' =>
      RowCounts index.keys.val.length rows.val counts' ∧
      rows.val = db.cast_infos.val.filterMap (castMatch index candidates) ⦄ := by
  unfold scan_cast_loop2
  apply loop.spec_decr_nat
    (measure := fun (it, _, _) => it.end.val - it.start.val)
    (inv := fun (it, rows, counts) => it.end.val = db.cast_infos.val.length ∧
      it.start.val ≤ it.end.val ∧ RowCounts index.keys.val.length rows.val counts ∧
      rows.val = (db.cast_infos.val.take it.start.val).filterMap (castMatch index candidates))
  · rintro ⟨it, rows, cs⟩ ⟨hend, hstart, hcounts, hrows⟩
    unfold scan_cast_loop2.body
    by_cases hlt : it.start.val < it.end.val
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
      rintro ⟨opt, next⟩ h
      change opt = some it.start ∧ next.start.val = it.start.val + 1 ∧ next.end = it.end at h
      rcases h with ⟨hopt, hnext, hnextEnd⟩
      simp only [hopt, optimized.compact.q46.CompactDb.Insts.JoblightOptimizedQ46Q46Input.cast_row,
        Aeneas.Std.bind_assoc_eq, bind_tc_ok, alloc.vec.Vec.index_slice_index]
      have hrow : it.start.val < db.cast_infos.val.length := hend ▸ hlt
      apply spec_bind (alloc.vec.Vec.index_usize_spec db.cast_infos it.start hrow)
      intro row hr
      have hstep : db.cast_infos.val.take next.start.val =
          db.cast_infos.val.take it.start.val ++ [row] := by
        rw [hnext, List.take_succ_eq_append_getElem hrow, ← hr]
      have hstay (h : castMatch index candidates row = none) :
          rows.val = (db.cast_infos.val.take next.start.val).filterMap (castMatch index candidates) := by
        rw [hstep, List.filterMap_append, List.filterMap_cons_none h, List.filterMap_nil, List.append_nil]
        exact hrows
      have hnextLen : next.end.val = db.cast_infos.val.length := hnextEnd ▸ hend
      have hnextLe : next.start.val ≤ next.end.val := by rw [hnextEnd, hnext]; omega
      have hdecr : next.end.val - next.start.val < it.end.val - it.start.val := by
        rw [hnextEnd, hnext]
        omega
      have hskip (h : candidateOrdinal index candidates row.movie_id = none) :
          rows.val = (db.cast_infos.val.take next.start.val).filterMap (castMatch index candidates) := by
        apply hstay
        rw [castMatch_candidate, h]
        rfl
      change WP.spec
        (if row.movie_id ≥ 0#i32 then do
          let pos ← lift (IScalar.hcast .Usize row.movie_id)
          if pos < alloc.vec.Vec.len table then
            let code ← alloc.vec.Vec.index_usize table pos
            if code != 0#usize then
              let ordinal ← code - 1#usize
              let rows' ← alloc.vec.Vec.push rows (ordinal, row.id)
              let old ← alloc.vec.Vec.index_usize cs ordinal
              let count ← old + 1#usize
              let (_, setCount) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) cs ordinal
              ok (cont (next, rows', setCount count))
            else ok (cont (next, rows, cs))
          else ok (cont (next, rows, cs))
        else ok (cont (next, rows, cs))) _
      split
      · next hn =>
        have hnn : 0 ≤ row.movie_id.val := hn
        simp only [lift, bind_tc_ok]
        split
        · next hb =>
          have ht : (IScalar.hcast .Usize row.movie_id).val < table.val.length := hb
          apply spec_bind (alloc.vec.Vec.index_usize_spec table (IScalar.hcast .Usize row.movie_id) ht)
          intro code hcode
          have hcl := htable row.movie_id hnn ht
          rw [List.getElem?_eq_getElem ht, ← hcode, membershipCode_full index candidates seed hidx] at hcl
          have hcv : code.val = ordinalCode (candidateOrdinal index candidates row.movie_id) :=
            Option.some.inj hcl
          simp only [bne_iff_ne]
          split
          · next hcode0 =>
            cases hs : candidateOrdinal index candidates row.movie_id with
            | none =>
              have h0 : code.val = (0#usize).val := by rw [hcv, hs]; rfl
              exact (hcode0 (UScalar.eq_of_val_eq h0)).elim
            | some i =>
              have hv : code.val = i.val + 1 := by rw [hcv, hs]; rfl
              have hsub : (1#usize).val ≤ code.val := by change 1 ≤ code.val; omega
              apply spec_bind (UScalar.sub_spec hsub)
              intro ord ho
              have he : ord = i := UScalar.eq_of_val_eq (by
                have hd := ho.1
                change ord.val = code.val - 1 at hd
                omega)
              have hbd : ord.val < index.keys.val.length := he ▸ candidate_bound index candidates row.movie_id i hs
              have hmatch : castMatch index candidates row = some (ord, row.id) := by
                rw [castMatch_candidate, hs, he]
                rfl
              have hcap : rows.val.length < Usize.max := by
                have ha : rows.val.length ≤ it.start.val := by
                  rw [hrows]
                  exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)
                have := db.cast_infos.property
                omega
              apply spec_bind (alloc.vec.Vec.push_spec rows (ord, row.id) hcap)
              intro rows' hr'
              rw [← bump_bind cs ord (fun cs' => ok (cont (next, rows', cs')))]
              apply spec_bind (bump_spec _ _ cs ord row.id hcounts hbd hcap)
              intro cs' hh
              apply (spec_ok _).mpr
              refine ⟨⟨hnextLen, hnextLe, hr' ▸ hh, ?_⟩, hdecr⟩
              rw [hr', hstep, List.filterMap_append, List.filterMap_cons_some hmatch, List.filterMap_nil, hrows]
          · next hz =>
            have he : code = 0#usize := by by_contra h; exact hz h
            have hs : candidateOrdinal index candidates row.movie_id = none := by
              cases hs : candidateOrdinal index candidates row.movie_id with
              | none => rfl
              | some i =>
                rw [he, hs] at hcv
                change 0 = i.val + 1 at hcv
                omega
            exact (spec_ok _).mpr ⟨⟨hnextLen, hnextLe, hcounts, hskip hs⟩, hdecr⟩
        · next hb =>
          have hx : row.movie_id ∉ index.keys.val := fun hm => hb (hfit _ hm).2
          exact (spec_ok _).mpr ⟨⟨hnextLen, hnextLe, hcounts,
            hskip (candidate_of_absent_key index candidates _ hx)⟩, hdecr⟩
      · next hn =>
        have hx : row.movie_id ∉ index.keys.val := fun hm => hn (hfit _ hm).1
        exact (spec_ok _).mpr ⟨⟨hnextLen, hnextLe, hcounts,
          hskip (candidate_of_absent_key index candidates _ hx)⟩, hdecr⟩
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
      rintro ⟨opt, next⟩ h
      change opt = none ∧ next = it at h
      simp only [h.1]
      apply (spec_ok _).mpr
      have he : it.start.val = db.cast_infos.val.length := by omega
      rw [he, List.take_length] at hrows
      exact ⟨hcounts, hrows⟩
  · exact ⟨rfl, Nat.zero_le _, hc, rfl⟩


/-- With a nonempty seed, both cast scan paths have the same list and count
specification. The planner invokes the scan only after finding seed keys. -/
theorem scan_cast_spec (db : optimized.compact.q46.CompactDb) (index : KeyIndex)
    (candidates : alloc.vec.Vec Usize) (seed : alloc.vec.Vec (I32 × I32))
    (hidx : IndexFor seed.val index) (hseed : 0 < seed.val.length)
    (hcandidates : candidates.val.length = index.keys.val.length) :
    scan_cast compactInput db index candidates seed ⦃ rows counts =>
      RowCounts index.keys.val.length rows.val counts ∧
      rows.val = db.cast_infos.val.filterMap (castMatch index candidates) ⦄ := by
  cases hdense : index.dense
  · exact scan_cast_sparse_spec db index candidates seed hcandidates hidx.1 hidx.2.2.1 hdense
  · obtain ⟨hkeys, _⟩ : DenseIndex index := by
      have h := hidx.1
      simpa only [ValidIndex, hdense, if_true] using h
    have hrow (row : I32 × I32) (hr : row ∈ seed.val) : 0 ≤ row.1.val :=
      (hkeys row.1 ((hidx.2.2.2 _).mpr ⟨row, hr, rfl⟩)).1
    unfold scan_cast KeyIndex.len KeyIndex.is_dense
    simp only [hdense, bind_tc_ok, if_true, alloc.vec.Vec.index_slice_index]
    apply spec_bind (filled_spec (alloc.vec.Vec.len index.keys) 0#usize)
    intro counts hcounts
    have hseed' : alloc.vec.Vec.len seed > 0#usize := hseed
    rw [if_pos hseed']
    apply spec_bind (alloc.vec.Vec.index_usize_spec seed 0#usize hseed)
    rintro ⟨largest, id⟩ hl
    have hfst : largest = seed.val[0].1 := congrArg Prod.fst hl
    have hn : 0 ≤ largest.val := by
      rw [hfst]
      exact hrow _ (List.getElem_mem hseed)
    apply spec_bind (cast_largest_spec seed largest hseed hn (by
      intro row hr
      rw [List.getElem?_eq_getElem hseed] at hr
      have he := Option.some.inj hr
      rw [← he, hfst]
      exact le_rfl))
    intro maxKey hmax
    obtain ⟨hm0, hmax⟩ := hmax
    simp only [lift, bind_tc_ok]
    have hcast := densePos_eq maxKey hm0
    have hcap : (IScalar.hcast .Usize maxKey).val + (1#usize).val ≤ UScalar.max .Usize := by
      rw [hcast]
      scalar_tac
    apply spec_bind (UScalar.add_spec hcap)
    intro size hsize
    change size.val = (IScalar.hcast .Usize maxKey).val + 1 at hsize
    apply spec_bind (filled_spec size 0#usize)
    intro mem hmem
    have hfit : ∀ row ∈ seed.val, 0 ≤ row.1.val ∧ (IScalar.hcast .Usize row.1).val < mem.val.length := by
      intro row hr
      have h0 := hrow row hr
      have hb := hmax row hr
      refine ⟨h0, ?_⟩
      rw [hmem, List.length_replicate, hsize, hcast, densePos_eq row.1 h0]
      omega
    apply spec_bind (cast_membership_spec index candidates mem seed hidx hcandidates hfit
      (membership_empty index candidates mem size hmem))
    intro table ht
    obtain ⟨htlen, htable⟩ := ht
    simp only [optimized.compact.q46.CompactDb.Insts.JoblightOptimizedQ46Q46Input.cast_len, bind_tc_ok]
    apply scan_cast_dense_loop_spec db index candidates table counts seed.val hidx
      (RowCounts.empty _ _ hcounts) htable
    intro key hk
    obtain ⟨row, hr, he⟩ := (hidx.2.2.2 key).mp hk
    rw [htlen, ← he]
    exact hfit row hr

end JoblightCompactRowQ46_optimized
