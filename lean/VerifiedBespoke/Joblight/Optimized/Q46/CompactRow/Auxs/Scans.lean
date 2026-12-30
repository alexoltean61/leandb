import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Lookup
import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Matched

open Aeneas Aeneas.Std WP Result ControlFlow
open joblight_optimized_compact_q46 optimized.compact.q46 optimized.q46 optimized.index

namespace JoblightCompactRowQ46_optimized

private abbrev input := CompactDb.Insts.JoblightOptimizedQ46Q46Input

def titleMatch (index : KeyIndex) (lo hi : I32) (row : Title) : Option (Usize × I32) :=
  if lo < row.production_year ∧ row.production_year < hi then
    (keyOrdinal index row.id).map (fun i => (i, row.id))
  else none

private def ScanPrefix (index : KeyIndex) (xs : List α)
    (select : α → Option (Usize × I32)) (i : Nat) (m : MatchedRows) : Prop :=
  MatchedAt index.keys.val.length m ∧ m.rows.val = (xs.take i).filterMap select

theorem lookup_full (index : KeyIndex) (key : I32)
    (hvalid : ValidIndex index) (hnodup : index.keys.val.Nodup) :
    index.lookup key ⦃ out => out = keyOrdinal index key ∧
      ∀ i, out = some i → index.keys.val[i.val]? = some key ⦄ := by
  have he := lookup_ordinal_spec index key hvalid hnodup
  have hk := lookup_spec index key hvalid
  cases h : index.lookup key with
  | fail _ => simp [h, spec_fail] at he
  | div => simp [h, spec_div] at he
  | ok out =>
    rw [h] at he hk
    apply (spec_ok _).mpr
    refine ⟨(spec_ok _).mp he, ?_⟩
    intro i hi
    rw [hi] at hk
    exact (spec_ok _).mp hk

private theorem scan_skip (index : KeyIndex) (xs : List α) (f : α → Option (Usize × I32))
    (m : MatchedRows) (i : Nat) (hi : i < xs.length) (hs : ScanPrefix index xs f i m)
    (hnone : f xs[i] = none) :
    ScanPrefix index xs f (i + 1) m := by
  refine ⟨hs.1, ?_⟩
  rw [List.take_succ_eq_append_getElem hi, List.filterMap_append,
    List.filterMap_cons_none hnone, List.filterMap_nil, List.append_nil]
  exact hs.2

private theorem scan_keep (index : KeyIndex) (xs : List α) (f : α → Option (Usize × I32))
    (m : MatchedRows) (i : Nat) (hi : i < xs.length) (hs : ScanPrefix index xs f i m)
    (ord : Usize) (payload : I32) (hord : ord.val < index.keys.val.length)
    (hsome : f xs[i] = some (ord, payload)) (hcap : xs.length ≤ Usize.max) :
    m.push ord payload ⦃ m' => ScanPrefix index xs f (i + 1) m' ⦄ := by
  have hlen : m.rows.val.length ≤ i := by
    rw [hs.2]
    exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)
  apply spec_mono (matched_push_spec m _ ord payload hs.1 hord (by omega))
  rintro m' ⟨hnew, hrows⟩
  refine ⟨hnew, ?_⟩
  rw [List.take_succ_eq_append_getElem hi, List.filterMap_append, List.filterMap_cons_some hsome]
  simpa only [List.filterMap_nil, hs.2] using hrows

/-- The title scan preserves exactly the qualifying titles whose movie key
occurs in the seed index, with their original multiplicities. -/
theorem scan_title_spec (db : CompactDb) (index : KeyIndex) (lo hi : I32)
    (hvalid : ValidIndex index) (hnodup : index.keys.val.Nodup) :
    scan_title lo hi input db index ⦃ m =>
      MatchedAt index.keys.val.length m ∧ m.rows.val = db.titles.val.filterMap (titleMatch index lo hi) ⦄ := by
  unfold scan_title KeyIndex.len
  simp only [CompactDb.Insts.JoblightOptimizedQ46Q46Input.title_len, bind_tc_ok]
  apply spec_bind (matched_new_spec (alloc.vec.Vec.len index.keys))
  rintro init ⟨hinit, hEmpty⟩
  unfold scan_title_loop
  apply loop.spec_decr_nat
    (measure := fun (it, _) => it.end.val - it.start.val)
    (inv := fun (it, m) => it.end.val = db.titles.val.length ∧ it.start.val ≤ it.end.val ∧
      ScanPrefix index db.titles.val (titleMatch index lo hi) it.start.val m)
  · rintro ⟨it, m⟩ ⟨hend, hstart, hs⟩
    unfold scan_title_loop.body
    by_cases hlt : it.start.val < it.end.val
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
      rintro ⟨opt, next⟩ h
      change opt = some it.start ∧ next.start.val = it.start.val + 1 ∧ next.end = it.end at h
      rcases h with ⟨hopt, hnext, hnextEnd⟩
      simp only [hopt, CompactDb.Insts.JoblightOptimizedQ46Q46Input.title_row,
        Aeneas.Std.bind_assoc_eq, bind_tc_ok, alloc.vec.Vec.index_slice_index]
      have hrow : it.start.val < db.titles.val.length := hend ▸ hlt
      apply spec_bind (alloc.vec.Vec.index_usize_spec db.titles it.start hrow)
      intro row hr
      have hstay (h : titleMatch index lo hi row = none) :
          ScanPrefix index db.titles.val (titleMatch index lo hi) (it.start.val + 1) m := by
        have he : titleMatch index lo hi db.titles.val[it.start.val] = none := hr ▸ h
        exact scan_skip index _ _ m _ hrow hs he
      have hcont (m' : MatchedRows)
          (hm' : ScanPrefix index db.titles.val (titleMatch index lo hi) (it.start.val + 1) m') :
          next.end.val = db.titles.val.length ∧ next.start.val ≤ next.end.val ∧
          ScanPrefix index db.titles.val (titleMatch index lo hi) next.start.val m' := by
        exact ⟨hnextEnd ▸ hend, by rw [hnextEnd, hnext]; omega, hnext ▸ hm'⟩
      have hdecr : next.end.val - next.start.val < it.end.val - it.start.val := by
        rw [hnextEnd, hnext]
        omega
      change WP.spec
        (if lo < row.production_year then
          if row.production_year < hi then do
            let ordinal ← index.lookup row.id
            match ordinal with
            | none => ok (cont (next, m))
            | some i =>
              let m' ← m.push i row.id
              ok (cont (next, m'))
          else ok (cont (next, m))
        else ok (cont (next, m))) _
      split
      · next hlo =>
        split
        · next hhi =>
          apply spec_bind (lookup_full index row.id hvalid hnodup)
          intro ord hout
          cases ord with
          | none =>
            apply (spec_ok _).mpr
            exact ⟨hcont m (hstay (by simp [titleMatch, hlo, hhi, ← hout.1])), hdecr⟩
          | some i =>
            have hi' := (List.getElem?_eq_some_iff.mp (hout.2 i rfl)).choose
            have he : titleMatch index lo hi db.titles.val[it.start.val] = some (i, row.id) := by
              rw [← hr]
              simp [titleMatch, hlo, hhi, ← hout.1]
            apply spec_bind (scan_keep index _ _ m _ hrow hs i row.id hi' he db.titles.property)
            intro m' hm'
            exact (spec_ok _).mpr ⟨hcont m' hm', hdecr⟩
        · next hhi =>
          exact (spec_ok _).mpr ⟨hcont m (hstay (by simp [titleMatch, hhi])), hdecr⟩
      · next hlo =>
        exact (spec_ok _).mpr ⟨hcont m (hstay (by simp [titleMatch, hlo])), hdecr⟩
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
      rintro ⟨opt, next⟩ h
      change opt = none ∧ next = it at h
      simp only [h.1]
      apply (spec_ok _).mpr
      have he : it.start.val = db.titles.val.length := by omega
      rw [he] at hs
      exact ⟨hs.1, by simpa only [List.take_length] using hs.2⟩
  · exact ⟨rfl, Nat.zero_le _, hinit, hEmpty⟩


def liveOrdinal (counts : alloc.vec.Vec Usize) (ord : Usize) : Prop :=
  counts.val[ord.val]?.getD 0#usize ≠ 0#usize

instance (counts : alloc.vec.Vec Usize) (ord : Usize) : Decidable (liveOrdinal counts ord) := by
  unfold liveOrdinal
  infer_instance

def infoMatch (index : KeyIndex) (titles : alloc.vec.Vec Usize) (kind : I32)
    (row : MovieInfo) : Option (Usize × I32) :=
  if row.info_type_id = kind then
    (keyOrdinal index row.movie_id).bind fun i =>
      if liveOrdinal titles i then some (i, row.id) else none
  else none

/-- The movie-info scan selects rows of the required type for seed keys
that have at least one qualifying title. -/
theorem scan_movie_info_spec (db : CompactDb) (index : KeyIndex)
    (titles : alloc.vec.Vec Usize) (kind : I32) (hlen : titles.val.length = index.keys.val.length)
    (hvalid : ValidIndex index) (hnodup : index.keys.val.Nodup) :
    scan_movie_info kind input db index titles ⦃ m =>
      MatchedAt index.keys.val.length m ∧ m.rows.val = db.movie_infos.val.filterMap (infoMatch index titles kind) ⦄ := by
  unfold scan_movie_info KeyIndex.len
  simp only [CompactDb.Insts.JoblightOptimizedQ46Q46Input.movie_info_len, bind_tc_ok]
  apply spec_bind (matched_new_spec (alloc.vec.Vec.len index.keys))
  rintro init ⟨hinit, hEmpty⟩
  unfold scan_movie_info_loop
  apply loop.spec_decr_nat
    (measure := fun (it, _) => it.end.val - it.start.val)
    (inv := fun (it, m) => it.end.val = db.movie_infos.val.length ∧ it.start.val ≤ it.end.val ∧
      ScanPrefix index db.movie_infos.val (infoMatch index titles kind) it.start.val m)
  · rintro ⟨it, m⟩ ⟨hend, hstart, hs⟩
    unfold scan_movie_info_loop.body
    by_cases hlt : it.start.val < it.end.val
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
      rintro ⟨opt, next⟩ h
      change opt = some it.start ∧ next.start.val = it.start.val + 1 ∧ next.end = it.end at h
      rcases h with ⟨hopt, hnext, hnextEnd⟩
      simp only [hopt, CompactDb.Insts.JoblightOptimizedQ46Q46Input.movie_info_row,
        Aeneas.Std.bind_assoc_eq, bind_tc_ok, alloc.vec.Vec.index_slice_index]
      have hrow : it.start.val < db.movie_infos.val.length := hend ▸ hlt
      apply spec_bind (alloc.vec.Vec.index_usize_spec db.movie_infos it.start hrow)
      intro row hr
      have hstay (h : infoMatch index titles kind row = none) :
          ScanPrefix index db.movie_infos.val (infoMatch index titles kind) (it.start.val + 1) m :=
        scan_skip index _ _ m _ hrow hs (hr ▸ h)
      have hcont (m' : MatchedRows)
          (hm' : ScanPrefix index db.movie_infos.val (infoMatch index titles kind) (it.start.val + 1) m') :
          next.end.val = db.movie_infos.val.length ∧ next.start.val ≤ next.end.val ∧
          ScanPrefix index db.movie_infos.val (infoMatch index titles kind) next.start.val m' := by
        exact ⟨hnextEnd ▸ hend, by rw [hnextEnd, hnext]; omega, hnext ▸ hm'⟩
      have hdecr : next.end.val - next.start.val < it.end.val - it.start.val := by
        rw [hnextEnd, hnext]
        omega
      change WP.spec
        (if row.info_type_id = kind then do
          let ordinal ← index.lookup row.movie_id
          match ordinal with
          | none => ok (cont (next, m))
          | some i =>
            let count ← alloc.vec.Vec.index_usize titles i
            if count != 0#usize then
              let m' ← m.push i row.id
              ok (cont (next, m'))
            else ok (cont (next, m))
        else ok (cont (next, m))) _
      split
      · next hkind =>
        apply spec_bind (lookup_full index row.movie_id hvalid hnodup)
        intro ord hout
        cases ord with
        | none =>
          apply (spec_ok _).mpr
          exact ⟨hcont m (hstay (by simp [infoMatch, hkind, ← hout.1])), hdecr⟩
        | some i =>
          have hi := (List.getElem?_eq_some_iff.mp (hout.2 i rfl)).choose
          have ht : i.val < titles.val.length := by simpa only [hlen] using hi
          apply spec_bind (alloc.vec.Vec.index_usize_spec titles i ht)
          intro count hcount
          have hlive : liveOrdinal titles i ↔ count ≠ 0#usize := by
            unfold liveOrdinal
            simp [List.getElem?_eq_getElem ht, hcount]
          simp only [bne_iff_ne]
          split
          · next hc =>
            have he : infoMatch index titles kind db.movie_infos.val[it.start.val] = some (i, row.id) := by
              rw [← hr]
              simp [infoMatch, hkind, ← hout.1, hlive.mpr hc]
            apply spec_bind (scan_keep index _ _ m _ hrow hs i row.id hi he db.movie_infos.property)
            intro m' hm'
            exact (spec_ok _).mpr ⟨hcont m' hm', hdecr⟩
          · next hc =>
            exact (spec_ok _).mpr ⟨hcont m (hstay (by simp [infoMatch, hkind, ← hout.1, hlive, hc])), hdecr⟩
      · next hkind =>
        exact (spec_ok _).mpr ⟨hcont m (hstay (by simp [infoMatch, hkind])), hdecr⟩
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
      rintro ⟨opt, next⟩ h
      change opt = none ∧ next = it at h
      simp only [h.1]
      apply (spec_ok _).mpr
      have he : it.start.val = db.movie_infos.val.length := by omega
      rw [he] at hs
      exact ⟨hs.1, by simpa only [List.take_length] using hs.2⟩
  · exact ⟨rfl, Nat.zero_le _, hinit, hEmpty⟩


def castMatch (index : KeyIndex) (candidates : alloc.vec.Vec Usize)
    (row : CastInfo) : Option (Usize × I32) :=
  (keyOrdinal index row.movie_id).bind fun i =>
    if liveOrdinal candidates i then some (i, row.id) else none

/-- The sparse cast scan retains all cast rows for surviving seed keys. -/
theorem scan_cast_sparse_spec (db : CompactDb) (index : KeyIndex)
    (candidates : alloc.vec.Vec Usize) (seed : alloc.vec.Vec (I32 × I32))
    (hlen : candidates.val.length = index.keys.val.length)
    (hvalid : ValidIndex index) (hnodup : index.keys.val.Nodup) (hsparse : index.dense = false) :
    scan_cast input db index candidates seed ⦃ rows counts =>
      RowCounts index.keys.val.length rows.val counts ∧
      rows.val = db.cast_infos.val.filterMap (castMatch index candidates) ⦄ := by
  unfold scan_cast KeyIndex.len KeyIndex.is_dense
  simp only [hsparse, CompactDb.Insts.JoblightOptimizedQ46Q46Input.cast_len, bind_tc_ok, Bool.false_eq_true,
    if_false]
  apply spec_bind (filled_spec (alloc.vec.Vec.len index.keys) 0#usize)
  intro init hinit
  unfold scan_cast_loop5
  apply loop.spec_decr_nat
    (measure := fun (it, _, _) => it.end.val - it.start.val)
    (inv := fun (it, rows, counts) => it.end.val = db.cast_infos.val.length ∧
      it.start.val ≤ it.end.val ∧ RowCounts index.keys.val.length rows.val counts ∧
      rows.val = (db.cast_infos.val.take it.start.val).filterMap (castMatch index candidates))
  · rintro ⟨it, rows, counts⟩ ⟨hend, hstart, hcounts, hrows⟩
    unfold scan_cast_loop5.body
    by_cases hlt : it.start.val < it.end.val
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
      rintro ⟨opt, next⟩ h
      change opt = some it.start ∧ next.start.val = it.start.val + 1 ∧ next.end = it.end at h
      rcases h with ⟨hopt, hnext, hnextEnd⟩
      simp only [hopt, CompactDb.Insts.JoblightOptimizedQ46Q46Input.cast_row,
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
      apply spec_bind (lookup_full index row.movie_id hvalid hnodup)
      intro ordinal ho
      cases ordinal with
      | none =>
        exact (spec_ok _).mpr ⟨⟨hnextLen, hnextLe, hcounts, hstay (by simp [castMatch, ← ho.1])⟩, hdecr⟩
      | some ord =>
        have hb := (List.getElem?_eq_some_iff.mp (ho.2 ord rfl)).choose
        have hc : ord.val < candidates.val.length := by simpa only [hlen] using hb
        apply spec_bind (alloc.vec.Vec.index_usize_spec candidates ord hc)
        intro count hcount
        have hlive : liveOrdinal candidates ord ↔ count ≠ 0#usize := by
          unfold liveOrdinal
          simp [List.getElem?_eq_getElem hc, hcount]
        simp only [bne_iff_ne]
        split
        · next hc' =>
          have he : castMatch index candidates row = some (ord, row.id) := by
            simp [castMatch, ← ho.1, hlive.mpr hc']
          have hcap : rows.val.length < Usize.max := by
            have ha : rows.val.length ≤ it.start.val := by
              rw [hrows]
              exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)
            have := db.cast_infos.property
            omega
          apply spec_bind (alloc.vec.Vec.push_spec rows (ord, row.id) hcap)
          intro rows' hr'
          have hsp := bump_spec index.keys.val.length rows.val counts ord row.id hcounts hb hcap
          rw [← bump_bind counts ord (fun counts' => ok (cont (next, rows', counts')))]
          apply spec_bind hsp
          intro counts' hh
          apply (spec_ok _).mpr
          refine ⟨⟨hnextLen, hnextLe, hr' ▸ hh, ?_⟩, hdecr⟩
          rw [hr', hstep, List.filterMap_append, List.filterMap_cons_some he, List.filterMap_nil, hrows]
        · next hc' =>
          exact (spec_ok _).mpr ⟨⟨hnextLen, hnextLe, hcounts,
            hstay (by simp [castMatch, ← ho.1, hlive, hc'])⟩, hdecr⟩
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
      rintro ⟨opt, next⟩ h
      change opt = none ∧ next = it at h
      simp only [h.1]
      apply (spec_ok _).mpr
      have he : it.start.val = db.cast_infos.val.length := by omega
      rw [he, List.take_length] at hrows
      exact ⟨hcounts, hrows⟩
  · exact ⟨rfl, Nat.zero_le _, RowCounts.empty _ _ hinit, rfl⟩

end JoblightCompactRowQ46_optimized
