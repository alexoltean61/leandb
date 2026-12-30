import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.KeyIndex

open Aeneas Aeneas.Std
open joblight_optimized_compact_q30
open optimized.index

namespace JoblightCompactRowQ30_optimized

def matchesKey (key : I32) (rows : List (I32 × I32)) : List (I32 × I32) :=
  rows.filter fun row => decide (row.1 = key)

def ColumnCounts (keys : List I32) (rows : List (I32 × I32))
    (counts : alloc.vec.Vec Usize) : Prop :=
  counts.val.length = keys.length ∧
    ∀ (i : Nat) key, keys[i]? = some key →
      ∃ n : Usize, counts.val[i]? = some n ∧ n.val = (matchesKey key rows).length

theorem columnCounts_empty (keys : List I32) (counts : alloc.vec.Vec Usize)
    (h : counts.val = List.replicate keys.length 0#usize) : ColumnCounts keys [] counts := by
  refine ⟨by simp [h], ?_⟩
  intro i key hi
  have hb := (List.getElem?_eq_some_iff.mp hi).1
  exact ⟨0#usize, by simp [h, hb], by simp [matchesKey]⟩

theorem columnCounts_skip {keys : List I32} {rows : List (I32 × I32)}
    {counts : alloc.vec.Vec Usize} {row : I32 × I32}
    (h : ColumnCounts keys rows counts) (hmiss : row.1 ∉ keys) :
    ColumnCounts keys (rows ++ [row]) counts := by
  refine ⟨h.1, ?_⟩
  intro i key hi
  have hneq : row.1 ≠ key := by
    obtain ⟨hb, he⟩ := List.getElem?_eq_some_iff.mp hi
    intro heq
    exact hmiss (heq.symm ▸ he ▸ List.getElem_mem hb)
  simpa [matchesKey, hneq] using h.2 i key hi

theorem columnCounts_increment {keys : List I32} {rows : List (I32 × I32)}
    {counts : alloc.vec.Vec Usize} {row : I32 × I32} (ordinal old new : Usize)
    (h : ColumnCounts keys rows counts) (hn : keys.Nodup)
    (hkey : keys[ordinal.val]? = some row.1)
    (hold : old.val = (matchesKey row.1 rows).length)
    (hnew : new.val = old.val + 1) :
    ColumnCounts keys (rows ++ [row]) (counts.set ordinal new) := by
  refine ⟨by simpa using h.1, ?_⟩
  intro j key hj
  have hb := (List.getElem?_eq_some_iff.mp hkey).1
  have hs : ordinal.val < counts.val.length := by rw [h.1]; exact hb
  by_cases he : ordinal.val = j
  · subst j
    have hk : key = row.1 := by rw [hkey] at hj; exact (Option.some.inj hj).symm
    subst key
    refine ⟨new, by simp [alloc.vec.Vec.set_val_eq, hs], ?_⟩
    simp [hnew, hold, matchesKey]
  · obtain ⟨n, hnget, hnval⟩ := h.2 j key hj
    have hneq : row.1 ≠ key := by
      intro heq
      have helem := (List.getElem?_eq_some_iff.mp hkey).2.trans
        (heq.trans (List.getElem?_eq_some_iff.mp hj).2.symm)
      exact he ((hn.getElem_inj_iff).mp helem)
    exact ⟨n, by simpa only [alloc.vec.Vec.set_val_eq, List.getElem?_set, if_neg he] using hnget,
      by simpa [matchesKey, hneq] using hnval⟩

theorem count_titles {indexed : List (I32 × I32)} (rows : alloc.vec.Vec (I32 × I32)) (index : KeyIndex)
    (hindex : KeyMatches indexed index) (counts : alloc.vec.Vec Usize)
    (hz : counts.val = List.replicate index.keys.val.length 0#usize) :
    optimized.q30.TitleIndex.new_loop1 ⟨0#usize, rows.len⟩ rows index counts ⦃ result =>
      ColumnCounts index.keys.val rows.val result ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun (r, acc) => r.end.val = rows.val.length ∧ r.start.val ≤ r.end.val ∧
      ColumnCounts index.keys.val (rows.val.take r.start.val) acc)
    (measure := fun (r, _) => r.end.val - r.start.val)
  · rintro ⟨r, acc⟩ ⟨he, hs, hacc⟩
    unfold optimized.q30.TitleIndex.new_loop1.body
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨next, r', hn, hrend⟩
    by_cases h : r.start.val < r.end.val
    · simp only [if_pos h] at hn
      obtain ⟨ho, hstep⟩ := hn
      simp only [ho]
      have hi : r.start.val < rows.val.length := by omega
      step as ⟨key, payload, hrow⟩
      have hs' : r'.start.val ≤ r'.end.val := by rw [hrend, hstep]; omega
      have hd : r'.end.val - r'.start.val < r.end.val - r.start.val := by
        rw [hrend, hstep]
        omega
      have he' : r'.end.val = rows.val.length := by simpa only [hrend] using he
      have htake : rows.val.take r'.start.val = rows.val.take r.start.val ++ [(key, payload)] := by
        rw [hstep, List.take_succ_eq_append_getElem hi, ← hrow]
      step with (hindex.2.2 key).1 as ⟨found, hf⟩
      cases found with
      | none =>
        have hmiss : key ∉ index.keys.val := fun hm => hf ((hindex.2.2 key).2.mp hm)
        refine ⟨he', hs', ?_, hd⟩
        rw [htake]
        exact columnCounts_skip hacc hmiss
      | some ordinal =>
        have hkey : index.keys.val[ordinal.val]? = some key := hf
        have hki := (List.getElem?_eq_some_iff.mp hkey).1
        obtain ⟨old, hol, hold⟩ := hacc.2 ordinal.val key hkey
        have hb : ordinal.val < acc.val.length := by rw [hacc.1]; exact hki
        have hget : acc.val[ordinal.val] = old := (List.getElem?_eq_some_iff.mp hol).2
        have hcount : old.val < Usize.max := by
          have hc := List.length_filter_le (fun row : I32 × I32 => decide (row.1 = key))
            (rows.val.take r.start.val)
          have hmax := rows.len_ineq
          rw [hold, matchesKey]
          rw [List.length_take] at hc
          omega
        step as ⟨old', write, ho', hw⟩
        have hoeq : old' = old := ho'.trans hget
        rw [hoeq]
        step as ⟨new, hnew⟩
        refine ⟨he', hs', ?_, hd⟩
        rw [hw, htake]
        exact columnCounts_increment ordinal old new hacc hindex.2.1 hkey hold hnew
    · simp only [if_neg h] at hn
      obtain ⟨ho, _⟩ := hn
      simp only [ho, WP.spec_ok]
      have hfull : rows.val.take r.start.val = rows.val := List.take_of_length_le (by omega)
      simpa only [hfull] using hacc
  · exact ⟨by simp, by simp, columnCounts_empty _ _ hz⟩

def GroupIds (groups : Nat) (ids : alloc.vec.Vec Usize) : Prop :=
  ids.val.length = groups ∧ ∀ i : Nat, ∀ h : i < ids.val.length, ids.val[i].val = i + 1

theorem make_group_ids (groups : Usize) :
    optimized.q30.TitleIndex.new_loop0 ⟨0#usize, groups⟩ (alloc.vec.Vec.new Usize) ⦃ ids =>
      GroupIds groups.val ids ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun (r, ids) => r.end = groups ∧ r.start.val ≤ groups.val ∧ GroupIds r.start.val ids)
    (measure := fun (r, _) => r.end.val - r.start.val)
  · rintro ⟨r, ids⟩ ⟨he, hs, hlen, hids⟩
    unfold optimized.q30.TitleIndex.new_loop0.body
    step as ⟨next, r', hn, hrend⟩
    by_cases h : r.start.val < r.end.val
    · simp only [if_pos h] at hn
      obtain ⟨ho, hstep⟩ := hn
      simp only [ho]
      have hcap : r.start.val < Usize.max := by
        have hm := r.end.hBounds
        scalar_tac
      have hpush : ids.val.length < Usize.max := by simpa only [hlen] using hcap
      step as ⟨code, hcode⟩
      step as ⟨ids', happ⟩
      refine ⟨hrend.trans he, ?_, ?_, ?_⟩
      · rw [hstep, ← he]
        omega
      · refine ⟨by simp [happ, hlen, hstep], ?_⟩
        intro i hi
        have hb : i ≤ r.start.val := by
          rw [happ, List.length_append, List.length_singleton, hlen] at hi
          omega
        by_cases hj : i < ids.val.length
        · have hg : ids'.val[i]? = some ids.val[i] := by
            rw [happ, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
          rw [(List.getElem?_eq_some_iff.mp hg).2]
          exact hids i hj
        · have hj' : i = ids.val.length := by omega
          have hg : ids'.val[i]? = some code := by simp [happ, hj']
          rw [(List.getElem?_eq_some_iff.mp hg).2, hcode, hj', hlen]
      · simp only [hrend, hstep]
        omega
    · simp only [if_neg h] at hn
      obtain ⟨ho, _⟩ := hn
      simp only [ho, WP.spec_ok]
      have hf : r.start.val = groups.val := by rw [he] at h; omega
      exact ⟨hlen.trans hf, hids⟩
  · exact ⟨rfl, by simp, by simp [GroupIds]⟩

theorem group_code_eq {indexed : List (I32 × I32)} (index : KeyIndex)
    (hindex : KeyMatches indexed index) (ids : alloc.vec.Vec Usize)
    (hids : GroupIds index.keys.val.length ids) (key : I32) :
    optimized.join.group_code index ids key ⦃ code =>
      ∃ found, index.lookup key = .ok found ∧
        match found with
        | none => code = 0#usize
        | some ordinal => code.val = ordinal.val + 1 ⦄ := by
  unfold optimized.join.group_code
  have hl := (hindex.2.2 key).1
  obtain ⟨found, heq, hpost⟩ := WP.spec_imp_exists hl
  rw [heq, bind_tc_ok]
  cases found with
  | none => exact ⟨none, rfl, rfl⟩
  | some ordinal =>
    have hget : index.keys.val[ordinal.val]? = some key := hpost
    have hfit : ordinal.val < ids.val.length := hids.1.symm ▸ (List.getElem?_eq_some_iff.mp hget).1
    step as ⟨code, hc⟩
    exact hc ▸ hids.2 _ hfit

theorem count_companies {indexed : List (I32 × I32)} (rows : alloc.vec.Vec (I32 × I32))
    (index : KeyIndex) (hindex : KeyMatches indexed index)
    (ids : alloc.vec.Vec Usize) (hids : GroupIds index.keys.val.length ids)
    (counts : alloc.vec.Vec Usize) (hz : counts.val = List.replicate index.keys.val.length 0#usize) :
    optimized.join.count_rows_loop ⟨0#usize, rows.len⟩ rows index ids counts ⦃ result =>
      ColumnCounts index.keys.val rows.val result ⦄ := by
  have heq : (fun (r, out) => optimized.join.count_rows_loop.body rows index ids r out) =
      (fun (r, out) => optimized.q30.TitleIndex.new_loop1.body rows index r out) := by
    funext state
    obtain ⟨r, out⟩ := state
    unfold optimized.join.count_rows_loop.body optimized.q30.TitleIndex.new_loop1.body
    apply (bind_eq_iff _ _ _).mpr
    rintro ⟨next, r'⟩ _
    cases next with
    | none => rfl
    | some i =>
      apply (bind_eq_iff _ _ _).mpr
      rintro ⟨key, payload⟩ _
      change (do
        let code ← optimized.join.group_code index ids key
        if code != 0#usize then do
          let ordinal ← code - 1#usize
          let (n, write) ← out.index_mut_usize ordinal
          let n' ← n + 1#usize
          Result.ok (.cont (r', write n'))
        else Result.ok (.cont (r', out))) = (do
          let found ← index.lookup key
          match found with
          | none => Result.ok (ControlFlow.cont (r', out))
          | some ordinal =>
            let (n, write) ← out.index_mut_usize ordinal
            let n' ← n + 1#usize
            Result.ok (.cont (r', write n')))
      obtain ⟨code, hc, found, hlook, hresult⟩ := WP.spec_imp_exists (group_code_eq index hindex ids hids key)
      rw [hc, hlook]
      cases found with
      | none =>
        have hz' : code = 0#usize := hresult
        simp [hz']
      | some ordinal =>
        have hval : code.val = ordinal.val + 1 := hresult
        have hne : code ≠ 0#usize := by scalar_tac
        simp only [bind_tc_ok, bne_iff_ne, if_pos hne]
        have hsub : (code - 1#usize) ⦃ x => x = ordinal ⦄ := by
          step as ⟨x, hx⟩
          scalar_tac
        obtain ⟨sub, heq, hsubeq⟩ := WP.spec_imp_exists hsub
        rw [heq, hsubeq, bind_tc_ok]
        apply (bind_eq_iff _ _ _).mpr
        rintro ⟨n, write⟩ _
        rfl
  unfold optimized.join.count_rows_loop
  rw [heq]
  exact count_titles rows index hindex counts hz

end JoblightCompactRowQ30_optimized
