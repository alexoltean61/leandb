import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.PlanSemantics
import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.SeedColumn
import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Witnesses

open Aeneas Aeneas.Std
open joblight_optimized_compact_q46 optimized.q46 optimized.compact.q46 optimized.index optimized.join

namespace JoblightCompactRowQ46_optimized

private theorem key_at_of_ordinal (index : KeyIndex) (key : I32) (ord : Usize)
    (h : keyOrdinal index key = some ord) : index.keys.val[ord.val]? = some key := by
  unfold keyOrdinal at h
  split at h
  · next hm =>
    have he := congrArg (UScalar.val (ty := .Usize)) (Option.some.inj h)
    rw [UScalar.ofNatCore_val_eq] at he
    rw [← he]
    exact List.getElem?_idxOf hm
  · cases h

private theorem unique_ordinal (index : KeyIndex) (hnodup : index.keys.val.Nodup)
    (key : I32) {i j : Nat} (hi : index.keys.val[i]? = some key) (hj : index.keys.val[j]? = some key) : i = j := by
  obtain ⟨hi', hei⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj', hej⟩ := List.getElem?_eq_some_iff.mp hj
  exact (hnodup.getElem_inj_iff (hi := hi') (hj := hj')).mp (hei.trans hej.symm)

private theorem ordinal_eq_of_key_at (index : KeyIndex) (hnodup : index.keys.val.Nodup)
    (key : I32) (i : Usize) (hi : index.keys.val[i.val]? = some key) :
    keyOrdinal index key = some i := by
  obtain ⟨j, hj, hk⟩ := keyOrdinal_of_mem index key (List.mem_iff_getElem?.mpr ⟨i.val, hi⟩)
  have he : j = i := UScalar.eq_of_val_eq (unique_ordinal index hnodup key hk hi)
  rwa [he] at hj

private def keyOfGroup (index : KeyIndex) (counts : alloc.vec.Vec Usize) (g : Nat) : I32 :=
  (((groupEntries counts.val)[g]?).bind (fun entry => index.keys.val[entry.1]?)).getD 0#i32

private theorem group_key (index : KeyIndex) (counts : alloc.vec.Vec Usize)
    (hlen : counts.val.length = index.keys.val.length) (g : Nat)
    (hg : g < (groupEntries counts.val).length) :
    ∃ ord : Usize, ∃ count : Usize, (groupEntries counts.val)[g]? = some (ord.val, count) ∧
      counts.val[ord.val]? = some count ∧ count ≠ 0#usize ∧
      index.keys.val[ord.val]? = some (keyOfGroup index counts g) := by
  let entry := (groupEntries counts.val)[g]
  have he : (groupEntries counts.val)[g]? = some entry := List.getElem?_eq_getElem hg
  obtain ⟨hget, hn, _⟩ := (groupEntries_get counts.val g entry.1 entry.2).mp he
  have hb := (List.getElem?_eq_some_iff.mp hget).choose
  let ord : Usize := UScalar.ofNatCore entry.1 (by
    have hmax : counts.val.length ≤ (2 : Nat)^UScalarTy.numBits .Usize - 1 := by
      have heq : Usize.max = (2 : Nat)^UScalarTy.numBits .Usize - 1 := by
        rw [← UScalar.max_USize_eq, UScalar.max]
      exact Nat.le_trans counts.property (le_of_eq heq)
    omega)
  have ho : ord.val = entry.1 := UScalar.ofNatCore_val_eq _
  refine ⟨ord, entry.2, ?_, ?_, hn, ?_⟩
  · rw [ho]
    exact he
  · rwa [ho]
  · rw [ho]
    have hi : entry.1 < index.keys.val.length := by rw [← hlen]; exact hb
    unfold keyOfGroup
    rw [he, Option.bind_some, List.getElem?_eq_getElem hi]
    rfl

private theorem groupKeys_nodup (index : KeyIndex) (counts : alloc.vec.Vec Usize)
    (hlen : counts.val.length = index.keys.val.length) (hnodup : index.keys.val.Nodup) :
    ((List.range (groupEntries counts.val).length).map (keyOfGroup index counts)).Nodup := by
  apply List.Nodup.map_on _ List.nodup_range
  intro g hg h hh he
  obtain ⟨i, a, ha, _, _, hi⟩ := group_key index counts hlen g (List.mem_range.mp hg)
  obtain ⟨j, b, hb, _, _, hj⟩ := group_key index counts hlen h (List.mem_range.mp hh)
  rw [← he] at hj
  have he' := unique_ordinal index hnodup _ hi hj
  have hg' := ((groupEntries_get counts.val g i.val a).mp ha).2.2
  have hh' := ((groupEntries_get counts.val h j.val b).mp hb).2.2
  rw [he'] at hg'
  omega

private theorem group_for_nonempty (index : KeyIndex) (counts : alloc.vec.Vec Usize) (ord : Usize)
    (count : Usize) (hcount : counts.val[ord.val]? = some count) (hn : count ≠ 0#usize)
    (key : I32) (hkey : index.keys.val[ord.val]? = some key) :
    ∃ g < (groupEntries counts.val).length, keyOfGroup index counts g = key := by
  have hp : 0 < groupCode counts.val ord.val := by
    unfold groupCode
    rw [hcount, Option.getD_some, if_neg hn]
    omega
  let g := groupCode counts.val ord.val - 1
  have hentry := (groupEntries_get counts.val g ord.val count).mpr ⟨hcount, hn, by dsimp [g]; omega⟩
  refine ⟨g, (List.getElem?_eq_some_iff.mp hentry).choose, ?_⟩
  simp only [keyOfGroup, hentry, Option.bind_some, hkey, Option.getD_some]

private def atOrdinal (ord : Nat) (p : Usize × I32) : Option I32 :=
  if p.1.val = ord then some p.2 else none

private theorem selected_key_value (index : KeyIndex) (hnodup : index.keys.val.Nodup)
    (key k : I32) (ord : Usize) (hkey : index.keys.val[ord.val]? = some key) (payload : I32)
    (eligible : Usize → Prop) [DecidablePred eligible] (h : eligible ord) :
    ((keyOrdinal index k).bind (fun i => if eligible i then some (i, payload) else none)).bind
      (atOrdinal ord.val) = if k = key then some payload else none := by
  by_cases he : k = key
  · subst k
    rw [ordinal_eq_of_key_at index hnodup key ord hkey, if_pos rfl]
    simp [h, atOrdinal]
  · rw [if_neg he]
    cases hk : keyOrdinal index k with
    | none => rfl
    | some i =>
      have hi : i.val ≠ ord.val := by
        intro hval
        have hread := key_at_of_ordinal index k i hk
        rw [hval, hkey] at hread
        exact he (Option.some.inj hread).symm
      change (if eligible i then some (i, payload) else none).bind _ = _
      split <;> simp [atOrdinal, hi]

private theorem map_filter_eq (xs : List α) (f : α → β) (P : α → Prop) [DecidablePred P] :
    (xs.filter fun x => decide (P x)).map f =
      xs.filterMap (fun x => if P x then some (f x) else none) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : P x <;> simp [h, ih]

private theorem title_payloads (db : CompactDb) (index : KeyIndex) (counts : alloc.vec.Vec Usize)
    (titles : MatchedRows) (ht : MatchedAt counts.val.length titles)
    (htitles : titles.rows.val = db.titles.val.filterMap (titleMatch index 2008#i32 2014#i32))
    (hnodup : index.keys.val.Nodup) (g : Nat) (ord : Usize) (n : Usize) (key : I32)
    (hentry : (groupEntries counts.val)[g]? = some (ord.val, n))
    (hkey : index.keys.val[ord.val]? = some key) :
    bucketValues (groupClass counts) titles.rows.val g = (titleRowsFor db key).map Title.id := by
  rw [bucketValues_of_entry counts titles.rows.val ht.ordinal_bound g ord.val n hentry,
    htitles, List.filterMap_filterMap, titleRowsFor, map_filter_eq]
  apply List.filterMap_congr
  intro row _
  change (titleMatch index 2008#i32 2014#i32 row).bind (atOrdinal ord.val) = _
  unfold titleMatch
  by_cases hy : 2008 < row.production_year.val ∧ row.production_year.val < 2014
  · have hy' : 2008#i32 < row.production_year ∧ row.production_year < 2014#i32 := hy
    rw [if_pos hy']
    have hm := selected_key_value index hnodup key row.id ord hkey row.id (fun _ => True) trivial
    simpa only [if_true, hy, and_true, Option.map_eq_bind, Function.comp_def] using hm
  · have hy' : ¬ (2008#i32 < row.production_year ∧ row.production_year < 2014#i32) := hy
    simp only [if_neg hy', hy, and_false, if_false, Option.bind_none]

private theorem info_payloads (db : CompactDb) (index : KeyIndex) (counts : alloc.vec.Vec Usize)
    (titles info : MatchedRows) (hi : MatchedAt counts.val.length info)
    (hinfo : info.rows.val = db.movie_infos.val.filterMap (infoMatch index titles.counts 3#i32))
    (hnodup : index.keys.val.Nodup) (g : Nat) (ord : Usize) (n : Usize) (key : I32)
    (hentry : (groupEntries counts.val)[g]? = some (ord.val, n))
    (hkey : index.keys.val[ord.val]? = some key) (hlive : liveOrdinal titles.counts ord) :
    bucketValues (groupClass counts) info.rows.val g = (infoRowsFor db key).map MovieInfo.id := by
  rw [bucketValues_of_entry counts info.rows.val hi.ordinal_bound g ord.val n hentry,
    hinfo, List.filterMap_filterMap, infoRowsFor, map_filter_eq]
  apply List.filterMap_congr
  intro row _
  change (infoMatch index titles.counts 3#i32 row).bind (atOrdinal ord.val) = _
  unfold infoMatch
  by_cases hk : row.info_type_id.val = 3
  · have hk' : row.info_type_id = 3#i32 := IScalar.eq_of_val_eq hk
    rw [if_pos hk']
    simpa only [hk, and_true] using selected_key_value index hnodup key row.movie_id ord hkey row.id _ hlive
  · have hk' : row.info_type_id ≠ 3#i32 := fun he => hk (congrArg (IScalar.val (ty := .I32)) he)
    simp only [hk, if_neg hk', and_false, if_false, Option.bind_none]

private theorem cast_payloads (db : CompactDb) (index : KeyIndex) (counts : alloc.vec.Vec Usize)
    (info : MatchedRows) (rows : alloc.vec.Vec (Usize × I32)) (hc : RowCounts counts.val.length rows.val counts)
    (hcast : rows.val = db.cast_infos.val.filterMap (castMatch index info.counts))
    (hnodup : index.keys.val.Nodup) (g : Nat) (ord : Usize) (n : Usize) (key : I32)
    (hentry : (groupEntries counts.val)[g]? = some (ord.val, n))
    (hkey : index.keys.val[ord.val]? = some key) (hlive : liveOrdinal info.counts ord) :
    bucketValues (groupClass counts) rows.val g = (castRowsFor db key).map CastInfo.id := by
  rw [bucketValues_of_entry counts rows.val hc.ordinal_bound g ord.val n hentry,
    hcast, List.filterMap_filterMap, castRowsFor, map_filter_eq]
  apply List.filterMap_congr
  intro row _
  exact selected_key_value index hnodup key row.movie_id ord hkey row.id _ hlive


private theorem seed_payload_at (index : KeyIndex) (counts : alloc.vec.Vec Usize)
    (hnodup : index.keys.val.Nodup) (g : Nat) (ord : Usize) (n : Usize) (key k payload : I32)
    (hentry : (groupEntries counts.val)[g]? = some (ord.val, n))
    (hkey : index.keys.val[ord.val]? = some key)
    (hlen : counts.val.length = index.keys.val.length) :
    (seedClass index counts (k, payload)).bind (atOrdinal g) = if k = key then some payload else none := by
  by_cases he : k = key
  · subst k
    unfold seedClass
    rw [ordinal_eq_of_key_at index hnodup key ord hkey, if_pos rfl]
    obtain ⟨group, hg, hclass⟩ := groupClass_at counts (ord, payload) g
      ((groupEntries_get counts.val g ord.val n).mp hentry).2.2
    simp [hclass, atOrdinal, hg]
  · rw [if_neg he]
    unfold seedClass
    cases hk : keyOrdinal index k with
    | none => rfl
    | some i =>
      have hi := key_at_of_ordinal index k i hk
      cases hc : groupClass counts (i, payload) with
      | none => simp [hc]
      | some p =>
        obtain ⟨group, value⟩ := p
        change (groupClass counts (i, payload)).bind (atOrdinal g) = none
        rw [hc]
        change (if group.val = g then some value else none) = none
        have hn : group.val ≠ g := by
          intro hgg
          have hg' := (groupClass_some counts (i, payload) group value hc).1
          change groupCode counts.val i.val = group.val + 1 at hg'
          rw [hgg] at hg'
          have hb : i.val < counts.val.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hi).choose
          have hn' : counts.val[i.val] ≠ 0#usize := by
            intro hz
            unfold groupCode at hg'
            rw [List.getElem?_eq_getElem hb, hz] at hg'
            have hh : (0 : Nat) = g + 1 := hg'
            omega
          have hget := (groupEntries_get counts.val g i.val counts.val[i.val]).mpr
            ⟨List.getElem?_eq_getElem hb, hn', hg'⟩
          have hiv := congrArg Prod.fst (Option.some.inj (hget.symm.trans hentry))
          change i.val = ord.val at hiv
          rw [hiv, hkey] at hi
          exact he (Option.some.inj hi).symm
        rw [if_neg hn]

private theorem seed_payloads (db : CompactDb) (index : KeyIndex) (counts : alloc.vec.Vec Usize)
    (seed : alloc.vec.Vec (I32 × I32)) (hseed : seed.val = db.movie_info_idxs.val.flatMap (seedRow 101#i32))
    (hnodup : index.keys.val.Nodup) (g : Nat) (ord : Usize) (n : Usize) (key : I32)
    (hentry : (groupEntries counts.val)[g]? = some (ord.val, n))
    (hkey : index.keys.val[ord.val]? = some key)
    (hlen : counts.val.length = index.keys.val.length) :
    bucketValues (seedClass index counts) seed.val g = (idxRowsFor db key).map MovieInfo.id := by
  rw [hseed, idxRowsFor, map_filter_eq]
  generalize db.movie_info_idxs.val = xs
  induction xs with
  | nil => rfl
  | cons row xs ih =>
    simp only [List.flatMap_cons]
    have hh : bucketValues (seedClass index counts) (seedRow 101#i32 row) g =
        if row.movie_id = key ∧ row.info_type_id.val = 101 then [row.id] else [] := by
      unfold seedRow
      by_cases ht : row.info_type_id = 101#i32
      · have ht' : row.info_type_id.val = 101 := congrArg (IScalar.val (ty := .I32)) ht
        rw [if_pos ht]
        unfold bucketValues
        change ([(row.movie_id, row.id)].filterMap (fun x =>
          (seedClass index counts x).bind (atOrdinal g))) = _
        rw [List.filterMap_cons, seed_payload_at index counts hnodup g ord n key row.movie_id row.id hentry hkey hlen]
        by_cases hk : row.movie_id = key
        · simp only [if_pos hk, ht', and_true, List.filterMap_nil]
        · simp only [if_neg hk, ht', and_true, List.filterMap_nil]
      · have ht' : row.info_type_id.val ≠ 101 := fun he => ht (IScalar.eq_of_val_eq he)
        simp only [if_neg ht, ht', and_false, if_false]
        rfl
    change List.filterMap _ (seedRow 101#i32 row ++ xs.flatMap (seedRow 101#i32)) = _
    rw [List.filterMap_append]
    change bucketValues (seedClass index counts) (seedRow 101#i32 row) g ++
      bucketValues (seedClass index counts) (xs.flatMap (seedRow 101#i32)) g = _
    rw [hh, ih]
    by_cases h : row.movie_id = key ∧ row.info_type_id.val = 101
    · simp only [List.filterMap_cons, if_pos h, List.singleton_append]
    · simp only [List.filterMap_cons, if_neg h, List.nil_append]

private theorem live_of_count_pos (n : Nat) (m : MatchedRows) (hm : MatchedAt n m)
    (ord : Usize) (ho : ord.val < n) (h : liveOrdinal m.counts ord) :
    ∃ payload, (ord, payload) ∈ m.rows.val := by
  have hh := hm.count_eq ord.val ho
  have hi : ord.val < m.counts.val.length := hm.counts_length ▸ ho
  rw [List.getElem?_eq_getElem hi] at hh
  unfold liveOrdinal at h
  rw [List.getElem?_eq_getElem hi] at h
  have hval := Option.some.inj hh
  have hp : 0 < m.rows.val.countP (fun x => decide (x.1.val = ord.val)) := by
    apply Nat.pos_of_ne_zero
    intro he
    apply h
    change m.counts.val[ord.val] = 0#usize
    apply UScalar.eq_of_val_eq
    exact hval.trans he
  obtain ⟨⟨i, payload⟩, hm, hi'⟩ := List.countP_pos_iff.mp hp
  have hi'' : i = ord := UScalar.eq_of_val_eq (of_decide_eq_true hi')
  exact ⟨payload, hi'' ▸ hm⟩

private theorem active_lives (db : CompactDb) (index : KeyIndex) (counts : alloc.vec.Vec Usize)
    (titles info : MatchedRows) (cast : alloc.vec.Vec (Usize × I32))
    (hcast : cast.val = db.cast_infos.val.filterMap (castMatch index info.counts))
    (hc : RowCounts counts.val.length cast.val counts)
    (hinfo : info.rows.val = db.movie_infos.val.filterMap (infoMatch index titles.counts 3#i32))
    (hi : MatchedAt counts.val.length info)
    (ord : Usize) (n : Usize) (hcount : counts.val[ord.val]? = some n) (hn : n ≠ 0#usize) :
    liveOrdinal info.counts ord ∧ liveOrdinal titles.counts ord := by
  have hb := (List.getElem?_eq_some_iff.mp hcount).choose
  have he := hc.count_eq ord.val hb
  rw [hcount] at he
  have hp : 0 < cast.val.countP (fun p => decide (p.1.val = ord.val)) := by
    rw [← Option.some.inj he]
    by_contra h
    apply hn
    apply UScalar.eq_of_val_eq
    change n.val = 0
    omega
  obtain ⟨⟨i, id⟩, hm, hj⟩ := List.countP_pos_iff.mp hp
  have hj' : i = ord := UScalar.eq_of_val_eq (of_decide_eq_true hj)
  subst i
  rw [hcast] at hm
  obtain ⟨row, _, hrow⟩ := List.mem_filterMap.mp hm
  have hinfoLive : liveOrdinal info.counts ord := by
    unfold castMatch at hrow
    cases hk : keyOrdinal index row.movie_id with
    | none => simp [hk] at hrow
    | some i =>
      rw [hk] at hrow
      change (if liveOrdinal info.counts i then some (i, row.id) else none) = some (ord, id) at hrow
      split at hrow
      · next hl =>
        have hi' : i = ord := congrArg Prod.fst (Option.some.inj hrow)
        rwa [← hi']
      · cases hrow
  refine ⟨hinfoLive, ?_⟩
  obtain ⟨pay, hpay⟩ := live_of_count_pos counts.val.length info hi ord hb hinfoLive
  rw [hinfo] at hpay
  obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hpay
  unfold infoMatch at hr
  split at hr
  · cases hk : keyOrdinal index r.movie_id with
    | none => simp [hk] at hr
    | some i =>
      rw [hk] at hr
      change (if liveOrdinal titles.counts i then some (i, r.id) else none) = some (ord, pay) at hr
      split at hr
      · next ht =>
        have hi' : i = ord := congrArg Prod.fst (Option.some.inj hr)
        rwa [← hi']
      · cases hr
  · cases hr


/-- The scan results used by grouping, including the bag of rows retained
at each reduction step. -/
structure Q46Scans (db : CompactDb) (seed : alloc.vec.Vec (I32 × I32)) (index : KeyIndex)
    (titles info : MatchedRows) (cast : alloc.vec.Vec (Usize × I32)) (counts : alloc.vec.Vec Usize) : Prop where
  seed_eq : seed.val = db.movie_info_idxs.val.flatMap (seedRow 101#i32)
  index_for : IndexFor seed.val index
  titles_at : MatchedAt index.keys.val.length titles
  titles_eq : titles.rows.val = db.titles.val.filterMap (titleMatch index 2008#i32 2014#i32)
  info_at : MatchedAt index.keys.val.length info
  info_eq : info.rows.val = db.movie_infos.val.filterMap (infoMatch index titles.counts 3#i32)
  cast_counts : RowCounts index.keys.val.length cast.val counts
  cast_eq : cast.val = db.cast_infos.val.filterMap (castMatch index info.counts)

theorem groups_cover (db : CompactDb) (seed : alloc.vec.Vec (I32 × I32)) (index : KeyIndex)
    (titles info : MatchedRows) (cast : alloc.vec.Vec (Usize × I32)) (counts : alloc.vec.Vec Usize)
    (hs : Q46Scans db seed index titles info cast counts) :
    ∀ t mi mx ci, Joined db t mi mx ci → ∃ g < (groupEntries counts.val).length,
      keyOfGroup index counts g = t.id := by
  intro t mi mx ci hj
  obtain ⟨ord, ho, hkey, ht⟩ := title_witness_retained db t mi mx ci hj index seed hs.seed_eq hs.index_for titles hs.titles_eq
  have hi := info_witness_retained db t mi mx ci hj index ord ho hkey titles info hs.titles_at ht hs.info_eq
  have hc := cast_witness_retained db t mi mx ci hj index ord ho hkey info hs.info_at hi
  rw [← hs.cast_eq] at hc
  have hb := hs.cast_counts.ordinal_bound _ hc
  have hh := hs.cast_counts.count_eq ord.val hb
  have hp : 0 < cast.val.countP (fun row => decide (row.1.val = ord.val)) :=
    List.countP_pos_iff.mpr ⟨(ord, ci.id), hc, by simp⟩
  have hb' : ord.val < counts.val.length := by rw [hs.cast_counts.length_eq]; exact hb
  rw [List.getElem?_eq_getElem hb'] at hh
  have he := Option.some.inj hh
  have hn : counts.val[ord.val] ≠ 0#usize := by
    intro h
    rw [h] at he
    exact Nat.not_lt_zero _ (he.symm ▸ hp)
  exact group_for_nonempty index counts ord counts.val[ord.val] (List.getElem?_eq_getElem hb') hn t.id hkey

theorem prepared_grouped (db : CompactDb) (seed : alloc.vec.Vec (I32 × I32)) (index : KeyIndex)
    (titles info : MatchedRows) (cast : alloc.vec.Vec (Usize × I32)) (counts : alloc.vec.Vec Usize)
    (hs : Q46Scans db seed index titles info cast counts)
    (plan : JoinPlan) (t m s a : GroupColumn)
    (hgroups : plan.groups.val = (groupEntries counts.val).length)
    (hcols : plan.columns.val = [t, m, s, a])
    (ht : ColumnFor plan.groups.val (bucketValues (groupClass counts) titles.rows.val) t)
    (hm : ColumnFor plan.groups.val (bucketValues (groupClass counts) info.rows.val) m)
    (hi : ColumnFor plan.groups.val (bucketValues (seedClass index counts) seed.val) s)
    (hc : ColumnFor plan.groups.val (bucketValues (groupClass counts) cast.val) a) :
    Prepared db plan := by
  let cols : Nat → GroupColumn := fun j => ([t, m, s, a][j]?).getD t
  apply prepared_of_payloads db plan cols (keyOfGroup index counts)
  · intro g hg j hj
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj' with rfl | rfl | rfl | rfl
    · exact ⟨by rw [hcols]; rfl, by change g + 1 < t.offsets.val.length; rw [ht.1]; omega, (ht.2 g hg).1⟩
    · exact ⟨by rw [hcols]; rfl, by change g + 1 < m.offsets.val.length; rw [hm.1]; omega, (hm.2 g hg).1⟩
    · exact ⟨by rw [hcols]; rfl, by change g + 1 < s.offsets.val.length; rw [hi.1]; omega, (hi.2 g hg).1⟩
    · exact ⟨by rw [hcols]; rfl, by change g + 1 < a.offsets.val.length; rw [hc.1]; omega, (hc.2 g hg).1⟩
  · rw [hgroups]
    exact groupKeys_nodup index counts hs.cast_counts.length_eq hs.index_for.2.2.1
  · intro g hg
    have hg' := hgroups ▸ hg
    obtain ⟨ord, n, hentry, hcount, hn, hkey⟩ := group_key index counts hs.cast_counts.length_eq g hg'
    have htAt : MatchedAt counts.val.length titles := hs.cast_counts.length_eq.symm ▸ hs.titles_at
    have hmAt : MatchedAt counts.val.length info := hs.cast_counts.length_eq.symm ▸ hs.info_at
    have hcAt : RowCounts counts.val.length cast.val counts := hs.cast_counts.length_eq.symm ▸ hs.cast_counts
    obtain ⟨hinfoLive, htitleLive⟩ := active_lives db index counts titles info cast hs.cast_eq hcAt
      hs.info_eq hmAt ord n hcount hn
    have hnodup := hs.index_for.2.2.1
    exact ⟨(ht.2 g hg).2.trans
        (title_payloads db index counts titles htAt hs.titles_eq hnodup g ord n _ hentry hkey),
      (hm.2 g hg).2.trans
        (info_payloads db index counts titles info hmAt hs.info_eq hnodup g ord n _ hentry hkey htitleLive),
      (hi.2 g hg).2.trans
        (seed_payloads db index counts seed hs.seed_eq hnodup g ord n _ hentry hkey hs.cast_counts.length_eq),
      (hc.2 g hg).2.trans
        (cast_payloads db index counts info cast hcAt hs.cast_eq hnodup g ord n _ hentry hkey hinfoLive)⟩
  · rw [hgroups]
    exact groups_cover db seed index titles info cast counts hs

end JoblightCompactRowQ46_optimized
