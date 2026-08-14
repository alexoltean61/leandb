import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Scan

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_optimized_compact_q46.optimized joblight_optimized_compact_q46.optimized.compact.q46

namespace JoblightCompactRowQ46_optimized

set_option maxHeartbeats 1500000

private abbrev CastState := Vec OrdinalRow × Vec Usize
private abbrev CastStep := ControlFlow (Range × CastState) CastState

private theorem cast_push_spec (rows : Vec OrdinalRow) (counts : Vec Usize) (n : Nat)
    (hc : OrdinalCounts counts n rows.val) (hcap : rows.val.length < Usize.max)
    (o : Usize) (ho : o.val < n) (id : I32) (next : Range) :
    (do
      let rows' ← Vec.push rows (o,id)
      let c ← readAt counts o
      let c' ← c + 1#usize
      let (_, back) ← Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) counts o
      ok (cont (β := CastState) (next, rows', back c')))
      ⦃ r => ∃ s : CastState, r = cont (next, s) ∧ s.1.val = rows.val ++ [(o,id)] ∧
        OrdinalCounts s.2 n s.1.val ⦄ := by
  have hidx : o.val < counts.val.length := hc.length_eq ▸ ho
  have hcount := hc.count_eq o ho
  have hb := payloads_length_le rows.val o
  step as ⟨rows', hrows⟩
  apply bind_eq_spec (readAt_default_spec counts o hidx)
  step as ⟨newCount, hnew⟩
  step as ⟨old, back, hold, hback⟩
  refine ⟨(rows', back newCount), rfl, hrows, ?_⟩
  rw [hrows]
  exact counts_append counts n rows.val hc o id ho _ _ (by rw [hback]; rfl) (by omega)

local instance : Inhabited CastInfo := ⟨⟨0#i32, 0#i32⟩⟩

private theorem cast_range_spec (source : Vec CastInfo) (f : CastInfo → Option OrdinalRow)
    (n : Usize) (counts : Vec Usize) (hinit : OrdinalCounts counts n.val [])
    (body : Range → CastState → Result CastStep)
    (visit : Range → Usize → CastState → Result CastStep)
    (hbody : ∀ iter s, body iter s = do
      let (o, iter') ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
      match o with
      | none => ok (done s)
      | some i => visit iter' i s)
    (hvisit : ∀ next i (s : CastState), i.val < source.val.length →
      s.1.val.length < Usize.max → OrdinalCounts s.2 n.val s.1.val →
      visit next i s ⦃ r => ∃ s' : CastState, r = cont (next, s') ∧
        s'.1.val = s.1.val ++ (f source.val[i.val]!).toList ∧ OrdinalCounts s'.2 n.val s'.1.val ⦄) :
    loop (fun (iter, s) => body iter s) ({start := 0#usize, «end» := source.len}, (Vec.new _, counts))
      ⦃ s => s.1.val = source.val.filterMap f ∧ OrdinalCounts s.2 n.val s.1.val ⦄ := by
  apply WP.spec_mono (rangeLoop_spec 0#usize source.len (Vec.new _, counts) body id visit
    (fun i (s : CastState) => s.1.val = (source.val.take i).filterMap f ∧
      OrdinalCounts s.2 n.val s.1.val) hbody (by scalar_tac) (by simpa using hinit) ?_)
  · rintro _ ⟨s, rfl, he, hc⟩
    have hlen : source.len.val = source.val.length := by scalar_tac
    exact ⟨by simpa only [id_eq, hlen, List.take_length] using he, hc⟩
  · intro next i s _ hi ⟨he, hc⟩
    have hi' : i.val < source.val.length := by scalar_tac
    have hprefix : s.1.val.length < Usize.max := by
      rw [he]
      have h := (List.length_filterMap_le f (source.val.take i.val)).trans
        (List.length_take_le i.val source.val)
      have hmax := source.property
      omega
    apply WP.spec_mono (hvisit next i s hi' hprefix hc)
    rintro _ ⟨s', rfl, hr, hc'⟩
    refine ⟨s', rfl, ?_, hc'⟩
    rw [hr, he, List.take_add_one, List.getElem?_eq_getElem hi', List.filterMap_append,
      getElem!_pos source.val i.val hi']
    cases hf : f source.val[i.val] <;> simp [hf]

theorem cast_sparse_spec (db : CompactDb) (idx : index.KeyIndex) (hl : LookupRep idx)
    (candidates counts : Vec Usize) (hlen : candidates.val.length = idx.keys.val.length)
    (hc : OrdinalCounts counts idx.keys.len.val []) :
    q46.scan_cast_loop5 input { start := 0#usize, «end» := db.cast_infos.len } db idx candidates
      (Vec.new _) counts ⦃ s => s.1.val = routed idx (selected candidates) (castInput db) ∧
        OrdinalCounts s.2 idx.keys.val.length s.1.val ⦄ := by
  unfold q46.scan_cast_loop5
  have hn : idx.keys.len.val = idx.keys.val.length := by scalar_tac
  rw [← hn]
  simp only [routed, castInput, List.filterMap_map]
  apply cast_range_spec db.cast_infos (route idx (selected candidates) ∘ castPair) idx.keys.len counts hc
    (fun iter s => q46.scan_cast_loop5.body input db idx candidates iter s.1 s.2) _ (by intros; rfl)
  rintro next i ⟨rows, counts⟩ hi hcap hc
  dsimp only [input, CompactDb.Insts.JoblightOptimizedQ46Q46Input]
  unfold CompactDb.Insts.JoblightOptimizedQ46Q46Input.cast_row
  rw [bind_assoc_eq]
  apply bind_eq_spec (readAt_default_spec db.cast_infos i hi)
  simp only [bind_tc_ok]
  let ci := db.cast_infos.val[i.val]!
  apply bind_eq_spec (lookup_ordinal_spec idx hl ci.movie_id)
  cases ho : ordinalOf idx ci.movie_id with
  | none =>
    refine ⟨(rows, counts), rfl, ?_, hc⟩
    change rows.val = rows.val ++ (route idx (selected candidates) (castPair ci)).toList
    simp only [route, castPair, ho, Option.toList_none, List.append_nil]
  | some o =>
    have hkey := (ordinalOf_some idx hl ci.movie_id o).mp ho
    have hb := (List.getElem?_eq_some_iff.mp hkey).1
    apply bind_eq_spec (readAt_default_spec candidates o (hlen ▸ hb))
    split
    next hnonzero =>
      have hf : (route idx (selected candidates) (castPair ci)).toList = [(o,ci.id)] := by
        simp only [route, castPair, ho, show selected candidates o = true from hnonzero, if_true, Option.toList_some]
      change WP.spec _ (fun r => ∃ s' : CastState, r = cont (next, s') ∧
        s'.1.val = rows.val ++ (route idx (selected candidates) (castPair ci)).toList ∧
          OrdinalCounts s'.2 idx.keys.len.val s'.1.val)
      rw [hf]
      exact cast_push_spec rows counts _ hc hcap o (by omega) ci.id next
    next hzero =>
      have hs : selected candidates o = false := Bool.eq_false_of_not_eq_true hzero
      refine ⟨(rows, counts), rfl, ?_, hc⟩
      change rows.val = rows.val ++ (route idx (selected candidates) (castPair ci)).toList
      simp only [route, castPair, ho, hs, Bool.false_eq_true, if_false, Option.toList_none,
        List.append_nil]


private theorem largest_spec (seed : Vec KeyRow)
    (hn : 0 < seed.val.length) (hkeys : ∀ r ∈ seed.val, 0 ≤ r.1.val) :
    q46.scan_cast_loop0 {start := 1#usize, «end» := seed.len} seed seed.val[0]!.1
      ⦃ largest => 0 ≤ largest.val ∧ ∀ r ∈ seed.val, r.1.val ≤ largest.val ⦄ := by
  unfold q46.scan_cast_loop0
  apply WP.spec_mono (rangeLoop_spec 1#usize seed.len seed.val[0]!.1 (q46.scan_cast_loop0.body seed)
    id _ (fun i largest => 0 ≤ largest.val ∧ ∀ r ∈ seed.val.take i, r.1.val ≤ largest.val)
    (by intros; rfl) (by scalar_tac) ?_ ?_)
  · rintro _ ⟨largest, rfl, hlo, hhi⟩
    have hlen : seed.len.val = seed.val.length := by scalar_tac
    exact ⟨hlo, by simpa only [hlen, List.take_length] using hhi⟩
  · have h := List.getElem?_eq_getElem (l := seed.val) hn
    rw [show (1#usize : Usize).val = 1 from rfl, List.take_add_one, List.take_zero, h]
    change 0 ≤ seed.val[0]!.1.val ∧ ∀ r ∈ [seed.val[0]], r.1.val ≤ seed.val[0]!.1.val
    rw [getElem!_pos seed.val 0 hn]
    exact ⟨hkeys _ (List.getElem_mem _), by simp⟩
  · intro next i largest _ hi ⟨hlo, hp⟩
    have hi' : i.val < seed.val.length := by scalar_tac
    apply bind_eq_spec (readAt_default_spec seed i hi')
    let row := seed.val[i.val]!
    have ht : seed.val.take (i.val+1) = seed.val.take i.val ++ [seed.val[i.val]!] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi', getElem!_pos seed.val i.val hi']
      rfl
    have hk : 0 ≤ row.1.val := by
      apply hkeys row
      rw [show row = seed.val[i.val] by exact getElem!_pos seed.val i.val hi']
      exact List.getElem_mem _
    change WP.spec (if row.1 > largest then _ else _) _
    split
    · refine ⟨row.1, rfl, hk, ?_⟩
      rw [ht]
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · have := hp r hr
        scalar_tac
      · simp only [List.mem_singleton] at hr
        subst r
        rfl
    · refine ⟨largest, rfl, hlo, ?_⟩
      rw [ht]
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hp r hr
      · simp only [List.mem_singleton] at hr
        subst r
        scalar_tac

def candidateOrdinal (idx : index.KeyIndex) (counts : Vec Usize) (key : I32) : Option Usize :=
  (ordinalOf idx key).filter (selected counts)

private def memberCode (target : Option Usize) : Nat :=
  match target with
  | none => 0
  | some o => o.val + 1

private def prefixCode (idx : index.KeyIndex) (counts : Vec Usize)
    (seen : List KeyRow) (key : I32) : Nat :=
  if key ∈ seen.map Prod.fst then memberCode (candidateOrdinal idx counts key) else 0

private structure Membership (table : Vec Usize) (size : Nat) (codes : I32 → Nat) : Prop where
  length_eq : table.val.length = size
  code_eq : ∀ key : I32, 0 ≤ key.val → key.val.toNat < size →
    table.val[key.val.toNat]!.val = codes key

private theorem membership_loop_spec (idx : index.KeyIndex) (hl : LookupRep idx)
    (seed : Vec KeyRow) (counts : Vec Usize) (hc : counts.val.length = idx.keys.val.length)
    (size : Usize) (table : Vec Usize) (ht : table.val = List.replicate size.val 0#usize)
    (hkey : ∀ r ∈ seed.val, 0 ≤ r.1.val ∧ r.1.val.toNat < size.val) :
    q46.scan_cast_loop1 {start := 0#usize, «end» := seed.len} idx counts seed table
      ⦃ out => Membership out size.val (prefixCode idx counts seed.val) ⦄ := by
  unfold q46.scan_cast_loop1
  apply WP.spec_mono (rangeLoop_spec 0#usize seed.len table (q46.scan_cast_loop1.body idx counts seed)
    id _ (fun i t => Membership t size.val (prefixCode idx counts (seed.val.take i)))
    (by intros; rfl) (by scalar_tac) ?_ ?_)
  · rintro _ ⟨out, rfl, h⟩
    have hlen : seed.len.val = seed.val.length := by scalar_tac
    simpa only [id_eq, hlen, List.take_length] using h
  · refine ⟨by simp [ht], ?_⟩
    intro key _ hb
    have hg : (List.replicate size.val 0#usize)[key.val.toNat]? = some 0#usize := by simp [hb]
    rw [ht, List.getElem!_of_getElem? hg]
    simp [prefixCode]
  · intro next i t _ hi hrep
    have hi' : i.val < seed.val.length := by scalar_tac
    let row := seed.val[i.val]!
    have hr : row ∈ seed.val := by
      rw [show row = seed.val[i.val] by exact getElem!_pos seed.val i.val hi']
      exact List.getElem_mem _
    obtain ⟨hlo, hhi⟩ := hkey row hr
    have htake : seed.val.take (i.val + 1) = seed.val.take i.val ++ [row] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi',
        show row = seed.val[i.val] by exact getElem!_pos seed.val i.val hi']
      rfl
    have hsame (hz : candidateOrdinal idx counts row.1 = none) :
        ∀ k, prefixCode idx counts (seed.val.take (i.val + 1)) k =
          prefixCode idx counts (seed.val.take i.val) k := by
      intro k
      rw [htake]
      by_cases he : k = row.1
      · subst k
        simp [prefixCode, hz, memberCode]
      · simp [prefixCode, he]
    apply bind_eq_spec (readAt_default_spec seed i hi')
    apply bind_eq_spec (lookup_ordinal_spec idx hl row.1)
    cases ho : ordinalOf idx row.1 with
    | none =>
      refine ⟨t, rfl, hrep.length_eq, ?_⟩
      intro k hk hb
      rw [hsame (by simp [candidateOrdinal, ho])]
      exact hrep.code_eq k hk hb
    | some o =>
      have hlookup := (ordinalOf_some idx hl row.1 o).mp ho
      have hb := (List.getElem?_eq_some_iff.mp hlookup).1
      apply bind_eq_spec (readAt_default_spec counts o (hc ▸ hb))
      split
      next hs =>
        have hsel : selected counts o = true := hs
        have ho' : candidateOrdinal idx counts row.1 = some o := by
          simp [candidateOrdinal, ho, hsel]
        have hmax := idx.keys.property
        step as ⟨code, hcode⟩
        step with IScalar.hcast_inBounds_spec .Usize row.1 (by constructor <;> scalar_tac)
          as ⟨j, hj⟩
        have hj' : j.val = row.1.val.toNat := by scalar_tac
        have hbound : j.val < t.val.length := by rw [hrep.length_eq, hj']; exact hhi
        step as ⟨old, back, hold, hback⟩
        rw [hback]
        refine ⟨_, rfl, by simp [Vec.set, hrep.length_eq], ?_⟩
        intro k hk hkb
        rw [htake]
        by_cases he : k = row.1
        · subst k
          have hg : (t.val.set j.val code)[row.1.val.toNat]? = some code := by
            rw [← hj', List.getElem?_set]
            simp [hbound]
          simp only [Vec.set, List.getElem!_of_getElem? hg, prefixCode, List.map_append,
            List.map_singleton, List.mem_append, List.mem_singleton, or_true, if_true, ho', memberCode]
          exact hcode
        · have hne : j.val ≠ k.val.toNat := by
            intro hh
            apply he
            scalar_tac
          have hg : (t.val.set j.val code)[k.val.toNat]? = t.val[k.val.toNat]? := by
            simp [hne]
          have hk' : k.val.toNat < t.val.length := hrep.length_eq ▸ hkb
          have hread : (t.val.set j.val code)[k.val.toNat]! = t.val[k.val.toNat]! := by
            rw [List.getElem!_of_getElem? (hg.trans (List.getElem?_eq_getElem hk')),
              getElem!_pos t.val k.val.toNat hk']
          change (t.val.set j.val code)[k.val.toNat]!.val = _
          rw [hread, hrep.code_eq k hk hkb]
          simp [prefixCode, he]
      next hz =>
        have hsel : selected counts o = false := Bool.eq_false_of_not_eq_true hz
        refine ⟨t, rfl, hrep.length_eq, ?_⟩
        intro k hk hb
        rw [hsame (by simp [candidateOrdinal, ho, hsel])]
        exact hrep.code_eq k hk hb


private theorem route_candidate (idx : index.KeyIndex) (counts : Vec Usize) (row : KeyRow) :
    route idx (selected counts) row = (candidateOrdinal idx counts row.1).map (fun o => (o,row.2)) := by
  unfold route candidateOrdinal
  cases ordinalOf idx row.1 <;> simp
  split <;> simp_all

private theorem cast_dense_loop_spec (db : CompactDb) (idx : index.KeyIndex)
    (candidates counts table : Vec Usize) (size : Nat)
    (hc : OrdinalCounts counts idx.keys.len.val [])
    (ht : Membership table size (fun key => memberCode (candidateOrdinal idx candidates key)))
    (hvalid : ∀ key o, candidateOrdinal idx candidates key = some o →
      0 ≤ key.val ∧ key.val.toNat < size ∧ o.val < idx.keys.len.val) :
    q46.scan_cast_loop2 input {start := 0#usize, «end» := db.cast_infos.len} db
      (Vec.new _) counts table ⦃ s =>
      s.1.val = routed idx (selected candidates) (castInput db) ∧
      OrdinalCounts s.2 idx.keys.val.length s.1.val ⦄ := by
  unfold q46.scan_cast_loop2
  have hn : idx.keys.len.val = idx.keys.val.length := by scalar_tac
  rw [← hn]
  simp only [routed, castInput, List.filterMap_map]
  apply cast_range_spec db.cast_infos (route idx (selected candidates) ∘ castPair) idx.keys.len counts hc
    (fun iter s => q46.scan_cast_loop2.body input db table iter s.1 s.2) _ (by intros; rfl)
  rintro next i ⟨rows, counts⟩ hi hcap hc
  dsimp only [input, CompactDb.Insts.JoblightOptimizedQ46Q46Input]
  unfold CompactDb.Insts.JoblightOptimizedQ46Q46Input.cast_row
  rw [bind_assoc_eq]
  apply bind_eq_spec (readAt_default_spec db.cast_infos i hi)
  simp only [bind_tc_ok]
  let ci := db.cast_infos.val[i.val]!
  have hskip (h : candidateOrdinal idx candidates ci.movie_id = none) :
      rows.val = rows.val ++ (route idx (selected candidates) (castPair ci)).toList := by
    simp only [route_candidate, castPair, h, Option.map_none, Option.toList_none, List.append_nil]
  change WP.spec (if ci.movie_id >= 0#i32 then _ else _) _
  split
  next hlo =>
    have hlo' : 0 ≤ ci.movie_id.val := by scalar_tac
    step with IScalar.hcast_inBounds_spec .Usize ci.movie_id (by constructor <;> scalar_tac)
      as ⟨slot, hslot⟩
    have hs : slot.val = ci.movie_id.val.toNat := by scalar_tac
    split
    next hib =>
      have hb : ci.movie_id.val.toNat < size := by
        have hlen := ht.length_eq
        scalar_tac
      step with IScalar.hcast_inBounds_spec .Usize ci.movie_id (by constructor <;> scalar_tac)
        as ⟨slot', hslot'⟩
      have he : slot' = slot := by scalar_tac
      subst slot'
      apply bind_eq_spec (readAt_default_spec table slot (by scalar_tac))
      let code := table.val[slot.val]!
      have hcode : code.val = memberCode (candidateOrdinal idx candidates ci.movie_id) := by
        simpa only [code, hs] using ht.code_eq ci.movie_id hlo' hb
      split
      next hnonzero =>
        cases ho : candidateOrdinal idx candidates ci.movie_id with
        | none =>
          rw [ho] at hcode
          change code.val = 0 at hcode
          exfalso
          have hz : code = 0#usize := UScalar.eq_of_val_eq hcode
          change (code != 0#usize) = true at hnonzero
          rw [hz] at hnonzero
          exact absurd hnonzero (by decide)
        | some o =>
          rw [ho] at hcode
          change code.val = o.val + 1 at hcode
          step as ⟨ordinal, hord⟩
          have he : ordinal = o := by
            apply UScalar.eq_of_val_eq
            change ordinal.val = code.val - 1 at hord
            omega
          subst ordinal
          have hf : (route idx (selected candidates) (castPair ci)).toList = [(o,ci.id)] := by
            simp only [route_candidate, castPair, ho, Option.map_some, Option.toList_some]
          change WP.spec _ (fun r => ∃ s' : CastState, r = cont (next, s') ∧
            s'.1.val = rows.val ++ (route idx (selected candidates) (castPair ci)).toList ∧
              OrdinalCounts s'.2 idx.keys.len.val s'.1.val)
          rw [hf]
          exact cast_push_spec rows counts _ hc hcap o (hvalid _ _ ho).2.2 ci.id next
      next hzero =>
        have hz : code = 0#usize := by
          change ¬ (code != 0#usize) = true at hzero
          exact Classical.not_not.mp (fun he => hzero (bne_iff_ne.mpr he))
        have ho : candidateOrdinal idx candidates ci.movie_id = none := by
          cases ho : candidateOrdinal idx candidates ci.movie_id with
          | none => rfl
          | some o =>
            rw [ho] at hcode
            change code.val = o.val + 1 at hcode
            have hz' : code.val = 0 := congrArg UScalar.val hz
            omega
        exact ⟨(rows, counts), rfl, hskip ho, hc⟩
    next hib =>
      have ho : candidateOrdinal idx candidates ci.movie_id = none := by
        cases ho : candidateOrdinal idx candidates ci.movie_id with
        | none => rfl
        | some o =>
          have h := (hvalid _ _ ho).2.1
          have hlen := ht.length_eq
          scalar_tac
      exact ⟨(rows, counts), rfl, hskip ho, hc⟩
  next hlo =>
    have ho : candidateOrdinal idx candidates ci.movie_id = none := by
      cases ho : candidateOrdinal idx candidates ci.movie_id with
      | none => rfl
      | some o =>
        have h := (hvalid _ _ ho).1
        scalar_tac
    exact ⟨(rows, counts), rfl, hskip ho, hc⟩

theorem scan_cast_spec (db : CompactDb) (idx : index.KeyIndex) (seed : Vec KeyRow)
    (candidates : Vec Usize) (hi : IndexRep idx seed.val)
    (hd : idx.dense = true → ∀ r ∈ seed.val, 0 ≤ r.1.val)
    (hc : candidates.val.length = idx.keys.val.length) (hn : 0 < seed.val.length) :
    q46.scan_cast input db idx candidates seed ⦃ s =>
      s.1.val = routed idx (selected candidates) (castInput db) ∧
      OrdinalCounts s.2 idx.keys.val.length s.1.val ⦄ := by
  unfold q46.scan_cast
  simp only [index.KeyIndex.len, index.KeyIndex.is_dense, bind_tc_ok]
  apply WP.spec_bind (filled_spec idx.keys.len 0#usize)
  intro counts hcounts
  have hinit := counts_empty idx.keys.len counts hcounts
  split
  next hDense =>
    rw [if_pos (by scalar_tac : seed.len > 0#usize)]
    apply bind_eq_spec (readAt_default_spec seed 0#usize (by scalar_tac))
    apply WP.spec_bind (largest_spec seed hn (hd hDense))
    intro largest ⟨hlo, hupper⟩
    step with IScalar.hcast_inBounds_spec .Usize largest (by constructor <;> scalar_tac)
      as ⟨largest', hcast⟩
    step as ⟨size, hsize⟩
    apply WP.spec_bind (filled_spec size 0#usize)
    intro table htable
    have hb (r : KeyRow) (hr : r ∈ seed.val) : 0 ≤ r.1.val ∧ r.1.val.toNat < size.val := by
      have hp := hd hDense r hr
      have hu := hupper r hr
      constructor <;> scalar_tac
    apply WP.spec_bind (membership_loop_spec idx hi.1 seed candidates hc size table htable hb)
    intro table' htable'
    have hv (key : I32) (o : Usize) (ho : candidateOrdinal idx candidates key = some o) :
        0 ≤ key.val ∧ key.val.toNat < size.val ∧ o.val < idx.keys.len.val := by
      have ho' : ordinalOf idx key = some o := by
        unfold candidateOrdinal at ho
        cases h : ordinalOf idx key <;> simp_all [Option.filter]
      have hk := (ordinalOf_some idx hi.1 key o).mp ho'
      have hm := List.mem_of_getElem? hk
      obtain ⟨id, hid⟩ := (hi.2.2 key).mp hm
      have h := hb (key,id) hid
      exact ⟨h.1, h.2, by have := (List.getElem?_eq_some_iff.mp hk).1; scalar_tac⟩
    have hrep : Membership table' size.val (fun key => memberCode (candidateOrdinal idx candidates key)) := by
      refine ⟨htable'.length_eq, ?_⟩
      intro key hlo hhi
      rw [htable'.code_eq key hlo hhi]
      unfold prefixCode
      cases ho : candidateOrdinal idx candidates key with
      | none => simp [memberCode]
      | some o =>
        have ho' : ordinalOf idx key = some o := by
          unfold candidateOrdinal at ho
          cases h : ordinalOf idx key <;> simp_all [Option.filter]
        have hk := List.mem_of_getElem? ((ordinalOf_some idx hi.1 key o).mp ho')
        obtain ⟨id, hid⟩ := (hi.2.2 key).mp hk
        rw [if_pos (List.mem_map_of_mem hid)]
    change _ ⦃ _ ⦄
    simpa only [input, CompactDb.Insts.JoblightOptimizedQ46Q46Input,
      CompactDb.Insts.JoblightOptimizedQ46Q46Input.cast_len, bind_tc_ok] using
      cast_dense_loop_spec db idx candidates counts table' size.val hinit hrep hv
  next _ =>
    change _ ⦃ _ ⦄
    simpa only [input, CompactDb.Insts.JoblightOptimizedQ46Q46Input,
      CompactDb.Insts.JoblightOptimizedQ46Q46Input.cast_len, bind_tc_ok] using
      cast_sparse_spec db idx hi.1 candidates counts hc hinit

end JoblightCompactRowQ46_optimized
