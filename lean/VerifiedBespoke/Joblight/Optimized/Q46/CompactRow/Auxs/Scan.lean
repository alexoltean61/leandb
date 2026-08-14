import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Emit
import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Spec

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_optimized_compact_q46.optimized joblight_optimized_compact_q46.optimized.compact.q46

namespace JoblightCompactRowQ46_optimized

set_option maxHeartbeats 1400000

local instance : Inhabited MovieInfo := ⟨⟨0#i32, 0#i32, 0#i32⟩⟩
local instance : Inhabited compact.q46.Title := ⟨⟨0#i32, 0#i32⟩⟩
local instance : Inhabited CastInfo := ⟨⟨0#i32, 0#i32⟩⟩

abbrev input := CompactDb.Insts.JoblightOptimizedQ46Q46Input

def titlePair (t : compact.q46.Title) : Option KeyRow :=
  if t.production_year > 2008#i32 ∧ t.production_year < 2014#i32 then some (t.id, t.id) else none

def infoPair (kind : I32) (mi : MovieInfo) : Option KeyRow :=
  if mi.info_type_id = kind then some (mi.movie_id, mi.id) else none

def castPair (ci : CastInfo) : KeyRow := (ci.movie_id, ci.id)

def titleInput (db : CompactDb) : List KeyRow := db.titles.val.filterMap titlePair
def infoInput (db : CompactDb) : List KeyRow := db.movie_infos.val.filterMap (infoPair 3#i32)
def seedInput (db : CompactDb) : List KeyRow := db.movie_info_idxs.val.filterMap (infoPair 101#i32)
def castInput (db : CompactDb) : List KeyRow := db.cast_infos.val.map castPair

theorem scan_seed_spec (db : CompactDb) :
    q46.scan_2 101#i32 input db ⦃ rows => rows.val = seedInput db ⦄ := by
  unfold q46.scan_2 q46.scan_2_loop
  simp only [input, CompactDb.Insts.JoblightOptimizedQ46Q46Input,
    CompactDb.Insts.JoblightOptimizedQ46Q46Input.movie_info_idx_len, bind_tc_ok]
  let f := fun i : Nat => (infoPair 101#i32 db.movie_info_idxs.val[i]!).toList
  have heq : rangeOutputs f 0 db.movie_info_idxs.len.val = seedInput db := by
    have h := rangeOutputs_values db.movie_info_idxs.val
      (fun mi => (infoPair 101#i32 mi).toList) (lo := 0) (hi := db.movie_info_idxs.len.val)
      (Nat.zero_le _) (by scalar_tac)
    have hlen : db.movie_info_idxs.len.val = db.movie_info_idxs.val.length := by scalar_tac
    simpa [f, seedInput, hlen, List.filterMap_eq_flatMap_toList] using h
  have hcap : (rangeOutputs f 0 db.movie_info_idxs.len.val).length ≤ Usize.max :=
    heq ▸ (List.length_filterMap_le _ _).trans db.movie_info_idxs.property
  apply WP.spec_mono (rangeAppend_spec 0#usize db.movie_info_idxs.len (Vec.new KeyRow) f
    (q46.scan_2_loop.body 101#i32 input db) id _ (by intros; rfl)
    (by scalar_tac) (by simpa using hcap) ?_)
  · rintro _ ⟨rows, rfl, hrows⟩
    exact hrows.trans heq
  · intro next i rows _ hi hsize
    change WP.spec (do
      let (key, id, kind) ← CompactDb.Insts.JoblightOptimizedQ46Q46Input.movie_info_idx_row db i
      if kind = 101#i32 then
        let rows' ← Vec.push rows (key, id)
        ok (cont (next, rows'))
      else ok (cont (next, rows))) _
    unfold CompactDb.Insts.JoblightOptimizedQ46Q46Input.movie_info_idx_row
    rw [bind_assoc_eq]
    apply bind_eq_spec (readAt_default_spec db.movie_info_idxs i (by scalar_tac))
    let mi := db.movie_info_idxs.val[i.val]!
    simp only [bind_tc_ok]
    change WP.spec (if mi.info_type_id = 101#i32 then _ else _) _
    split
    next hkind =>
      have hf : f i.val = [(mi.movie_id, mi.id)] := by
        change (infoPair 101#i32 mi).toList = _
        simp only [infoPair, if_pos hkind, Option.toList_some]
      rw [hf] at hsize
      have hlt : rows.val.length < Usize.max := by simpa using hsize
      step as ⟨rows', hrows⟩
      exact ⟨rows', rfl, hrows.trans (by rw [hf])⟩
    next hkind =>
      refine ⟨rows, rfl, ?_⟩
      change rows.val = rows.val ++ (infoPair 101#i32 mi).toList
      simp only [infoPair, if_neg hkind, Option.toList_none, List.append_nil]


abbrev OrdinalRow := Usize × I32

def ordinalOf (idx : index.KeyIndex) (key : I32) : Option Usize :=
  match index.KeyIndex.lookup idx key with
  | .ok ordinal => ordinal
  | _ => none

theorem lookup_ordinal_spec (idx : index.KeyIndex) (h : LookupRep idx) (key : I32) :
    index.KeyIndex.lookup idx key ⦃ r => r = ordinalOf idx key ⦄ := by
  obtain ⟨r, hr, _⟩ := WP.spec_imp_exists (h key)
  simp [ordinalOf, hr]

theorem ordinalOf_some (idx : index.KeyIndex) (h : LookupRep idx) (key : I32) (o : Usize) :
    ordinalOf idx key = some o ↔ idx.keys.val[o.val]? = some key := by
  obtain ⟨r, hr, _, he⟩ := WP.spec_imp_exists (h key)
  simpa [ordinalOf, hr] using he o

structure OrdinalCounts (counts : Vec Usize) (n : Nat) (rows : List OrdinalRow) : Prop where
  length_eq : counts.val.length = n
  count_eq : ∀ o : Usize, o.val < n →
    counts.val[o.val]!.val = (payloads rows o).length

theorem counts_empty (n : Usize) (counts : Vec Usize)
    (h : counts.val = List.replicate n.val 0#usize) : OrdinalCounts counts n.val [] := by
  refine ⟨by simp [h], ?_⟩
  intro o ho
  have hg : (List.replicate n.val 0#usize)[o.val]? = some 0#usize := by
    simp [ho]
  simp only [h, List.getElem!_of_getElem? hg, payloads, List.filterMap_nil, List.length_nil]
  rfl

theorem counts_append (counts : Vec Usize) (n : Nat) (rows : List OrdinalRow)
    (h : OrdinalCounts counts n rows) (o : Usize) (p : I32) (ho : o.val < n)
    (counts' : Vec Usize) (count : Usize)
    (hs : counts'.val = counts.val.set o.val count)
    (hc : count.val = (payloads rows o).length + 1) :
    OrdinalCounts counts' n (rows ++ [(o,p)]) := by
  refine ⟨by simp [hs, h.length_eq], ?_⟩
  intro j hj
  rw [payloads_append_row, hs]
  by_cases e : o = j
  · subst j
    have hg : (counts.val.set o.val count)[o.val]? = some count := by
      rw [List.getElem?_set]
      simp [h.length_eq, ho]
    simp [List.getElem!_of_getElem? hg, hc]
  · have ev : o.val ≠ j.val := fun ee => e (by scalar_tac)
    have hg : (counts.val.set o.val count)[j.val]? = counts.val[j.val]? := by
      simp [ev]
    have hj0 : j.val < counts.val.length := h.length_eq ▸ hj
    have he : (counts.val.set o.val count)[j.val]! = counts.val[j.val]! := by
      rw [List.getElem!_of_getElem? (hg.trans (List.getElem?_eq_getElem hj0)),
        getElem!_pos counts.val j.val hj0]
    simpa [he, e] using h.count_eq j hj

structure MatchedRep (m : q46.MatchedRows) (n : Nat) (rows : List OrdinalRow) : Prop where
  rows_eq : m.rows.val = rows
  counts : OrdinalCounts m.counts n rows
  key_le : m.keys.val ≤ rows.length
  key_zero : m.keys.val = 0 ↔ rows = []

theorem matched_new_spec (n : Usize) :
    q46.MatchedRows.new n ⦃ m => MatchedRep m n.val [] ⦄ := by
  unfold q46.MatchedRows.new
  apply WP.spec_bind (filled_spec n 0#usize)
  intro counts hcounts
  exact ⟨rfl, counts_empty n counts hcounts, by scalar_tac, by simp⟩

private theorem matched_push_finish (m : q46.MatchedRows) (n : Nat) (o : Usize) (p : I32)
    (hm : MatchedRep m n m.rows.val) (ho : o.val < n) (hcap : m.rows.val.length < Usize.max)
    (keys : Usize) (hkeys : keys.val ≤ m.rows.val.length + 1) (hpos : 0 < keys.val) :
    (do
      let count ← m.counts.val[o.val]! + 1#usize
      let (_, back) ← Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) m.counts o
      let rows ← Vec.push m.rows (o, p)
      ok (⟨rows, back count, keys⟩ : q46.MatchedRows))
      ⦃ r => MatchedRep r n (m.rows.val ++ [(o,p)]) ⦄ := by
  have hc := hm.counts.count_eq o ho
  have hb := payloads_length_le m.rows.val o
  have hidx : o.val < m.counts.val.length := hm.counts.length_eq ▸ ho
  step as ⟨count, hcount⟩
  step as ⟨prev, back, hprev, hback⟩
  step as ⟨rows, hrows⟩
  refine ⟨hrows, ?_, by simpa using hkeys, by simp [Nat.ne_of_gt hpos]⟩
  apply counts_append m.counts n m.rows.val hm.counts o p ho _ count
  · rw [hback]
    rfl
  · omega

theorem matched_push_spec (m : q46.MatchedRows) (n : Nat) (rows : List OrdinalRow)
    (hm : MatchedRep m n rows) (o : Usize) (p : I32) (ho : o.val < n)
    (hcap : rows.length < Usize.max) :
    q46.MatchedRows.push m o p ⦃ r => MatchedRep r n (rows ++ [(o,p)]) ⦄ := by
  have he := hm.rows_eq
  subst rows
  unfold q46.MatchedRows.push
  apply bind_eq_spec (readAt_default_spec m.counts o (hm.counts.length_eq ▸ ho))
  split
  next hz =>
    have hb := hm.key_le
    step as ⟨keys, hkeys⟩
    exact matched_push_finish m n o p hm ho hcap keys (by omega) (by omega)
  next hz =>
    apply matched_push_finish m n o p hm ho hcap
    · have := hm.key_le
      omega
    · have hc := hm.counts.count_eq o ho
      have hn : m.rows.val ≠ [] := by
        intro he
        rw [he] at hc
        change (m.counts.val[o.val]!).val = 0 at hc
        apply hz
        scalar_tac
      have hk : m.keys.val ≠ 0 := fun hz' => hn (hm.key_zero.mp hz')
      omega


def route (idx : index.KeyIndex) (keep : Usize → Bool) (row : KeyRow) : Option OrdinalRow :=
  match ordinalOf idx row.1 with
  | none => none
  | some o => if keep o then some (o, row.2) else none

def routed (idx : index.KeyIndex) (keep : Usize → Bool) (rows : List KeyRow) : List OrdinalRow :=
  rows.filterMap (route idx keep)

def selected (counts : Vec Usize) (o : Usize) : Bool :=
  (counts.val[o.val]! != 0#usize)

private theorem matched_range_spec {α : Type} [Inhabited α]
    (source : Vec α) (f : α → Option OrdinalRow)
    (n : Usize) (init : q46.MatchedRows) (hinit : MatchedRep init n.val [])
    (body : Range → q46.MatchedRows → Result (ControlFlow (Range × q46.MatchedRows) q46.MatchedRows))
    (visit : Range → Usize → q46.MatchedRows →
      Result (ControlFlow (Range × q46.MatchedRows) q46.MatchedRows))
    (hbody : ∀ iter m, body iter m = do
      let (o, iter') ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
      match o with
      | none => ok (done m)
      | some i => visit iter' i m)
    (hvisit : ∀ next i m rows, i.val < source.val.length → rows.length < Usize.max →
      MatchedRep m n.val rows → visit next i m ⦃ r =>
        ∃ m', r = cont (next, m') ∧
          MatchedRep m' n.val (rows ++ (f source.val[i.val]!).toList) ⦄) :
    loop (fun (iter, m) => body iter m) ({start := 0#usize, «end» := source.len}, init)
      ⦃ m => MatchedRep m n.val (source.val.filterMap f) ⦄ := by
  apply WP.spec_mono (rangeLoop_spec 0#usize source.len init body id visit
    (fun i m => MatchedRep m n.val ((source.val.take i).filterMap f)) hbody
    (by scalar_tac) (by simpa using hinit) ?_)
  · rintro _ ⟨m, rfl, hm⟩
    have hlen : source.len.val = source.val.length := by scalar_tac
    simpa only [id_eq, hlen, List.take_length] using hm
  · intro next i m _ hi hm
    have hi' : i.val < source.val.length := by scalar_tac
    have hprefix : ((source.val.take i.val).filterMap f).length < Usize.max := by
      have h := (List.length_filterMap_le f (source.val.take i.val)).trans
        (List.length_take_le i.val source.val)
      have hmax := source.property
      omega
    apply WP.spec_mono (hvisit next i m _ hi' hprefix hm)
    rintro _ ⟨m', rfl, hm'⟩
    refine ⟨m', rfl, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hi', List.filterMap_append]
    rw [getElem!_pos source.val i.val hi'] at hm'
    cases hf : f source.val[i.val] <;> simpa [hf] using hm'

private theorem route_append_spec (idx : index.KeyIndex) (hl : LookupRep idx)
    (keep : Usize → Bool) (key id : I32) (m : q46.MatchedRows) (rows : List OrdinalRow)
    (hm : MatchedRep m idx.keys.val.length rows) (hcap : rows.length < Usize.max)
    (next : Range) (accept : Usize → Result Bool)
    (ha : ∀ o, idx.keys.val[o.val]? = some key → accept o ⦃ b => b = keep o ⦄) :
    (do
      let found ← index.KeyIndex.lookup idx key
      match found with
      | none => ok (cont (β := q46.MatchedRows) (next, m))
      | some o =>
        let accepted ← accept o
        if accepted then
          let m' ← q46.MatchedRows.push m o id
          ok (cont (next, m'))
        else ok (cont (next, m)))
      ⦃ r => ∃ m', r = cont (next, m') ∧
        MatchedRep m' idx.keys.val.length (rows ++ (route idx keep (key,id)).toList) ⦄ := by
  apply bind_eq_spec (lookup_ordinal_spec idx hl key)
  cases ho : ordinalOf idx key with
  | none =>
    exact ⟨m, rfl, by simpa [route, ho] using hm⟩
  | some o =>
    have hkey := (ordinalOf_some idx hl key o).mp ho
    have hb := (List.getElem?_eq_some_iff.mp hkey).1
    apply bind_eq_spec (ha o hkey)
    cases hk : keep o with
    | false => exact ⟨m, rfl, by simpa [route, ho, hk] using hm⟩
    | true =>
      apply WP.spec_bind (matched_push_spec m _ rows hm o id hb hcap)
      intro m' hm'
      exact ⟨m', rfl, by simpa [route, ho, hk] using hm'⟩

theorem scan_title_spec (db : CompactDb) (idx : index.KeyIndex) (hl : LookupRep idx) :
    q46.scan_title 2008#i32 2014#i32 input db idx ⦃ m =>
      MatchedRep m idx.keys.val.length (routed idx (fun _ => true) (titleInput db)) ⦄ := by
  unfold q46.scan_title
  simp only [index.KeyIndex.len, input, CompactDb.Insts.JoblightOptimizedQ46Q46Input,
    CompactDb.Insts.JoblightOptimizedQ46Q46Input.title_len, bind_tc_ok]
  apply WP.spec_bind (matched_new_spec idx.keys.len)
  intro m hm
  unfold q46.scan_title_loop
  have hlen : idx.keys.len.val = idx.keys.val.length := by scalar_tac
  rw [← hlen]
  simp only [titleInput, routed, List.filterMap_filterMap]
  apply matched_range_spec db.titles (fun t => (titlePair t).bind (route idx (fun _ => true)))
    idx.keys.len m hm (q46.scan_title_loop.body 2008#i32 2014#i32 input db idx) _ (by intros; rfl)
  intro next i m rows hi hcap hm
  dsimp only [input, CompactDb.Insts.JoblightOptimizedQ46Q46Input]
  unfold CompactDb.Insts.JoblightOptimizedQ46Q46Input.title_row
  rw [bind_assoc_eq]
  apply bind_eq_spec (readAt_default_spec db.titles i hi)
  simp only [bind_tc_ok]
  let t := db.titles.val[i.val]!
  change WP.spec (if t.production_year > 2008#i32 then _ else _) _
  split
  next hlo =>
    change WP.spec (if t.production_year < 2014#i32 then _ else _) _
    split
    next hhi =>
      have hp : titlePair t = some (t.id,t.id) := by
        unfold titlePair
        exact if_pos ⟨hlo,hhi⟩
      change WP.spec _ (fun r => ∃ m', r = cont (next,m') ∧
        MatchedRep m' idx.keys.len.val
          (rows ++ ((titlePair t).bind (route idx (fun _ => true))).toList))
      rw [hp]
      have h := route_append_spec idx hl (fun _ => true) t.id t.id m rows (hlen ▸ hm) hcap next
        (fun _ => ok true) (by intros; rfl)
      rw [← hlen] at h
      exact h
    next hhi =>
      have hp : titlePair t = none := by
        unfold titlePair
        exact if_neg (fun h => hhi h.2)
      exact ⟨m, rfl, by simpa only [show titlePair db.titles.val[i.val]! = none from hp,
        Option.bind, Option.toList_none, List.append_nil] using hm⟩
  next hlo =>
    have hp : titlePair t = none := by
      unfold titlePair
      exact if_neg (fun h => hlo h.1)
    exact ⟨m, rfl, by simpa only [show titlePair db.titles.val[i.val]! = none from hp,
      Option.bind, Option.toList_none, List.append_nil] using hm⟩


theorem scan_info_spec (db : CompactDb) (idx : index.KeyIndex) (hl : LookupRep idx)
    (counts : Vec Usize) (hc : counts.val.length = idx.keys.val.length) :
    q46.scan_movie_info 3#i32 input db idx counts ⦃ m =>
      MatchedRep m idx.keys.val.length (routed idx (selected counts) (infoInput db)) ⦄ := by
  unfold q46.scan_movie_info
  simp only [index.KeyIndex.len, input, CompactDb.Insts.JoblightOptimizedQ46Q46Input,
    CompactDb.Insts.JoblightOptimizedQ46Q46Input.movie_info_len, bind_tc_ok]
  apply WP.spec_bind (matched_new_spec idx.keys.len)
  intro m hm
  unfold q46.scan_movie_info_loop
  have hlen : idx.keys.len.val = idx.keys.val.length := by scalar_tac
  rw [← hlen]
  simp only [infoInput, routed, List.filterMap_filterMap]
  apply matched_range_spec db.movie_infos (fun mi => (infoPair 3#i32 mi).bind (route idx (selected counts)))
    idx.keys.len m hm (q46.scan_movie_info_loop.body 3#i32 input db idx counts) _ (by intros; rfl)
  intro next i m rows hi hcap hm
  dsimp only [input, CompactDb.Insts.JoblightOptimizedQ46Q46Input]
  unfold CompactDb.Insts.JoblightOptimizedQ46Q46Input.movie_info_row
  rw [bind_assoc_eq]
  apply bind_eq_spec (readAt_default_spec db.movie_infos i hi)
  simp only [bind_tc_ok]
  let mi := db.movie_infos.val[i.val]!
  change WP.spec (if mi.info_type_id = 3#i32 then _ else _) _
  split
  next ht =>
    have hp : infoPair 3#i32 mi = some (mi.movie_id,mi.id) := by simp only [infoPair, if_pos ht]
    change WP.spec _ (fun r => ∃ m', r = cont (next,m') ∧
      MatchedRep m' idx.keys.len.val
        (rows ++ ((infoPair 3#i32 mi).bind (route idx (selected counts))).toList))
    rw [hp]
    rw [Option.bind_some]
    apply bind_eq_spec (lookup_ordinal_spec idx hl mi.movie_id)
    cases ho : ordinalOf idx mi.movie_id with
    | none =>
      exact ⟨m, rfl, by simpa only [route, ho, Option.bind, Option.toList_none, List.append_nil]
        using hm⟩
    | some o =>
      have hb := (List.getElem?_eq_some_iff.mp ((ordinalOf_some idx hl mi.movie_id o).mp ho)).1
      apply bind_eq_spec (readAt_default_spec counts o (hc ▸ hb))
      split
      next hsel =>
        have hs : selected counts o = true := hsel
        apply WP.spec_bind (matched_push_spec m _ rows hm o mi.id (by omega) hcap)
        intro m' hm'
        exact ⟨m', rfl, by simpa only [route, ho, Option.bind, hs, if_true, Option.toList_some]
          using hm'⟩
      next hsel =>
        have hs : selected counts o = false := Bool.eq_false_of_not_eq_true hsel
        exact ⟨m, rfl, by simpa only [route, ho, Option.bind, hs, Bool.false_eq_true,
          if_false, Option.toList_none, List.append_nil] using hm⟩
  next ht =>
    have hp : infoPair 3#i32 mi = none := by simp only [infoPair, if_neg ht]
    exact ⟨m, rfl, by simpa only [show infoPair 3#i32 db.movie_infos.val[i.val]! = none from hp,
      Option.bind, Option.toList_none, List.append_nil] using hm⟩

end JoblightCompactRowQ46_optimized
