import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Auxs.Groups
import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Auxs.Range

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_optimized_compact_q61.optimized
open joblight_optimized_compact_q61.optimized.compact.q61 (MovieInfo CompactDb)

namespace JoblightCompactRowQ61_optimized

set_option maxHeartbeats 1500000

def titlePair (id : I32) : KeyRow := (id, id)

def infoPair (kind : I32) (row : MovieInfo) : List KeyRow :=
  if row.info_type_id = kind then [(row.movie_id, row.id)] else []

theorem infoPair_length (kind : I32) (row : MovieInfo) :
    (infoPair kind row).length ≤ 1 := by
  simp only [infoPair]
  split <;> simp

theorem info_pairs_spec (source : Vec MovieInfo) :
    q61.execute_loop0 {start := 0#usize, «end» := source.len} source (Vec.new KeyRow)
      ⦃ rows => rows.val = source.val.flatMap (infoPair 100#i32) ⦄ := by
  unfold q61.execute_loop0
  apply WP.spec_mono (rangeLoop_spec 0#usize source.len (Vec.new KeyRow)
    (q61.execute_loop0.body source) id _ (fun i (res : Vec KeyRow) =>
      res.val = (source.val.take i).flatMap (infoPair 100#i32)) (by intros; rfl)
    (by scalar_tac) (by simp) ?_)
  · rintro out ⟨_, rfl, h⟩
    simpa using h
  · intro iter i out _ hi hout
    simp only [Vec.len] at hi
    simp only [Vec.index_slice_index]
    step as ⟨row, hrow⟩
    have htake : source.val.take (i.val + 1) = source.val.take i.val ++ [row] := by
      rw [List.take_add_one]
      have hi' : i.val < source.val.length := by scalar_tac
      simp [List.getElem?_eq_getElem hi', hrow]
    have hcap : out.val.length < Usize.max := by
      have hl : ∀ xs : List MovieInfo, (xs.flatMap (infoPair 100#i32)).length ≤ xs.length := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have := infoPair_length 100#i32 x
          omega
      rw [hout]
      have hlen := hl (source.val.take i.val)
      have hmax := source.property
      simp only [List.length_take] at hlen
      change i.val < source.val.length at hi
      omega
    split
    next h =>
      step as ⟨res, hres⟩
      exact ⟨res, rfl, by simp [hres, hout, htake, infoPair, h]⟩
    next h =>
      exact ⟨out, rfl, by simp [hout, htake, infoPair, h]⟩

/-- The stage vector records one logical stage number per index key. -/
def StagesRep (c : q61.Candidates) (idx : index.KeyIndex) (levels : I32 → Nat) : Prop :=
  c.index = idx ∧ c.stages.val.map (fun u => u.val) = idx.keys.val.map levels

theorem stages_length {c idx levels} (h : StagesRep c idx levels) :
    c.stages.val.length = idx.keys.val.length := by
  simpa only [List.length_map] using congrArg List.length h.2

theorem stages_get {c idx levels} (h : StagesRep c idx levels) {i : Nat} {key : I32}
    (hk : idx.keys.val[i]? = some key) :
    ∃ s : Usize, c.stages.val[i]? = some s ∧ s.val = levels key := by
  have hh := congrArg (fun xs : List Nat => xs[i]?) h.2
  simp only [List.getElem?_map, hk, Option.map_some] at hh
  cases hs : c.stages.val[i]? with
  | none => simp [hs] at hh
  | some s => exact ⟨s, rfl, by simpa [hs] using hh⟩

theorem stages_zero (idx : index.KeyIndex) (stages : Vec Usize)
    (h : stages.val = List.replicate idx.keys.val.length 0#usize) :
    StagesRep ⟨idx, stages⟩ idx (fun _ => 0) := by
  refine ⟨rfl, ?_⟩
  simp [h]

private theorem stages_set {c idx levels} (h : StagesRep c idx levels)
    (hn : idx.keys.val.Nodup) {i : Nat} {key : I32} (hk : idx.keys.val[i]? = some key)
    (v : Usize) (stages : Vec Usize) (hs : stages.val = c.stages.val.set i v) :
    StagesRep { c with stages := stages } idx (fun k => if k = key then v.val else levels k) := by
  refine ⟨h.1, ?_⟩
  dsimp only
  rw [hs, List.map_set, h.2]
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map]
  by_cases hj : j = i
  · subst j
    rw [List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.mp hk).1)]
    simp [hk]
  · rw [List.getElem?_set_ne (Ne.symm hj)]
    simp only [List.getElem?_map]
    cases hkey : idx.keys.val[j]? with
    | none => rfl
    | some k =>
      have hne : k ≠ key := by
        intro he
        subst k
        exact hj ((List.getElem?_inj (List.getElem?_eq_some_iff.mp hkey).1 hn).mp (hkey.trans hk.symm))
      simp [hne]

/-- A retained row updates exactly its key's stage and appends one payload. -/
theorem retain_spec (c : q61.Candidates) (idx : index.KeyIndex) (levels : I32 → Nat)
    (hc : StagesRep c idx levels) (lookup : LookupRep idx) (hn : idx.keys.val.Nodup)
    (stage : Usize) (hstage : 0 < stage.val) (row : KeyRow) (rows : Vec KeyRow)
    (hcap : rows.val.length < Usize.max) :
    c.retain stage row.1 row.2 rows ⦃ res =>
      if row.1 ∈ idx.keys.val ∧ stage.val - 1 ≤ levels row.1 then
        StagesRep res.1 idx (fun key => if key = row.1 then stage.val else levels key) ∧
        res.2.val = rows.val ++ [row]
      else res = (c, rows) ⦄ := by
  unfold q61.Candidates.retain
  rw [hc.1]
  apply WP.spec_bind (lookup row.1)
  intro found hf
  cases found with
  | none =>
    simp [WP.spec_ok, hf.1.mp rfl]
  | some i =>
    have hi := (hf.2 i).mp rfl
    have hm := List.mem_of_getElem? hi
    obtain ⟨mark, hmark, hmval⟩ := stages_get hc hi
    have hbound := (List.getElem?_eq_some_iff.mp hmark).1
    simp only [Vec.index_slice_index]
    step as ⟨s, hs⟩
    have he : s = mark := by grind
    step as ⟨prev, hprev⟩
    split
    next h =>
      have hle : stage.val - 1 ≤ levels row.1 := by scalar_tac
      simp only [hm, hle, and_self, if_true]
      step as ⟨old, back, hold, hback⟩
      step as ⟨out, hout⟩
      refine ⟨?_, by simpa using hout⟩
      simpa only [hc.1] using stages_set hc hn hi stage (back stage) (by rw [hback]; rfl)
    next h =>
      have hlt : ¬ stage.val - 1 ≤ levels row.1 := by scalar_tac
      simp [WP.spec_ok, hlt]


def hasKey (rows : List KeyRow) (key : I32) : Prop :=
  key ∈ rows.map Prod.fst

instance (rows : List KeyRow) (key : I32) : Decidable (hasKey rows key) :=
  inferInstanceAs (Decidable (key ∈ rows.map Prod.fst))

def eligible (idx : index.KeyIndex) (levels : I32 → Nat) (stage : Usize) (key : I32) : Prop :=
  key ∈ idx.keys.val ∧ stage.val - 1 ≤ levels key

instance (idx : index.KeyIndex) (levels : I32 → Nat) (stage : Usize) (key : I32) :
    Decidable (eligible idx levels stage key) := inferInstanceAs (Decidable (_ ∧ _))

structure ScanResult (idx : index.KeyIndex) (levels : I32 → Nat) (stage : Usize)
    (rows : List KeyRow) (c : q61.Candidates) (out : Vec KeyRow) : Prop where
  rows_eq : out.val = rows
  screened : ∀ row ∈ rows, eligible idx levels stage row.1
  stages : StagesRep c idx (fun key => if key ∈ rows.map Prod.fst then stage.val else levels key)

theorem scanResult_empty {idx levels stage c} (hc : StagesRep c idx levels) :
    ScanResult idx levels stage [] c (Vec.new KeyRow) :=
  ⟨rfl, by simp, by simpa using hc⟩

private theorem scan_skip {idx levels stage rows c out}
    (h : ScanResult idx levels stage rows c out) :
    ScanResult idx levels stage (rows ++ []) c out := by
  simpa using h

private theorem scan_retain {idx levels stage rows c out} (row : KeyRow)
    (h : ScanResult idx levels stage rows c out) (lookup : LookupRep idx)
    (hn : idx.keys.val.Nodup) (hstage : 0 < stage.val) (hcap : out.val.length < Usize.max) :
    c.retain stage row.1 row.2 out ⦃ r =>
      ScanResult idx levels stage
        (rows ++ if eligible idx levels stage row.1 then [row] else []) r.1 r.2 ⦄ := by
  apply WP.spec_mono (retain_spec c idx _ h.stages lookup hn stage hstage row out hcap)
  intro r hr
  have htest : (row.1 ∈ idx.keys.val ∧
      stage.val - 1 ≤ (if row.1 ∈ rows.map Prod.fst then stage.val else levels row.1)) ↔
      eligible idx levels stage row.1 := by
    by_cases hm : row.1 ∈ rows.map Prod.fst
    · obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
      have hel := h.screened x hx
      rw [he] at hel
      exact iff_of_true (by simp [hm, hel.1]) hel
    · simp [hm, eligible]
  by_cases hel : eligible idx levels stage row.1
  · rw [if_pos (htest.mpr hel)] at hr
    rw [if_pos hel]
    refine ⟨hr.2.trans (by rw [h.rows_eq]), ?_, ?_⟩
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h.screened x hx
      · exact hel
    · have he : (fun key => if key = row.1 then stage.val else
          if key ∈ rows.map Prod.fst then stage.val else levels key) =
          (fun key => if key ∈ (rows ++ [row]).map Prod.fst then stage.val else levels key) := by
        funext key
        have hm : key ∈ (rows ++ [row]).map Prod.fst ↔
            key ∈ rows.map Prod.fst ∨ key = row.1 := by
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
            List.mem_singleton]
        by_cases hk : key = row.1
        · rw [if_pos hk, if_pos (hm.mpr (Or.inr hk))]
        · rw [if_neg hk]
          by_cases hp : key ∈ rows.map Prod.fst
          · rw [if_pos hp, if_pos (hm.mpr (Or.inl hp))]
          · rw [if_neg hp, if_neg (fun hz => (hm.mp hz).elim hp hk)]
      rw [← he]
      exact hr.1
  · rw [if_neg (fun ht => hel (htest.mp ht))] at hr
    rw [if_neg hel, hr]
    exact scan_skip h

def screen (idx : index.KeyIndex) (levels : I32 → Nat) (stage : Usize)
    (rows : List KeyRow) : List KeyRow :=
  rows.filter (fun row => decide (eligible idx levels stage row.1))

private def scanVisit {α β : Type} (source : Vec α) (project : α → Option KeyRow)
    (stage : Usize) (iter : Range) (i : Usize) (state : q61.Candidates × Vec KeyRow) :
    Result (ControlFlow (Range × q61.Candidates × Vec KeyRow) β) := do
  let item ← Vec.index (core.slice.index.SliceIndexUsizeSlice α) source i
  match project item with
  | none => ok (cont (iter, state))
  | some row =>
    let next ← state.1.retain stage row.1 row.2 state.2
    ok (cont (iter, next))

theorem scan_spec {α β : Type} (source : Vec α) (project : α → Option KeyRow)
    (init : q61.Candidates) (idx : index.KeyIndex) (levels : I32 → Nat) (stage : Usize)
    (hstage : 0 < stage.val) (hinit : StagesRep init idx levels)
    (lookup : LookupRep idx) (hn : idx.keys.val.Nodup)
    (body : Range → q61.Candidates × Vec KeyRow →
      Result (ControlFlow (Range × q61.Candidates × Vec KeyRow) β))
    (finish : q61.Candidates × Vec KeyRow → β)
    (hbody : ∀ iter s, body iter s = do
      let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
      match o with
      | none => ok (done (finish s))
      | some i => scanVisit source project stage iter1 i s) :
    loop (fun (iter, s) => body iter s) ({start := 0#usize, «end» := source.len}, init, Vec.new KeyRow)
      ⦃ result => ∃ c out, result = finish (c, out) ∧
        ScanResult idx levels stage (screen idx levels stage (source.val.filterMap project)) c out ⦄ := by
  apply WP.spec_mono (rangeLoop_spec 0#usize source.len (init, Vec.new KeyRow)
    body finish (scanVisit source project stage)
    (fun i s => ScanResult idx levels stage
      (screen idx levels stage ((source.val.take i).filterMap project)) s.1 s.2)
    hbody (by scalar_tac) (by simpa [screen] using scanResult_empty (stage := stage) hinit) ?_)
  · rintro _ ⟨⟨c, out⟩, rfl, h⟩
    exact ⟨c, out, rfl, by simpa using h⟩
  · rintro iter i ⟨c, out⟩ _ hi h
    change i.val < source.val.length at hi
    unfold scanVisit
    simp only [Vec.index_slice_index]
    step as ⟨item, hitem⟩
    have htake : source.val.take (i.val + 1) = source.val.take i.val ++ [item] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi]
      simp [hitem]
    have hcap : out.val.length < Usize.max := by
      have hlen := (List.length_filter_le (fun row => decide (eligible idx levels stage row.1))
        ((source.val.take i.val).filterMap project)).trans
        (List.length_filterMap_le project (source.val.take i.val))
      have hmax := source.property
      rw [h.rows_eq]
      simp only [List.length_take] at hlen
      change (screen idx levels stage ((source.val.take i.val).filterMap project)).length ≤ _ at hlen
      omega
    simp only [htake, List.filterMap_append, screen, List.filter_append]
    cases he : project item with
    | none =>
      exact ⟨(c, out), rfl, by simpa [screen, he] using h⟩
    | some row =>
      apply WP.spec_bind (scan_retain row h lookup hn hstage hcap)
      intro r hr
      exact ⟨r, rfl, by simpa [screen, he, List.filter_cons] using hr⟩

theorem titles_scan_spec (source : Vec I32) (c : q61.Candidates) (idx : index.KeyIndex)
    (h : StagesRep c idx (fun _ => 0)) (lookup : LookupRep idx) (hn : idx.keys.val.Nodup) :
    q61.execute_loop1 {start := 0#usize, «end» := source.len} source c (Vec.new KeyRow)
      ⦃ r => ScanResult idx (fun _ => 0) 1#usize
        (screen idx (fun _ => 0) 1#usize (source.val.map titlePair)) r.1 r.2 ⦄ := by
  unfold q61.execute_loop1
  apply WP.spec_mono (scan_spec source (some ∘ titlePair) c idx _ 1#usize
    (by scalar_tac) h lookup hn (fun iter s => q61.execute_loop1.body source iter s.1 s.2) id
    (by intro iter s; cases s; rfl))
  rintro _ ⟨c', out, rfl, hr⟩
  simpa only [id_eq, List.filterMap_eq_map] using hr

def projectInfo (kind : I32) (row : MovieInfo) : Option KeyRow :=
  if row.info_type_id = kind then some (row.movie_id, row.id) else none

theorem info_scan_spec (source : Vec MovieInfo) (c : q61.Candidates) (idx : index.KeyIndex)
    (levels : I32 → Nat) (h : StagesRep c idx levels)
    (lookup : LookupRep idx) (hn : idx.keys.val.Nodup) :
    q61.execute_loop2 {start := 0#usize, «end» := source.len} source c (Vec.new KeyRow)
      ⦃ r => ScanResult idx levels 2#usize
        (screen idx levels 2#usize (source.val.filterMap (projectInfo 3#i32))) r.1 r.2 ⦄ := by
  unfold q61.execute_loop2
  apply WP.spec_mono (scan_spec source (projectInfo 3#i32) c idx levels 2#usize
    (by scalar_tac) h lookup hn (fun iter s => q61.execute_loop2.body source iter s.1 s.2) id ?_)
  · rintro _ ⟨c', out, rfl, hr⟩
    exact hr
  · rintro iter ⟨c', out⟩
    unfold q61.execute_loop2.body
    apply congrArg (fun f => _ >>= f)
    funext pair
    rcases pair with ⟨o, iter1⟩
    cases o with
    | none => rfl
    | some i =>
      unfold scanVisit
      apply congrArg (fun f => _ >>= f)
      funext row
      by_cases he : row.info_type_id = 3#i32 <;> simp [projectInfo, he]

theorem pairs_scan_spec (source : Vec KeyRow) (c : q61.Candidates) (idx : index.KeyIndex)
    (levels : I32 → Nat) (stage : Usize) (hstage : 0 < stage.val)
    (h : StagesRep c idx levels) (lookup : LookupRep idx) (hn : idx.keys.val.Nodup) :
    c.scan_pairs stage source ⦃ r =>
      ScanResult idx levels stage (screen idx levels stage source.val) r.2 r.1 ⦄ := by
  unfold q61.Candidates.scan_pairs q61.Candidates.scan_pairs_loop
  apply WP.spec_mono (scan_spec source some c idx levels stage hstage h lookup hn
    (fun iter s => q61.Candidates.scan_pairs_loop.body stage source iter s.1 s.2)
    Prod.swap ?_)
  · rintro _ ⟨c', out, rfl, hr⟩
    simpa using hr
  · intro iter s
    cases s
    rfl

end JoblightCompactRowQ61_optimized
