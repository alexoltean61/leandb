import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Auxs.Index
import Mathlib.Data.List.Nodup

open Aeneas Aeneas.Std Result
open joblight_optimized_compact_q61

namespace JoblightCompactRowQ61_optimized

open optimized.q61
open alloc.vec (Vec)

abbrev PairRow := I32 × I32

def HasKey (rows : List PairRow) (key : I32) : Prop :=
  ∃ id, (key, id) ∈ rows

structure StageState (candidate : Candidates) (stage : Nat) (eligible : I32 → Prop) : Prop where
  length : candidate.stages.val.length = candidate.index.keys.val.length
  included : ∀ key, eligible key → key ∈ candidate.index.keys.val
  cell : ∀ (j : Nat) (key : I32), candidate.index.keys.val[j]? = some key →
    let s := (candidate.stages.val[j]?.getD 0#usize).val
    s ≤ stage ∧ (stage ≤ s ↔ eligible key)

/-- The old stage threshold stays fixed while the scan records newly matched keys. -/
structure StageScan (candidate : Candidates) (stage : Nat) (eligible advanced : I32 → Prop) : Prop where
  length : candidate.stages.val.length = candidate.index.keys.val.length
  included : ∀ key, eligible key → key ∈ candidate.index.keys.val
  cell : ∀ (j : Nat) (key : I32), candidate.index.keys.val[j]? = some key →
    let s := (candidate.stages.val[j]?.getD 0#usize).val
    s ≤ stage + 1 ∧ (stage ≤ s ↔ eligible key) ∧ (stage + 1 ≤ s ↔ advanced key)

theorem StageState.begin_scan (hs : StageState self stage eligible) :
    StageScan self stage eligible (fun _ => False) := by
  refine ⟨hs.length, hs.included, ?_⟩
  intro j k h
  obtain ⟨ha, hb⟩ := hs.cell j k h
  exact ⟨by omega, hb, iff_false_intro (by omega)⟩

theorem StageScan.finish (hs : StageScan self stage eligible advanced)
    (hsubset : ∀ k, advanced k → eligible k) :
    StageState self (stage + 1) advanced := by
  refine ⟨hs.length, fun k h => hs.included k (hsubset k h), ?_⟩
  intro j k h
  exact ⟨(hs.cell j k h).1, (hs.cell j k h).2.2⟩

theorem keyOrdinal_unique (idx : optimized.index.KeyIndex) (hn : idx.keys.val.Nodup)
    {i j : Nat} {k : I32} (hi : idx.keys.val[i]? = some k) (hj : idx.keys.val[j]? = some k) :
    i = j := by
  obtain ⟨hi, ei⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj, ej⟩ := List.getElem?_eq_some_iff.mp hj
  exact (hn.getElem_inj_iff (hi := hi) (hj := hj)).mp (ei.trans ej.symm)

open Classical in
noncomputable def retainRows (eligible : I32 → Prop) (rows : List PairRow) : List PairRow :=
  rows.filter fun row => decide (eligible row.1)

theorem retainRows_length (eligible : I32 → Prop) (rows : List PairRow) :
    (retainRows eligible rows).length ≤ rows.length := by
  classical
  exact List.length_filter_le _ rows

theorem retainRows_append (eligible : I32 → Prop) (xs ys : List PairRow) :
    retainRows eligible (xs ++ ys) = retainRows eligible xs ++ retainRows eligible ys := by
  classical
  simp [retainRows]

theorem mem_retainRows (eligible : I32 → Prop) (rows : List PairRow) (row : PairRow) :
    row ∈ retainRows eligible rows ↔ row ∈ rows ∧ eligible row.1 := by
  classical
  simp [retainRows]

theorem retain_spec (self : Candidates) (target : Usize) (key id : I32)
    (rows : Vec PairRow) (hs : StageScan self s eligible advanced)
    (hindex : ValidIndex self.index) (htarget : target.val = s + 1)
    (hcap : rows.val.length < Usize.max) :
    self.retain target key id rows ⦃ result output =>
      result.index = self.index ∧
      StageScan result s eligible (fun k => advanced k ∨ (eligible k ∧ k = key)) ∧
      output.val = rows.val ++ retainRows eligible [(key, id)] ⦄ := by
  classical
  unfold Candidates.retain
  step with lookup_spec
  split
  · have hn : key ∉ self.index.keys.val := by assumption
    have he : ¬eligible key := fun h => hn (hs.included _ h)
    simp only [WP.spec_ok, WP.uncurry']
    refine ⟨trivial, ⟨hs.length, hs.included, ?_⟩, ?_⟩
    · intro j k hk
      obtain ⟨h₁, h₂, h₃⟩ := hs.cell j k hk
      exact ⟨h₁, h₂, h₃.trans (by simp; intro hk' e; exact False.elim (he (e ▸ hk')))⟩
    · simp [retainRows, he]
  · rename_i ordinal
    have ho : self.index.keys.val[ordinal.val]? = some key := by assumption
    have hb : ordinal.val < self.stages.val.length := by
      rw [hs.length]
      exact (List.getElem?_eq_some_iff.mp ho).1
    have ⟨_, he, _⟩ := hs.cell _ _ ho
    rw [List.getElem?_eq_getElem hb, Option.getD_some] at he
    step
    step
    have hsub : i1.val = s := by scalar_tac
    have htest : i1 ≤ i ↔ eligible key := by
      change i1.val ≤ i.val ↔ eligible key
      rw [hsub, i_post]
      exact he
    split
    · rename_i hyes
      have hy := htest.mp hyes
      step
      step
      have hback : index_mut_back = self.stages.set ordinal := by assumption
      simp only [hback]
      refine ⟨⟨by simpa [hback, Vec.set_val_eq] using hs.length, hs.included, ?_⟩, ?_⟩
      · intro j k hk
        change _ ∧ _ ∧ _
        by_cases hj : j = ordinal.val
        · subst j
          have eq : k = key := Option.some.inj (hk.symm.trans ho)
          subst k
          simp [Vec.set_val_eq, List.getElem?_set_self hb, htarget, hy]
        · have hkne : k ≠ key := by
            intro eq
            subst k
            exact hj (keyOrdinal_unique self.index hindex.1 hk ho)
          simpa [hback, Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hj), hkne] using
            hs.cell j k hk
      · simp [rows1_post, retainRows, hy]
    · rename_i hno
      have he' : ¬eligible key := fun h => hno (htest.mpr h)
      simp only [WP.spec_ok, WP.uncurry']
      refine ⟨trivial, ⟨hs.length, hs.included, ?_⟩, ?_⟩
      · intro j k hk
        obtain ⟨h₁, h₂, h₃⟩ := hs.cell j k hk
        exact ⟨h₁, h₂, h₃.trans (by simp; intro hk' e; exact False.elim (he' (e ▸ hk')))⟩
      · simp [retainRows, he']

theorem HasKey.append_iff (xs ys : List PairRow) (k : I32) :
    HasKey (xs ++ ys) k ↔ HasKey xs k ∨ HasKey ys k := by
  simp only [HasKey, List.mem_append, exists_or]

theorem HasKey.singleton_iff (row : PairRow) (k : I32) :
    HasKey [row] k ↔ k = row.1 := by
  cases row
  simp [HasKey]

theorem StageScan.advance_congr (h : StageScan self s p a) {b : I32 → Prop}
    (hb : ∀ k, a k ↔ b k) : StageScan self s p b := by
  have e : a = b := funext fun k => propext (hb k)
  exact e ▸ h

def scanVisit (input : Vec α) (project : α → Option PairRow) (target index : Usize)
    (acc : Candidates × Vec PairRow) : Result (Candidates × Vec PairRow) := do
  let row ← input.index (core.slice.index.SliceIndexUsizeSlice α) index
  match project row with
  | none => ok acc
  | some (key, id) => acc.1.retain target key id acc.2

theorem scan_range_spec (input : Vec α) (project : α → Option PairRow)
    (target : Usize) (self : Candidates) (s : Nat) (eligible : I32 → Prop)
    (hs : StageState self s eligible) (hi : ValidIndex self.index)
    (htarget : target.val = s + 1)
    (finish : Candidates × Vec PairRow → β) (post : β → Prop)
    (hfinish : ∀ (acc : Candidates × Vec PairRow), acc.1.index = self.index →
      StageState acc.1 (s + 1) (fun k => eligible k ∧ HasKey (input.val.filterMap project) k) →
      acc.2.val = retainRows eligible (input.val.filterMap project) → post (finish acc)) :
    rangeLoop (scanVisit input project target) finish ⟨0#usize, input.len⟩
      (self, Vec.new PairRow) ⦃ post ⦄ := by
  classical
  apply rangeLoop_spec _ _ _ _
    (fun i (acc : Candidates × Vec PairRow) =>
      acc.1.index = self.index ∧
      StageScan acc.1 s eligible
        (fun k => eligible k ∧ HasKey ((input.val.take i).filterMap project) k) ∧
      acc.2.val = retainRows eligible ((input.val.take i).filterMap project))
  · simp
  · exact ⟨rfl, hs.begin_scan.advance_congr (by simp [HasKey]), by simp [retainRows]⟩
  · intro i ⟨candidate, rows⟩ _ hb ⟨he, hc, hr⟩
    have hbound : i.val < input.val.length := by simpa using hb
    have htake := List.take_succ_eq_append_getElem hbound
    have hcap : rows.val.length < Usize.max := by
      have h₁ := retainRows_length eligible ((input.val.take i.val).filterMap project)
      have h₂ := List.length_filterMap_le (f := project) (l := input.val.take i.val)
      have h₃ := input.property
      rw [List.length_take] at h₂
      rw [hr]
      omega
    simp only [scanVisit, Vec.index_slice_index]
    step
    rw [← row_post] at htake
    split
    · rename_i hnil
      simp only [WP.spec_ok]
      refine ⟨he, hc.advance_congr ?_, ?_⟩
      · intro k
        rw [htake, List.filterMap_append]
        simp [hnil]
      · rw [htake, List.filterMap_append]
        simpa [hnil] using hr
    · rename_i key id hsome
      have hin : ValidIndex candidate.index := he.symm ▸ hi
      step with retain_spec
      refine ⟨by grind, ?_, ?_⟩
      · apply ‹StageScan _ _ _ _›.advance_congr
        intro k
        rw [htake, List.filterMap_append]
        simp only [List.filterMap_cons, hsome, List.filterMap_nil, HasKey.append_iff,
          HasKey.singleton_iff, and_or_left]
      · rw [htake, List.filterMap_append, retainRows_append]
        simp_all only [List.filterMap_cons, List.filterMap_nil]
  · intro ⟨candidate, rows⟩ ⟨he, hc, hr⟩
    have heq : (input.val.take input.len.val) = input.val := by simp
    rw [heq] at hc hr
    exact hfinish (candidate, rows) he (hc.finish (fun _ h => h.1)) hr

theorem scan_pairs_spec (self : Candidates) (target : Usize) (input : Vec PairRow)
    (hs : StageState self s eligible) (hi : ValidIndex self.index) (htarget : target.val = s + 1) :
    self.scan_pairs target input ⦃ rows candidate =>
      candidate.index = self.index ∧
      StageState candidate (s + 1) (fun k => eligible k ∧ HasKey input.val k) ∧
      rows.val = retainRows eligible input.val ⦄ := by
  let swap (acc : Candidates × Vec PairRow) := (acc.2, acc.1)
  have h :
      self.scan_pairs target input =
        rangeLoop (scanVisit input some target) swap ⟨0#usize, input.len⟩
          (self, Vec.new PairRow) := by
    simp only [Candidates.scan_pairs, Candidates.scan_pairs_loop, Candidates.scan_pairs_loop.body,
      rangeLoop, scanVisit, swap, bind_assoc_eq]
    rfl
  rw [h]
  refine scan_range_spec input some target self s eligible hs hi htarget swap _ ?_
  intro acc hindex hstage hrows
  simpa [swap] using And.intro hindex (And.intro hstage hrows)

def titlePairs (input : List I32) : List PairRow :=
  input.map fun id => (id, id)

theorem scan_titles_spec (self : Candidates) (input : Vec I32)
    (hs : StageState self 0 eligible) (hi : ValidIndex self.index) :
    execute_loop1 ⟨0#usize, input.len⟩ input self (Vec.new PairRow) ⦃ candidate rows =>
      candidate.index = self.index ∧
      StageState candidate 1 (fun k => eligible k ∧ HasKey (titlePairs input.val) k) ∧
      rows.val = retainRows eligible (titlePairs input.val) ⦄ := by
  let project : I32 → Option PairRow := fun id => some (id, id)
  have hp : input.val.filterMap project = titlePairs input.val := by
    simp [project, titlePairs]
  have he : execute_loop1 ⟨0#usize, input.len⟩ input self (Vec.new PairRow) =
      rangeLoop (scanVisit input project 1#usize) id ⟨0#usize, input.len⟩
        (self, Vec.new PairRow) := by
    simp only [execute_loop1, execute_loop1.body, rangeLoop, scanVisit, project, bind_assoc_eq, id_eq]
    rfl
  rw [he]
  refine scan_range_spec input project 1#usize self 0 eligible hs hi (by simp) id _ ?_
  intro acc hindex hstage hrows
  simpa only [WP.uncurry', id_eq, hp] using And.intro hindex (And.intro hstage hrows)

def projectInfo (row : optimized.compact.q61.MovieInfo) : Option PairRow :=
  if row.info_type_id = 3#i32 then some (row.movie_id, row.id) else none

private theorem filterMap_projectInfo (input : List optimized.compact.q61.MovieInfo) :
    input.filterMap projectInfo = infoPairs 3#i32 input := by
  induction input with
  | nil => rfl
  | cons row rows ih =>
    simp only [projectInfo, infoPairs] at ih
    by_cases h : row.info_type_id = 3#i32 <;> simp [projectInfo, infoPairs, h, ih]

theorem scan_info_spec (self : Candidates) (input : Vec optimized.compact.q61.MovieInfo)
    (hs : StageState self 1 eligible) (hi : ValidIndex self.index) :
    execute_loop2 ⟨0#usize, input.len⟩ input self (Vec.new PairRow) ⦃ candidate rows =>
      candidate.index = self.index ∧
      StageState candidate 2 (fun k => eligible k ∧ HasKey (infoPairs 3#i32 input.val) k) ∧
      rows.val = retainRows eligible (infoPairs 3#i32 input.val) ⦄ := by
  have he : execute_loop2 ⟨0#usize, input.len⟩ input self (Vec.new PairRow) =
      rangeLoop (scanVisit input projectInfo 2#usize) id ⟨0#usize, input.len⟩
        (self, Vec.new PairRow) := by
    simp only [execute_loop2, execute_loop2.body, rangeLoop, scanVisit, projectInfo, bind_assoc_eq,
      id_eq]
    congr 1
    funext state
    apply (bind_eq_iff _ _ _).mpr
    intro result _
    rcases result with ⟨o, it⟩
    cases o with
    | none => rfl
    | some i =>
      apply (bind_eq_iff _ _ _).mpr
      intro row _
      by_cases h : row.info_type_id = 3#i32 <;> simp only [h, if_true, if_false, bind_tc_ok]; rfl
  rw [he]
  refine scan_range_spec input projectInfo 2#usize self 1 eligible hs hi (by simp) id _ ?_
  intro acc hindex hstage hrows
  simpa only [WP.uncurry', id_eq, filterMap_projectInfo] using And.intro hindex (And.intro hstage hrows)

theorem stageState_zero (index : optimized.index.KeyIndex) (stages : Vec Usize)
    (h : stages.val = List.replicate index.keys.val.length 0#usize) :
    StageState ⟨index, stages⟩ 0 (fun key => key ∈ index.keys.val) := by
  refine ⟨by simp [h], fun _ h => h, ?_⟩
  intro j k hk
  have hj := (List.getElem?_eq_some_iff.mp hk).1
  have hm := List.mem_iff_getElem?.mpr ⟨j, hk⟩
  simp [h, hj, hm]

end JoblightCompactRowQ61_optimized
