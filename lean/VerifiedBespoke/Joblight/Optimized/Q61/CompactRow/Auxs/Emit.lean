import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Auxs.Loops

open Aeneas Aeneas.Std Result ControlFlow
open joblight_optimized_compact_q61

namespace JoblightCompactRowQ61_optimized

open optimized.q61 optimized.join schema
open alloc.vec (Vec)

abbrev Output := Vec RowTMiMiIdxCiMk

/-- A group's half-open window in a packed column. -/
def groupRange (col : GroupColumn) (g : Nat) : UsizeRange :=
  ⟨col.offsets.val[g]?.getD 0#usize, col.offsets.val[g + 1]?.getD 0#usize⟩

def ValidColumn (col : GroupColumn) (n : Nat) : Prop :=
  n < col.offsets.val.length ∧
    ∀ g < n, (groupRange col g).start.val ≤ (groupRange col g).end.val ∧
      (groupRange col g).end.val ≤ col.values.val.length

def readGroupRange (col : GroupColumn) (g : Usize) : Result UsizeRange := do
  let start ← col.offsets.index (core.slice.index.SliceIndexUsizeSlice Usize) g
  let g' ← g + 1#usize
  let stop ← col.offsets.index (core.slice.index.SliceIndexUsizeSlice Usize) g'
  ok ⟨start, stop⟩

theorem groupRange_spec (col : GroupColumn) (g : Usize)
    (h : g.val + 1 < col.offsets.val.length) :
    readGroupRange col g ⦃ it => it = groupRange col g.val ⦄ := by
  have hmax := col.offsets.property
  unfold readGroupRange
  simp only [Vec.index_slice_index]
  step*
  have hf := List.getElem?_eq_getElem (l := col.offsets.val) (i := g.val) (by omega)
  simp [groupRange, *]

/-- Output of the innermost loop for fixed title, info, info-index and cast IDs. -/
def keywordRows (v : Vec I32) (it : UsizeRange) (t mi mix ci : I32) :
    List RowTMiMiIdxCiMk :=
  rangeRows it.start.val it.end.val fun j =>
    [⟨t, mi, mix, ci, v.val[j]?.getD 0#i32⟩]

theorem emit_keywords_spec (v : Vec I32) (it : UsizeRange) (t mi mix ci : I32)
    (out : Output) (hle : it.start.val ≤ it.end.val)
    (hbound : it.end.val ≤ v.val.length)
    (hcap : (out.val ++ keywordRows v it t mi mix ci).length ≤ Usize.max) :
    emit_loop0_loop0_loop0 it v t mi out mix ci ⦃ output =>
      output.val = out.val ++ keywordRows v it t mi mix ci ⦄ := by
  let visit (i : Usize) (acc : Output) : Result Output := do
    let value ← v.index (core.slice.index.SliceIndexUsizeSlice I32) i
    acc.push ⟨t, mi, mix, ci, value⟩
  have heq : emit_loop0_loop0_loop0 it v t mi out mix ci = rangeLoop visit id it out := by
    simp only [emit_loop0_loop0_loop0, emit_loop0_loop0_loop0.body, rangeLoop, visit,
      bind_assoc_eq, id_eq]
    rfl
  rw [heq]
  have hs := rangeLoop_append_spec visit id (fun x => x.val) (fun x => x.val)
    (fun _ => True) (fun _ => True) it out
    (fun j => [⟨t, mi, mix, ci, v.val[j]?.getD 0#i32⟩]) hle trivial hcap
  apply WP.spec_mono (hs ?_ (by simp))
  · exact fun _ h => h.2
  · intro i acc _ hi _ hc
    have hb : i.val < v.val.length := by omega
    have hp : acc.val.length < Usize.max := by simp at hc; omega
    unfold visit
    simp only [Vec.index_slice_index]
    step
    step
    simp [*]

def castRows (v : Vec I32) (it : UsizeRange) (keywords : GroupColumn)
    (g : Nat) (t mi mix : I32) : List RowTMiMiIdxCiMk :=
  rangeRows it.start.val it.end.val fun j =>
    keywordRows keywords.values (groupRange keywords g) t mi mix (v.val[j]?.getD 0#i32)

theorem emit_cast_spec (v : Vec I32) (it : UsizeRange) (keywords : GroupColumn)
    (g : Usize) (t mi mix : I32) (out : Output)
    (hle : it.start.val ≤ it.end.val) (hbound : it.end.val ≤ v.val.length)
    (hk : ValidColumn keywords n) (hg : g.val < n)
    (hcap : (out.val ++ castRows v it keywords g.val t mi mix).length ≤ Usize.max) :
    emit_loop0_loop0 it v keywords g t mi out mix ⦃ keywords' output =>
      keywords' = keywords ∧ output.val = out.val ++ castRows v it keywords g.val t mi mix ⦄ := by
  let visit (i : Usize) (acc : Output) : Result Output := do
    let ci ← v.index (core.slice.index.SliceIndexUsizeSlice I32) i
    let kit ← readGroupRange keywords g
    emit_loop0_loop0_loop0 kit keywords.values t mi acc mix ci
  have heq : emit_loop0_loop0 it v keywords g t mi out mix =
      rangeLoop visit (fun acc => (keywords, acc)) it out := by
    simp only [emit_loop0_loop0, emit_loop0_loop0.body, rangeLoop, visit, readGroupRange,
      bind_assoc_eq, bind_tc_ok]
    rfl
  rw [heq]
  change _ ⦃ (r : GroupColumn × Output) => r.1 = keywords ∧ r.2.val = out.val ++ castRows v it keywords g.val t mi mix ⦄
  apply rangeLoop_append_spec visit (fun acc => (keywords, acc)) (fun x => x.val)
    (fun x => x.2.val) (fun _ => True) (fun r => r.1 = keywords) it out _ hle trivial hcap
  · intro i acc _ hi _ hc
    have hb : i.val < v.val.length := by omega
    have hk' : g.val + 1 < keywords.offsets.val.length := by have := hk.1; omega
    have ⟨hlo, hhi⟩ := hk.2 _ hg
    unfold visit
    simp only [Vec.index_slice_index]
    step
    step with groupRange_spec
    simp_all only [List.getElem?_eq_getElem hb, Option.getD_some]
    step with emit_keywords_spec
    simp_all
  · intro acc _
    exact ⟨rfl, rfl⟩

def infoIdxRows (v : Vec I32) (it : UsizeRange) (cast keywords : GroupColumn)
    (g : Nat) (t mi : I32) : List RowTMiMiIdxCiMk :=
  rangeRows it.start.val it.end.val fun j =>
    castRows cast.values (groupRange cast g) keywords g t mi (v.val[j]?.getD 0#i32)

theorem emit_info_idx_spec (v : Vec I32) (it : UsizeRange) (cast keywords : GroupColumn)
    (g : Usize) (t mi : I32) (out : Output)
    (hle : it.start.val ≤ it.end.val) (hbound : it.end.val ≤ v.val.length)
    (hc : ValidColumn cast n) (hk : ValidColumn keywords n) (hg : g.val < n)
    (hcap : (out.val ++ infoIdxRows v it cast keywords g.val t mi).length ≤ Usize.max) :
    emit_loop0 it v cast keywords g t mi out ⦃ output =>
      output.val = out.val ++ infoIdxRows v it cast keywords g.val t mi ⦄ := by
  let visit (i : Usize) (acc : GroupColumn × Output) : Result (GroupColumn × Output) := do
    let mix ← v.index (core.slice.index.SliceIndexUsizeSlice I32) i
    let cit ← readGroupRange cast g
    emit_loop0_loop0 cit cast.values acc.1 g t mi acc.2 mix
  have heq : emit_loop0 it v cast keywords g t mi out =
      rangeLoop visit Prod.snd it (keywords, out) := by
    simp only [emit_loop0, emit_loop0.body, rangeLoop, visit, readGroupRange,
      bind_assoc_eq, bind_tc_ok]
    rfl
  rw [heq]
  have hs := rangeLoop_append_spec visit Prod.snd (fun x => x.2.val) (fun x => x.val)
    (fun acc => acc.1 = keywords) (fun _ => True) it (keywords, out) _ hle rfl hcap
  apply WP.spec_mono (hs ?_ (by simp))
  · exact fun _ h => h.2
  · intro i ⟨kw, acc⟩ _ hi hkw hacc
    change kw = keywords at hkw
    subst kw
    have hb : i.val < v.val.length := by omega
    have hc' : g.val + 1 < cast.offsets.val.length := by have := hc.1; omega
    have ⟨hlo, hhi⟩ := hc.2 _ hg
    simp only [visit, Vec.index_slice_index]
    step
    step with groupRange_spec
    simp_all only [List.getElem?_eq_getElem hb, Option.getD_some]
    step with emit_cast_spec
    simp_all

theorem emit_spec (cols : Columns) (g : Usize) (t mi : I32) (out : Output)
    (hi : ValidColumn cols.info_idx n) (hc : ValidColumn cols.cast n)
    (hk : ValidColumn cols.keywords n) (hg : g.val < n)
    (hcap : (out.val ++ infoIdxRows cols.info_idx.values (groupRange cols.info_idx g.val)
      cols.cast cols.keywords g.val t mi).length ≤ Usize.max) :
    emit cols g t mi out ⦃ output => output.val =
      out.val ++ infoIdxRows cols.info_idx.values (groupRange cols.info_idx g.val)
        cols.cast cols.keywords g.val t mi ⦄ := by
  have heq : emit cols g t mi out = (do
      let it ← readGroupRange cols.info_idx g
      emit_loop0 it cols.info_idx.values cols.cast cols.keywords g t mi out) := by
    simp only [emit, readGroupRange, bind_assoc_eq, bind_tc_ok]
  rw [heq]
  have hi' : g.val + 1 < cols.info_idx.offsets.val.length := by have := hi.1; omega
  have ⟨hlo, hhi⟩ := hi.2 _ hg
  step with groupRange_spec
  step with emit_info_idx_spec
  simp_all

def infoRows (cols : Columns) (it : UsizeRange) (g : Nat) (t : I32) :
    List RowTMiMiIdxCiMk :=
  rangeRows it.start.val it.end.val fun j =>
    infoIdxRows cols.info_idx.values (groupRange cols.info_idx g)
      cols.cast cols.keywords g t (cols.info.values.val[j]?.getD 0#i32)

theorem emit_info_spec (cols : Columns) (it : UsizeRange) (g titleIndex : Usize)
    (out : Output) (ht : titleIndex.val < cols.titles.values.val.length)
    (hle : it.start.val ≤ it.end.val) (hbound : it.end.val ≤ cols.info.values.val.length)
    (hi : ValidColumn cols.info_idx n) (hc : ValidColumn cols.cast n)
    (hk : ValidColumn cols.keywords n) (hg : g.val < n)
    (hcap : (out.val ++ infoRows cols it g.val
      (cols.titles.values.val[titleIndex.val]?.getD 0#i32)).length ≤ Usize.max) :
    execute_loop5_loop0_loop0 it cols.titles.offsets cols.titles.values cols.info.offsets
      cols.info.values cols.info_idx cols.cast cols.keywords out g titleIndex ⦃ output =>
      output.val = out.val ++ infoRows cols it g.val
        (cols.titles.values.val[titleIndex.val]?.getD 0#i32) ⦄ := by
  let visit (i : Usize) (acc : Output) : Result Output := do
    let title ← cols.titles.values.index (core.slice.index.SliceIndexUsizeSlice I32) titleIndex
    let mi ← cols.info.values.index (core.slice.index.SliceIndexUsizeSlice I32) i
    emit cols g title mi acc
  have heq : execute_loop5_loop0_loop0 it cols.titles.offsets cols.titles.values
      cols.info.offsets cols.info.values cols.info_idx cols.cast cols.keywords out g titleIndex =
        rangeLoop visit id it out := by
    cases cols
    simp only [execute_loop5_loop0_loop0, execute_loop5_loop0_loop0.body, rangeLoop, visit,
      bind_assoc_eq, id_eq]
    rfl
  rw [heq]
  have hs := rangeLoop_append_spec visit id (fun x => x.val) (fun x => x.val)
    (fun _ => True) (fun _ => True) it out _ hle trivial hcap
  apply WP.spec_mono (hs ?_ (by simp))
  · exact fun _ h => h.2
  · intro i acc _ hi' _ hacc
    have hb : i.val < cols.info.values.val.length := by omega
    unfold visit
    simp only [Vec.index_slice_index]
    step
    step
    simp_all only [List.getElem?_eq_getElem ht, List.getElem?_eq_getElem hb, Option.getD_some]
    step with emit_spec
    simp_all

def titleRows (cols : Columns) (it : UsizeRange) (g : Nat) : List RowTMiMiIdxCiMk :=
  rangeRows it.start.val it.end.val fun j =>
    infoRows cols (groupRange cols.info g) g (cols.titles.values.val[j]?.getD 0#i32)

theorem emit_titles_spec (cols : Columns) (it : UsizeRange) (g : Usize) (out : Output)
    (hle : it.start.val ≤ it.end.val) (hbound : it.end.val ≤ cols.titles.values.val.length)
    (hm : ValidColumn cols.info n) (hi : ValidColumn cols.info_idx n)
    (hc : ValidColumn cols.cast n) (hk : ValidColumn cols.keywords n) (hg : g.val < n)
    (hcap : (out.val ++ titleRows cols it g.val).length ≤ Usize.max) :
    execute_loop5_loop0 it cols.titles.offsets cols.titles.values cols.info cols.info_idx
      cols.cast cols.keywords out g ⦃ info' output =>
      info' = cols.info ∧ output.val = out.val ++ titleRows cols it g.val ⦄ := by
  let visit (i : Usize) (acc : Output) : Result Output := do
    let mit ← readGroupRange cols.info g
    execute_loop5_loop0_loop0 mit cols.titles.offsets cols.titles.values cols.info.offsets
      cols.info.values cols.info_idx cols.cast cols.keywords acc g i
  have heq : execute_loop5_loop0 it cols.titles.offsets cols.titles.values cols.info
      cols.info_idx cols.cast cols.keywords out g =
        rangeLoop visit (fun acc => (cols.info, acc)) it out := by
    simp only [execute_loop5_loop0, execute_loop5_loop0.body, rangeLoop, visit,
      readGroupRange, bind_assoc_eq, bind_tc_ok]
    rfl
  rw [heq]
  change _ ⦃ (r : GroupColumn × Output) =>
    r.1 = cols.info ∧ r.2.val = out.val ++ titleRows cols it g.val ⦄
  apply rangeLoop_append_spec visit (fun acc => (cols.info, acc)) (fun x => x.val)
    (fun x => x.2.val) (fun _ => True) (fun r => r.1 = cols.info) it out _ hle trivial hcap
  · intro i acc _ ht _ hacc
    have ht' : i.val < cols.titles.values.val.length := by omega
    have hm' : g.val + 1 < cols.info.offsets.val.length := by have := hm.1; omega
    have ⟨hlo, hhi⟩ := hm.2 _ hg
    unfold visit
    step with groupRange_spec
    step with emit_info_spec
    simp_all
  · intro acc _
    exact ⟨rfl, rfl⟩

def groupedRows (cols : Columns) (it : UsizeRange) : List RowTMiMiIdxCiMk :=
  rangeRows it.start.val it.end.val fun g => titleRows cols (groupRange cols.titles g) g

theorem emit_groups_spec (cols : Columns) (it : UsizeRange) (out : Output)
    (hle : it.start.val ≤ it.end.val)
    (ht : ValidColumn cols.titles it.end.val) (hm : ValidColumn cols.info it.end.val)
    (hi : ValidColumn cols.info_idx it.end.val) (hc : ValidColumn cols.cast it.end.val)
    (hk : ValidColumn cols.keywords it.end.val)
    (hcap : (out.val ++ groupedRows cols it).length ≤ Usize.max) :
    execute_loop5 it cols.titles cols.info cols.info_idx cols.cast cols.keywords out ⦃ output =>
      output.val = out.val ++ groupedRows cols it ⦄ := by
  let visit (g : Usize) (acc : GroupColumn × Output) : Result (GroupColumn × Output) := do
    let tit ← readGroupRange cols.titles g
    execute_loop5_loop0 tit cols.titles.offsets cols.titles.values acc.1 cols.info_idx
      cols.cast cols.keywords acc.2 g
  have heq : execute_loop5 it cols.titles cols.info cols.info_idx cols.cast cols.keywords out =
      rangeLoop visit Prod.snd it (cols.info, out) := by
    simp only [execute_loop5, execute_loop5.body, rangeLoop, visit, readGroupRange,
      bind_assoc_eq, bind_tc_ok]
    rfl
  rw [heq]
  have hs := rangeLoop_append_spec visit Prod.snd (fun x => x.2.val) (fun x => x.val)
    (fun acc => acc.1 = cols.info) (fun _ => True) it (cols.info, out) _ hle rfl hcap
  apply WP.spec_mono (hs ?_ (by simp))
  · exact fun _ h => h.2
  · intro g ⟨info, acc⟩ _ hg hinfo hacc
    change info = cols.info at hinfo
    subst info
    have ht' : g.val + 1 < cols.titles.offsets.val.length := by have := ht.1; omega
    have ⟨hlo, hhi⟩ := ht.2 _ hg
    simp only [visit]
    step with groupRange_spec
    step with emit_titles_spec
    simp_all

theorem mem_rangeRows {rows : Nat → List α} {start stop : Nat} {x : α} :
    x ∈ rangeRows start stop rows ↔ ∃ j, start ≤ j ∧ j < stop ∧ x ∈ rows j := by
  simp only [rangeRows, List.mem_flatMap, List.mem_range']
  constructor
  · rintro ⟨j, ⟨i, hi, hj⟩, hx⟩
    exact ⟨j, by omega, by omega, hx⟩
  · rintro ⟨j, hlo, hhi, hx⟩
    exact ⟨j, ⟨j - start, by omega, by omega⟩, hx⟩

def groupValues (col : GroupColumn) (g : Nat) : List I32 :=
  let it := groupRange col g
  rangeRows it.start.val it.end.val fun j => [col.values.val[j]?.getD 0#i32]

theorem mem_groupedRows (cols : Columns) (it : UsizeRange) (r : RowTMiMiIdxCiMk) :
    r ∈ groupedRows cols it ↔
      ∃ g, it.start.val ≤ g ∧ g < it.end.val ∧
        r.t_id ∈ groupValues cols.titles g ∧ r.mi_id ∈ groupValues cols.info g ∧
        r.mi_idx_id ∈ groupValues cols.info_idx g ∧ r.ci_id ∈ groupValues cols.cast g ∧
        r.mk_id ∈ groupValues cols.keywords g := by
  cases r
  simp only [groupedRows, titleRows, infoRows, infoIdxRows, castRows, keywordRows, groupValues,
    mem_rangeRows, List.mem_singleton, RowTMiMiIdxCiMk.mk.injEq]
  constructor
  · rintro ⟨g, hg₁, hg₂, t, ht₁, ht₂, mi, hm₁, hm₂, mix, hx₁, hx₂, ci, hc₁, hc₂,
      mk, hk₁, hk₂, et, em, ex, ec, ek⟩
    exact ⟨g, hg₁, hg₂, ⟨t, ht₁, ht₂, et⟩, ⟨mi, hm₁, hm₂, em⟩,
      ⟨mix, hx₁, hx₂, ex⟩, ⟨ci, hc₁, hc₂, ec⟩, ⟨mk, hk₁, hk₂, ek⟩⟩
  · rintro ⟨g, hg₁, hg₂, ⟨t, ht₁, ht₂, et⟩, ⟨mi, hm₁, hm₂, em⟩,
      ⟨mix, hx₁, hx₂, ex⟩, ⟨ci, hc₁, hc₂, ec⟩, ⟨mk, hk₁, hk₂, ek⟩⟩
    exact ⟨g, hg₁, hg₂, t, ht₁, ht₂, mi, hm₁, hm₂, mix, hx₁, hx₂, ci, hc₁, hc₂,
      mk, hk₁, hk₂, et, em, ex, ec, ek⟩

theorem rangeRows_length_const (start stop : Nat) (rows : Nat → List α)
    (len : Nat) (h : ∀ j, (rows j).length = len) :
    (rangeRows start stop rows).length = (stop - start) * len := by
  by_cases hlt : start < stop
  · rw [rangeRows_next _ _ _ hlt, List.length_append, h,
      rangeRows_length_const (start + 1) stop rows len h]
    rw [show stop - start = (stop - (start + 1)) + 1 by omega, Nat.add_mul]
    simp [Nat.add_comm]
  · rw [rangeRows_done _ _ _ (by omega), Nat.sub_eq_zero_of_le (by omega)]
    simp
termination_by stop - start

def groupSize (col : GroupColumn) (g : Nat) : Nat :=
  (groupRange col g).end.val - (groupRange col g).start.val

theorem groupValues_length (col : GroupColumn) (g : Nat) :
    (groupValues col g).length = groupSize col g := by
  unfold groupValues groupSize
  rw [rangeRows_length_const _ _ _ 1 (by simp), Nat.mul_one]

theorem titleRows_length (cols : Columns) (it : UsizeRange) (g : Nat) :
    (titleRows cols it g).length =
      (it.end.val - it.start.val) * groupSize cols.info g * groupSize cols.info_idx g *
        groupSize cols.cast g * groupSize cols.keywords g := by
  have kw (iter : UsizeRange) (t m x c : I32) :
      (keywordRows cols.keywords.values iter t m x c).length = iter.end.val - iter.start.val := by
    unfold keywordRows
    rw [rangeRows_length_const _ _ _ 1 (by simp), Nat.mul_one]
  have ca (iter : UsizeRange) (t m x : I32) :
      (castRows cols.cast.values iter cols.keywords g t m x).length =
        (iter.end.val - iter.start.val) * groupSize cols.keywords g := by
    unfold castRows
    exact rangeRows_length_const _ _ _ _ (fun _ => kw _ _ _ _ _)
  have ix (iter : UsizeRange) (t m : I32) :
      (infoIdxRows cols.info_idx.values iter cols.cast cols.keywords g t m).length =
        (iter.end.val - iter.start.val) * groupSize cols.cast g * groupSize cols.keywords g := by
    unfold infoIdxRows
    rw [rangeRows_length_const _ _ _ _ (fun _ => ca _ _ _ _), Nat.mul_assoc]
    rfl
  have mi (iter : UsizeRange) (t : I32) :
      (infoRows cols iter g t).length =
        (iter.end.val - iter.start.val) * groupSize cols.info_idx g *
          groupSize cols.cast g * groupSize cols.keywords g := by
    unfold infoRows
    rw [rangeRows_length_const _ _ _ _ (fun _ => ix _ _ _)]
    simp only [Nat.mul_assoc]
    rfl
  unfold titleRows
  rw [rangeRows_length_const _ _ _ _ (fun _ => mi _ _)]
  simp only [Nat.mul_assoc]
  rfl

theorem group_len_spec (col : GroupColumn) (g : Usize)
    (hcol : ValidColumn col n) (hg : g.val < n) :
    group_len col g ⦃ size => size.val = groupSize col g.val ⦄ := by
  have ho : g.val + 1 < col.offsets.val.length := by have := hcol.1; omega
  have hm := col.offsets.property
  have hmono := (hcol.2 _ hg).1
  unfold group_len
  simp only [Vec.index_slice_index]
  step
  step
  step
  have hlow := List.getElem?_eq_getElem (l := col.offsets.val) (i := g.val) (by omega)
  have hhigh := List.getElem?_eq_getElem (l := col.offsets.val) (i := g.val + 1) ho
  simp only [groupRange, hlow, hhigh, Option.getD_some] at hmono
  step
  simp [groupSize, groupRange, *]

structure ValidColumns (cols : Columns) (n : Nat) : Prop where
  titles : ValidColumn cols.titles n
  info : ValidColumn cols.info n
  info_idx : ValidColumn cols.info_idx n
  cast : ValidColumn cols.cast n
  keywords : ValidColumn cols.keywords n
  /-- These factors are positive in every assigned group, bounding partial products. -/
  nonempty : ∀ g < n, 0 < groupSize cols.info_idx g ∧ 0 < groupSize cols.cast g ∧
    0 < groupSize cols.keywords g

theorem count_groups_spec (cols : Columns) (it : UsizeRange) (initial : Usize)
    (hle : it.start.val ≤ it.end.val) (hcols : ValidColumns cols it.end.val)
    (hcap : initial.val + (groupedRows cols it).length ≤ Usize.max) :
    execute_loop4 it cols.titles cols.info cols.info_idx cols.cast cols.keywords initial
      ⦃ count => count.val = initial.val + (groupedRows cols it).length ⦄ := by
  let visit (g acc : Usize) : Result Usize := do
    let t ← group_len cols.titles g
    let m ← group_len cols.info g
    let tm ← t * m
    let x ← group_len cols.info_idx g
    let tmx ← tm * x
    let c ← group_len cols.cast g
    let tmxc ← tmx * c
    let k ← group_len cols.keywords g
    let tmxck ← tmxc * k
    acc + tmxck
  have heq : execute_loop4 it cols.titles cols.info cols.info_idx cols.cast cols.keywords
      initial = rangeLoop visit id it initial := by
    simp only [execute_loop4, execute_loop4.body, rangeLoop, visit, bind_assoc_eq, id_eq]
    rfl
  rw [heq]
  apply rangeLoop_spec visit id it initial
    (fun g acc => acc.val +
      (rangeRows g it.end.val fun j => titleRows cols (groupRange cols.titles j) j).length =
        initial.val + (groupedRows cols it).length) hle rfl
  · intro g acc _ hg hinv
    rw [rangeRows_next _ _ _ hg, List.length_append, titleRows_length] at hinv
    change acc.val +
      (groupSize cols.titles g.val * groupSize cols.info g.val * groupSize cols.info_idx g.val *
        groupSize cols.cast g.val * groupSize cols.keywords g.val +
        (rangeRows (g.val + 1) it.end.val fun j => titleRows cols (groupRange cols.titles j) j).length)
      = _ at hinv
    have ⟨hx, hc, hk⟩ := hcols.nonempty _ hg
    have htk := Nat.le_mul_of_pos_right
      (groupSize cols.titles g.val * groupSize cols.info g.val *
        groupSize cols.info_idx g.val * groupSize cols.cast g.val) hk
    have htc := Nat.le_mul_of_pos_right
      (groupSize cols.titles g.val * groupSize cols.info g.val * groupSize cols.info_idx g.val) hc
    have htx := Nat.le_mul_of_pos_right
      (groupSize cols.titles g.val * groupSize cols.info g.val) hx
    unfold visit
    step with group_len_spec <;> try exact hcols.titles
    step with group_len_spec <;> try exact hcols.info
    step
    try (simp_all only; omega)
    step with group_len_spec <;> try exact hcols.info_idx
    step
    try (simp_all only; omega)
    step with group_len_spec <;> try exact hcols.cast
    step <;> try (simp_all only; omega)
    step with group_len_spec <;> try exact hcols.keywords
    step <;> try (simp_all only; omega)
    step <;> (simp_all only; omega)
  · intro acc hinv
    simpa [rangeRows_done _ _ _ le_rfl] using hinv

end JoblightCompactRowQ61_optimized
