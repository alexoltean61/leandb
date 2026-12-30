import VerifiedBespoke.Joblight.Optimized.Q24.CompactRow.Auxs.Semantics
import VerifiedBespoke.Joblight.Optimized.Q24.CompactRow.Auxs.RangeAppend

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open joblight_optimized_compact_q24 joblight_optimized_compact_q24.schema
open joblight_optimized_compact_q24.optimized
open joblight_optimized_compact_q24.optimized.compact.q24

namespace JoblightCompactRowQ24_optimized
open scoped JoblightCompactRowQ24_optimized

def companySlice (values : alloc.vec.Vec I32) (start stop : Usize) : List I32 :=
  (values.val.take stop.val).drop start.val

private theorem emitCompanies_spec (values : alloc.vec.Vec I32)
    (movie cast : I32) (start stop : Usize) (out : alloc.vec.Vec RowCiTMc)
    (hstart : start.val ≤ stop.val) (hstop : stop.val ≤ values.val.length)
    (hcap : out.val.length + (companySlice values start stop).length ≤ Usize.max) :
    q24.CompanyIndex.emit_loop0_loop0 ⟨start, stop⟩ values movie cast out ⦃ result =>
      result.val = out.val ++ (companySlice values start stop).map (joinedRow movie cast) ⦄ := by
  let append (i : Usize) (v : alloc.vec.Vec RowCiTMc) : Result (alloc.vec.Vec RowCiTMc) := do
    let company ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice I32) values i
    v.push (joinedRow movie cast company)
  have hstep (i : Usize) (hi : i.val < values.val.length) (v : alloc.vec.Vec RowCiTMc)
      (hc : v.val.length + ([joinedRow movie cast values.val[i.val]] : List RowCiTMc).length
        ≤ Usize.max) :
      append i v ⦃ result => result.val = v.val ++ [joinedRow movie cast values.val[i.val]] ⦄ := by
    unfold append
    apply spec_bind (alloc.vec.Vec.index_usize_spec values i hi)
    intro company hcompany
    rw [hcompany]
    apply alloc.vec.Vec.push_spec
    simpa using (show v.val.length < Usize.max by simpa using hc)
  have hmap (xs : List I32) :
      xs.flatMap (fun company => [joinedRow movie cast company]) =
        xs.map (joinedRow movie cast) := by
    induction xs <;> simp_all
  have h := rangeAppend_spec values.val (fun company => [joinedRow movie cast company])
    append hstep ⟨start, stop⟩ out hstart hstop (by simpa [hmap, companySlice] using hcap)
  simp only [q24.CompanyIndex.emit_loop0_loop0, q24.CompanyIndex.emit_loop0_loop0.body,
    append, bind_assoc, joinedRow, companySlice] at *
  simp only [hmap] at h
  exact h

private theorem emitTitles_spec (values : alloc.vec.Vec I32)
    (movie cast : I32) (start stop count : Usize) (out : alloc.vec.Vec RowCiTMc)
    (hstart : start.val ≤ stop.val) (hstop : stop.val ≤ values.val.length)
    (hcap : out.val.length +
      (repeatedRows count.val movie cast (companySlice values start stop)).length ≤ Usize.max) :
    q24.CompanyIndex.emit_loop0 ⟨0#usize, count⟩ values movie cast out start stop ⦃ result =>
      result.val = out.val ++ repeatedRows count.val movie cast (companySlice values start stop) ⦄ := by
  let companies := companySlice values start stop
  let chunk := companies.map (joinedRow movie cast)
  have hstep (i : Usize) (_ : i.val < (List.replicate count.val ()).length)
      (v : alloc.vec.Vec RowCiTMc) (hc : v.val.length + chunk.length ≤ Usize.max) :
      q24.CompanyIndex.emit_loop0_loop0 ⟨start, stop⟩ values movie cast v ⦃ result =>
        result.val = v.val ++ chunk ⦄ := by
    apply emitCompanies_spec values movie cast start stop v hstart hstop
    simpa [chunk, companies] using hc
  have hchunks :
      (List.replicate count.val ()).flatMap (fun _ => chunk) =
        repeatedRows count.val movie cast companies := by
    simp [repeatedRows, chunk, List.flatMap_def]
  have h := rangeAppend_spec (List.replicate count.val ()) (fun _ => chunk)
    (fun _ => q24.CompanyIndex.emit_loop0_loop0 ⟨start, stop⟩ values movie cast)
    hstep ⟨0#usize, count⟩ out (by simp) (by simp)
    (by simpa [hchunks, companies] using hcap)
  simp [hchunks, companies] at h
  unfold q24.CompanyIndex.emit_loop0 q24.CompanyIndex.emit_loop0.body
  exact h

/-- A successful lookup supplies the count and bounds read by the emitter.
    A positive title count makes the company segment contain exactly the matching company IDs. -/
def CompanyIndexMatches (db : CompactDb) (index : q24.CompanyIndex) : Prop :=
  ∀ movie : I32, index.keys.lookup movie ⦃ group =>
    match group with
    | none => matchingCompanies db movie = []
    | some g =>
      ∃ start stop count : Usize,
        index.companies.offsets.val[g.val]? = some start ∧
        index.companies.offsets.val[g.val + 1]? = some stop ∧
        index.title_counts.val[g.val]? = some count ∧
        start.val ≤ stop.val ∧ stop.val ≤ index.companies.values.val.length ∧
        count.val = (matchingTitles db movie).length ∧
        (count.val ≠ 0 → companySlice index.companies.values start stop = matchingCompanies db movie) ⦄

theorem index_of_getElem? {α : Type} (v : alloc.vec.Vec α) (i : Usize) {x : α}
    (hx : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ y => y = x ⦄ := by
  have hi : i.val < v.val.length := List.getElem?_eq_some_iff.mp hx |>.choose
  apply spec_mono (alloc.vec.Vec.index_usize_spec v i hi)
  intro y hy
  exact hy.trans (Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hx))

theorem emit_spec (db : CompactDb) (index : q24.CompanyIndex) (hm : CompanyIndexMatches db index)
    (movie cast : I32) (out : alloc.vec.Vec RowCiTMc)
    (hcap : out.val.length + (repeatedRows (matchingTitles db movie).length movie cast
      (matchingCompanies db movie)).length ≤ Usize.max) :
    index.emit movie cast out ⦃ result =>
      result.val = out.val ++ repeatedRows (matchingTitles db movie).length movie cast
        (matchingCompanies db movie) ⦄ := by
  unfold q24.CompanyIndex.emit
  apply spec_bind (hm movie)
  intro group hg
  cases group with
  | none =>
    change matchingCompanies db movie = [] at hg
    simp [spec_ok, repeatedRows, hg]
  | some g =>
    obtain ⟨start, stop, count, hs, he, hc, hse, hlen, hcount, hslice⟩ := hg
    apply spec_bind (index_of_getElem? _ _ hs)
    intro s h
    simp only [h]
    have hb : g.val + 1 < index.companies.offsets.val.length :=
      (List.getElem?_eq_some_iff.mp he).choose
    have hmax := index.companies.offsets.property
    have hadd : g + 1#usize ⦃ next => next.val = g.val + 1 ⦄ := by
      apply spec_mono (Usize.add_spec (x := g) (y := 1#usize) (by simp; omega))
      intro next h
      simpa using h
    apply spec_bind hadd
    intro next hnext
    apply spec_bind (index_of_getElem? _ next (by simpa [hnext] using he))
    intro e heq
    simp only [heq]
    apply spec_bind (index_of_getElem? _ _ hc)
    intro c hc'
    simp only [hc']
    have hrows : repeatedRows count.val movie cast
        (companySlice index.companies.values start stop) =
        repeatedRows (matchingTitles db movie).length movie cast (matchingCompanies db movie) := by
      by_cases hz : count.val = 0
      · simp [repeatedRows, hz, ← hcount]
      · rw [hslice hz, hcount]
    apply spec_mono (emitTitles_spec _ movie cast start stop count out hse hlen
      (by simpa [hrows] using hcap))
    intro result hr
    simpa [hrows] using hr

end JoblightCompactRowQ24_optimized
