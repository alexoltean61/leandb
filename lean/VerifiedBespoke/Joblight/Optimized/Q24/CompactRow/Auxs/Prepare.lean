import VerifiedBespoke.Joblight.Optimized.Q24.CompactRow.Auxs.Groups
import VerifiedBespoke.Joblight.Optimized.Q24.CompactRow.Spec

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_optimized_compact_q24.optimized joblight_optimized_compact_q24.optimized.compact.q24 joblight_optimized_compact_q24.optimized.q24

namespace JoblightCompactRowQ24_optimized

set_option maxHeartbeats 2000000

def titleCount (titles : List I32) (key : I32) : Nat :=
  (titles.filter fun id => decide (id = key)).length

def hasTitle (titles : List I32) (key : I32) : Bool :=
  decide (0 < titleCount titles key)

theorem titleCount_pos (titles : List I32) (key : I32) :
    0 < titleCount titles key ↔ key ∈ titles := by
  rw [titleCount, ← List.ne_nil_iff_length_pos]
  constructor
  · intro h
    obtain ⟨id, hid⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨hm, he⟩ := List.mem_filter.mp hid
    exact (of_decide_eq_true he) ▸ hm
  · intro h hn
    have hh : key ∈ titles.filter (fun id => decide (id = key)) := by simp [h]
    simp [hn] at hh

theorem payloads_active (active : I32 → Bool) (rows : List KeyRow) (key : I32) :
    payloads (activeRows active rows) key =
      if active key then payloads rows key else [] := by
  induction rows with
  | nil => simp [activeRows, payloads]
  | cons row rows ih =>
    by_cases h : row.1 = key
    · obtain ⟨k,v⟩ := row
      simp at h
      subst k
      cases ha : active key <;> simp [activeRows, payloads, ha] at ih ⊢ <;> exact ih
    · cases ha : active row.1 <;>
        simpa [activeRows, payloads, ha, h] using ih

private def titlePayloads (titles : List I32) : List KeyRow :=
  titles.map fun id => (id, 0#i32)

private theorem titleCount_eq (titles : List I32) (key : I32) :
    (payloads (titlePayloads titles) key).length = titleCount titles key := by
  induction titles with
  | nil => rfl
  | cons id titles ih =>
    by_cases h : id = key <;> simp [titlePayloads, titleCount, payloads, h] at ih ⊢ <;>
      omega

def TitleCounts (keys : List I32) (titles : List I32) (counts : Vec Usize) : Prop :=
  CountsRep counts keys (titlePayloads titles)

def TitleCodes (keys : List I32) (titles : List I32) (codes : Vec Usize) : Prop :=
  codes.val.map (fun x => x.val) = (List.range keys.length).map fun group =>
    match keys[group]? with
    | none => 0
    | some key => if hasTitle titles key then group + 1 else 0

theorem title_counts_get {group : Nat} (h : TitleCounts keys titles counts)
    (hk : keys[group]? = some key) :
    ∃ n : Usize, counts.val[group]? = some n ∧ n.val = titleCount titles key := by
  have hh := congrArg (fun xs : List Nat => xs[group]?) h
  simp only [List.getElem?_map, hk, Option.map_some, titleCount_eq] at hh
  cases hg : counts.val[group]? with
  | none => simp [hg] at hh
  | some n => exact ⟨n, rfl, by simpa [hg] using hh⟩

private theorem titleCount_append (titles : List I32) (id key : I32) :
    titleCount (titles ++ [id]) key = titleCount titles key + if id = key then 1 else 0 := by
  by_cases h : id = key <;> simp [titleCount, List.filter_append, h]

private theorem title_codes_get (h : TitleCodes keys titles codes)
    (hk : keys[group]? = some key) :
    ∃ c : Usize, codes.val[group]? = some c ∧
      c.val = (if hasTitle titles key then group + 1 else 0) := by
  have hb := (List.getElem?_eq_some_iff.mp hk).1
  have hh := congrArg (fun xs : List Nat => xs[group]?) h
  simp only [List.getElem?_map, List.getElem?_range, hb, Option.map_some, hk] at hh
  cases hg : codes.val[group]? with
  | none => simp [hg] at hh
  | some c => exact ⟨c, rfl, by simpa [hg] using hh⟩

private theorem title_codes_update (h : TitleCodes keys titles codes)
    (hn : keys.Nodup) (hk : keys[group.val]? = some key) (hc : code.val = group.val + 1) :
    TitleCodes keys (titles ++ [key]) (codes.set group code) := by
  unfold TitleCodes at h ⊢
  simp only [Vec.set, List.map_set, h]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < keys.length
  · let id := keys[i]
    have hid : keys[i]? = some id := List.getElem?_eq_getElem hi
    simp only [List.getElem?_set, List.getElem?_map, List.getElem?_range, hi,
      Option.map_some, hid, List.length_map, List.length_range]
    by_cases he : group.val = i
    · subst i
      have heq : id = key := Option.some.inj (hid.symm.trans hk)
      simp [hc, hasTitle, titleCount_append, hi, heq]
    · have hne : key ≠ id := by
        intro e
        have hg := (List.getElem?_eq_some_iff.mp hk).2
        exact he (hn.getElem_inj_iff.mp (hg.trans (e.trans (List.getElem?_eq_some_iff.mp hid).2.symm)))
      simp [he, hasTitle, titleCount_append, hne]
  · simp [hi]

private theorem title_codes_absent (h : TitleCodes keys titles codes) (hk : key ∉ keys) :
    TitleCodes keys (titles ++ [key]) codes := by
  unfold TitleCodes at h ⊢
  rw [h]
  apply List.map_congr_left
  intro i _
  cases he : keys[i]? with
  | none => rfl
  | some id =>
    have hne : key ≠ id := fun e => hk (e ▸ List.mem_iff_getElem?.mpr ⟨i, he⟩)
    simp [hasTitle, titleCount_append, hne]

theorem company_titles_spec (titles : Vec I32) (keys : index.KeyIndex) (zeroes : Vec Usize)
    (hl : LookupRep keys) (hn : keys.keys.val.Nodup)
    (hz : zeroes.val = List.replicate keys.keys.val.length 0#usize)
    (hcap : keys.keys.val.length < Usize.max) :
    CompanyIndex.new_loop {start := 0#usize, «end» := titles.len} titles keys zeroes zeroes
      ⦃ pair => TitleCounts keys.keys.val titles.val pair.1 ∧
        TitleCodes keys.keys.val titles.val pair.2 ⦄ := by
  unfold CompanyIndex.new_loop
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, counts, codes⟩ => iter.end = titles.len ∧ iter.start ≤ iter.end ∧
      TitleCounts keys.keys.val (titles.val.take iter.start.val) counts ∧
      TitleCodes keys.keys.val (titles.val.take iter.start.val) codes)
    (measure := fun (iter, _, _) => iter.end.val - iter.start.val)
  · rintro ⟨iter, counts, codes⟩ ⟨hend, hstart, hcounts, hcodes⟩
    dsimp only
    unfold CompanyIndex.new_loop.body
    step
    split
    · simp only [WP.spec_ok]
      have he : iter.start.val = titles.val.length := by grind
      simpa [he] using And.intro hcounts hcodes
    next i =>
      simp at o_post1
      step as ⟨key, hkey⟩
      have hrow : titles.val[iter.start.val]? = some key := by grind
      have ht : titles.val.take iter1.start.val = titles.val.take iter.start.val ++ [key] := by
        rw [o_post1.2.2, List.take_add_one, hrow]
        rfl
      apply WP.spec_bind (hl key)
      intro ord hord
      cases ord with
      | none =>
        have hnone := hord.1.mp rfl
        refine ⟨by grind, by grind, ?_, ?_, by grind⟩
        · unfold TitleCounts CountsRep at *
          rw [ht, hcounts]
          apply List.map_congr_left
          intro id hmem
          have hne : key ≠ id := fun e => hnone (e ▸ hmem)
          simp [titlePayloads, payloads_append_row, hne]
        · rw [ht]
          exact title_codes_absent hcodes hnone
      | some group =>
        have hgroup := (hord.2 group).mp rfl
        obtain ⟨old, hold, holdval⟩ := title_counts_get hcounts hgroup
        obtain ⟨c, hc, _⟩ := title_codes_get hcodes hgroup
        have hg := (List.getElem?_eq_some_iff.mp hgroup).1
        have hidx := (List.getElem?_eq_some_iff.mp hold).1
        have hcidx := (List.getElem?_eq_some_iff.mp hc).1
        step as ⟨prev, back, hprev, hback⟩
        have hsame : prev = old := by grind
        subst prev
        have hsize : old.val + 1 ≤ Usize.max := by
          have hf := List.length_filter_le (p := fun id => decide (id = key))
            (titles.val.take iter.start.val)
          have hi : iter.start.val < titles.val.length := by grind
          have hm := titles.property
          have htlen := List.length_take_le iter.start.val titles.val
          simp only [titleCount] at holdval
          omega
        step as ⟨n, hn'⟩
        step as ⟨code, hcode⟩
        step as ⟨prev, back', hprev, hback'⟩
        rw [hback, hback']
        refine ⟨by grind, by grind, ?_, ?_, by grind⟩
        · unfold TitleCounts CountsRep at hcounts ⊢
          simp only [Vec.set, List.map_set, hcounts, ht, titlePayloads, List.map_append,
            List.map_cons, List.map_nil]
          rw [payload_counts_update _ _ hn (key, 0#i32) group.val hgroup]
          congr 1
          change n.val = (payloads (titlePayloads (titles.val.take iter.start.val)) key).length + 1
          rw [titleCount_eq, ← holdval]
          simpa only [(List.getElem?_eq_some_iff.mp hold).2] using hn'
        · rw [ht]
          exact title_codes_update hcodes hn hgroup (by scalar_tac)
  · refine ⟨rfl, by scalar_tac, ?_, ?_⟩
    · simp [TitleCounts, CountsRep, titlePayloads, hz, payloads]
    · have hr : zeroes.val.map (fun x => x.val) =
          (List.range keys.keys.val.length).map (fun _ => 0) := by
        simp [hz, List.map_const']
      unfold TitleCodes
      rw [hr]
      apply List.map_congr_left
      intro i _
      have hz' : (0#usize : Usize).val = 0 := by scalar_tac
      rw [hz', List.take_zero]
      cases keys.keys.val[i]? <;> simp [hasTitle, titleCount]

theorem title_group_codes (idx : index.KeyIndex) (titles : List I32) (codes : Vec Usize)
    (hl : LookupRep idx) (hnodup : idx.keys.val.Nodup) (hc : TitleCodes idx.keys.val titles codes) :
    GroupCodeRep idx codes idx.keys.val (hasTitle titles) := by
  intro key
  unfold join.group_code
  apply WP.spec_bind (hl key)
  intro found hf
  cases found with
  | none =>
    have hn := hf.1.mp rfl
    refine ⟨by simp [hn], ?_⟩
    intro group
    constructor
    · intro h
      scalar_tac
    · rintro ⟨h, _⟩
      exact (hn (List.mem_iff_getElem?.mpr ⟨group, h⟩)).elim
  | some group =>
    have hk := (hf.2 group).mp rfl
    obtain ⟨c, hc', hv⟩ := title_codes_get hc hk
    have hi : Vec.index_usize codes group = ok c := by simp [Vec.index_usize, hc']
    change Vec.index_usize codes group ⦃ code => _ ⦄
    rw [hi]
    simp only [WP.spec_ok, hv]
    have hm := List.mem_iff_getElem?.mpr ⟨group.val, hk⟩
    have hu : ∀ g, idx.keys.val[g]? = some key → g = group.val := by
      intro g hg
      exact hnodup.getElem_inj_iff.mp
        ((List.getElem?_eq_some_iff.mp hg).2.trans (List.getElem?_eq_some_iff.mp hk).2.symm)
    by_cases ha : hasTitle titles key = true
    · refine ⟨by simp [ha, hm], ?_⟩
      intro g
      rw [if_pos ha]
      exact ⟨fun e => ⟨by simpa [show g = group.val by omega] using hk, ha⟩,
        fun h => by rw [hu g h.1]⟩
    · simp [ha]

structure CompanyIndexRep (idx : CompanyIndex) (titles : List I32) (companies : List KeyRow) : Prop where
  keys : IndexRep idx.keys companies
  counts : TitleCounts idx.keys.keys.val titles idx.title_counts
  column : ColumnRep idx.companies idx.keys.keys.val (activeRows (hasTitle titles) companies)

theorem company_index_spec (titles : Vec I32) (companies : Vec KeyRow)
    (hcap : companies.val.length < Usize.max) :
    CompanyIndex.new titles companies ⦃ idx => CompanyIndexRep idx titles.val companies.val ⦄ := by
  unfold CompanyIndex.new
  step with index_new_spec as ⟨keys, hkeys, hlen, _⟩
  unfold index.KeyIndex.len
  rw [bind_tc_ok]
  step with filled_spec as ⟨zeroes, hz⟩
  have hlen' : keys.keys.val.length < Usize.max := by omega
  step with company_titles_spec titles keys zeroes hkeys.1 hkeys.2.1 hz hlen'
    as ⟨counts, codes, hcounts, hcodes⟩
  have hc := title_group_codes keys titles.val codes hkeys.1 hkeys.2.1 hcodes
  step with group_column_spec companies keys codes keys.keys.len keys.keys.val hkeys.2.1
    (hasTitle titles.val) hc rfl hcap hlen' as ⟨column, hcol⟩
  exact ⟨hkeys, hcounts, hcol⟩

end JoblightCompactRowQ24_optimized
