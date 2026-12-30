import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Counts
import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Filter
import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Execution

open Aeneas Aeneas.Std
open joblight_optimized_compact_q30
open optimized.compact.q30

namespace JoblightCompactRowQ30_optimized

def GroupedCompanies (keys : List I32) (rows : List (I32 × I32))
    (column : optimized.join.GroupColumn) : Prop :=
  ∀ (i : Nat) key, keys[i]? = some key → ∃ first last : Usize,
    column.offsets.val[i]? = some first ∧ column.offsets.val[i + 1]? = some last ∧
    first.val ≤ last.val ∧ last.val ≤ column.values.val.length ∧
    rangeRows column.values first.val last.val = (matchesKey key rows).map Prod.snd

theorem eligible_count (titles : List TitleRow) (key : I32) :
    (matchesKey key (eligibleTitles titles)).length =
      (titles.filter fun t => decide (t.id = key ∧ t.production_year.val > 1990)).length := by
  induction titles with
  | nil => rfl
  | cons title rest ih =>
    simp only [eligibleTitles, matchesKey] at ih ⊢
    by_cases hy : title.production_year.val > 1990 <;> by_cases hk : title.id = key <;>
      simp [hy, hk, ih]

theorem castAnswers_replicate (db : CompactDb) (cast : I32 × I32) :
    castAnswers db cast = (List.replicate
      (matchesKey cast.1 (eligibleTitles db.titles.val)).length
      (((matchesKey cast.1 db.movie_companies.val).map Prod.snd).map (makeRow cast.1 cast.2))).flatten := by
  rw [eligible_count, List.map_map]
  unfold castAnswers
  generalize db.titles.val.filter _ = titles
  induction titles with
  | nil => rfl
  | cons title rest ih => simp [List.replicate_succ, ih, matchesKey, Function.comp_def, makeRow]

theorem fallback_matches (db : CompactDb) (index : optimized.q30.TitleIndex)
    (hkeys : KeyMatches (eligibleTitles db.titles.val) index.keys)
    (hcounts : ColumnCounts index.keys.keys.val (eligibleTitles db.titles.val) index.title_counts)
    (hgroup : GroupedCompanies index.keys.keys.val db.movie_companies.val index.companies) :
    FallbackMatches db index := by
  intro cast
  apply WP.spec_mono (hkeys.2.2 cast.1).1
  intro found hf
  cases found with
  | none =>
    have hnot : cast.1 ∉ (eligibleTitles db.titles.val).map Prod.fst := hf
    have hz : matchesKey cast.1 (eligibleTitles db.titles.val) = [] := by
      rw [matchesKey, List.filter_eq_nil_iff]
      intro row hr
      have hn : row.1 ≠ cast.1 := by
        intro he
        exact hnot (he ▸ List.mem_map_of_mem hr)
      simp [hn]
    simp [castAnswers_replicate, hz]
  | some ordinal =>
    have hget : index.keys.keys.val[ordinal.val]? = some cast.1 := hf
    obtain ⟨count, hc, hcval⟩ := hcounts.2 _ _ hget
    obtain ⟨first, last, hf, hl, hs, he, hr⟩ := hgroup _ _ hget
    exact ⟨first, last, count, hf, hl, hc, hs, he, by rw [hr, hcval, castAnswers_replicate]⟩

theorem fallback_new_of_grouped (db : CompactDb)
    (titles : alloc.vec.Vec (I32 × I32)) (ht : titles.val = eligibleTitles db.titles.val)
    (hgroup : ∀ keys : optimized.index.KeyIndex, KeyMatches titles.val keys →
      ∀ group_ids : alloc.vec.Vec Usize, GroupIds keys.keys.val.length group_ids →
        optimized.join.group_column db.movie_companies keys group_ids keys.keys.len ⦃ col =>
          GroupedCompanies keys.keys.val db.movie_companies.val col ⦄) :
    optimized.q30.TitleIndex.new titles db.movie_companies ⦃ idx => FallbackMatches db idx ⦄ := by
  unfold optimized.q30.TitleIndex.new optimized.index.KeyIndex.len
  step with key_index_new titles as ⟨keys, hk⟩
  step with fallback_filled as ⟨zeros, hz⟩
  step with make_group_ids as ⟨ids, hids⟩
  have hz' : zeros.val = List.replicate keys.keys.val.length 0#usize := hz
  have hids' : GroupIds keys.keys.val.length ids := hids
  step with count_titles titles keys hk zeros hz' as ⟨counts, hc⟩
  step with hgroup keys hk ids hids' as ⟨col, hm⟩
  apply fallback_matches
  · simpa only [ht] using hk
  · simpa only [ht] using hc
  · exact hm

end JoblightCompactRowQ30_optimized
