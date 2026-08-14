import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Range
import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Auxs.Fol

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_optimized_compact_q30.schema joblight_optimized_compact_q30.optimized.compact.q30
open joblight_optimized_compact_q30.optimized.q30 (YEAR_GT)

namespace JoblightCompactRowQ30_optimized

def qualifiedTitles (titles : List TitleRow) : List KeyRow :=
  (titles.filter fun title => decide (title.production_year.val > 1990)).map
    fun title => (title.id, title.id)

def joinedRows (titles companies casts : List KeyRow) : List RowTCiMc :=
  casts.flatMap (castRows titles companies)

theorem qualifiedTitles_length_le (titles : List TitleRow) :
    (qualifiedTitles titles).length ≤ titles.length := by
  simp [qualifiedTitles, List.length_filter_le]

theorem qualified_titles_spec (source : Vec TitleRow) :
    q30_compact_loop0 {start := 0#usize, «end» := source.len} source (Vec.new KeyRow)
      ⦃ out => out.val = qualifiedTitles source.val ⦄ := by
  unfold q30_compact_loop0
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, out⟩ => iter.end = source.len ∧ iter.start ≤ iter.end ∧
      out.val = qualifiedTitles (source.val.take iter.start.val))
    (measure := fun (iter, _) => iter.end.val - iter.start.val)
  · rintro ⟨iter, out⟩ ⟨hend, hstart, hout⟩
    dsimp only
    unfold q30_compact_loop0.body
    step
    split
    · simp only [WP.spec_ok]
      have he : iter.start.val = source.val.length := by grind
      simpa [he] using hout
    next i =>
      simp at o_post1
      step as ⟨title, htitle⟩
      have hg : source.val[iter.start.val]? = some title := by grind
      have ht : source.val.take iter1.start.val =
          source.val.take iter.start.val ++ [title] := by
        rw [o_post1.2.2, List.take_add_one, hg]
        rfl
      simp only [YEAR_GT]
      split
      next hyear =>
        have hy : title.production_year.val > 1990 := by scalar_tac
        have hle := qualifiedTitles_length_le (source.val.take iter.start.val)
        have hbound := List.length_take_le iter.start.val source.val
        have hs := source.property
        have hcap : out.val.length < Usize.max := by rw [hout]; grind
        step as ⟨out1, hout1⟩
        exact ⟨by grind, by grind, by
          simp [qualifiedTitles, ht, hout1, hout, hy], by grind⟩
      next hyear =>
        have hy : ¬ title.production_year.val > 1990 := by scalar_tac
        exact ⟨by grind, by grind, by simp [qualifiedTitles, ht, hout, hy], by grind⟩
  · simp [qualifiedTitles]

private theorem payloads_eq_map_filter {α : Type} [DecidableEq α]
    (rows : List (α × I32)) (key : α) :
    payloads rows key = (rows.filter fun row => decide (row.1 = key)).map Prod.snd := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    by_cases h : row.1 = key <;> simp [payloads, h] at ih ⊢ <;> try rw [ih]

private theorem qualified_key_count (titles : List TitleRow) (key : I32) :
    titleCount (qualifiedTitles titles) key =
      (titles.filter fun title =>
        decide (title.id = key ∧ title.production_year.val > 1990)).length := by
  rw [titleCount, payloads_eq_map_filter, List.length_map]
  unfold qualifiedTitles
  rw [List.filter_map, List.length_map, List.filter_filter]
  simp

/-- Each cast row contributes the product of its matching title and company counts. -/
theorem joined_rows_length (db : CompactDb) :
    (joinedRows (qualifiedTitles db.titles.val) db.movie_companies.val db.cast_infos.val).length =
      answerCount db := by
  rw [joinedRows, List.length_flatMap]
  unfold answerCount
  congr 1
  apply List.map_congr_left
  intro cast _
  simp [castRows, projectedRows, qualified_key_count, payloads_eq_map_filter]

private theorem payloads_membership (companies : List KeyRow) (movie id : I32) :
    id ∈ payloads companies movie ↔ (movie, id) ∈ companies := by
  simp only [payloads, List.mem_filterMap]
  constructor
  · rintro ⟨⟨key, value⟩, hmem, h⟩
    split at h
    · simp_all
    · cases h
  · intro h
    exact ⟨(movie, id), h, by simp⟩

private theorem qualified_count_pos (titles : List TitleRow) (movie : I32) :
    0 < titleCount (qualifiedTitles titles) movie ↔
      ∃ title ∈ titles, title.id = movie ∧ title.production_year.val > 1990 := by
  rw [qualified_key_count]
  simp [List.length_pos_iff_exists_mem]

/-- A row in the list model gives concrete join witnesses, and each FOL answer
provides witnesses that the list model enumerates. -/
theorem joined_rows_membership (db : CompactDb) (tuple : DBTuple (sorts q30_fol)) :
    (∃ row ∈ joinedRows (qualifiedTitles db.titles.val) db.movie_companies.val db.cast_infos.val,
      (↟row : DBTuple (sorts q30_fol)) = tuple) ↔ tuple ∈ q30_fol.output ↟db := by
  rw [q30_fol_membership]
  simp only [joinedRows, List.mem_flatMap, castRows, repeatedRows, List.mem_flatten,
    List.mem_replicate, projectedRows]
  constructor
  · rintro ⟨row, ⟨cast, hcast, chunk, ⟨hn, rfl⟩, hchunk⟩, htuple⟩
    obtain ⟨id, hid, rfl⟩ := List.mem_map.mp hchunk
    exact ⟨cast, hcast, id, (qualified_count_pos _ _).mp (Nat.pos_of_ne_zero hn),
      (payloads_membership _ _ _).mp hid, htuple⟩
  · rintro ⟨cast, hcast, id, htitle, hcompany, htuple⟩
    have hn := (qualified_count_pos _ _).mpr htitle
    have hid := (payloads_membership _ _ _).mpr hcompany
    exact ⟨⟨cast.1, cast.2, id⟩,
      ⟨cast, hcast, _, ⟨Nat.ne_of_gt hn, rfl⟩, List.mem_map.mpr ⟨id, hid, rfl⟩⟩, htuple⟩

end JoblightCompactRowQ30_optimized
