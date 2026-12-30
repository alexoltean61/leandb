import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Auxs.Pack
import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Auxs.Fol

open Aeneas Aeneas.Std joblight_optimized_compact_q61
open scoped JoblightCompactRowQ61_optimized

namespace JoblightCompactRowQ61_optimized

open optimized.compact.q61 optimized.q61 schema

theorem hasTitle_iff (titles : List I32) (key : I32) :
    HasKey (titlePairs titles) key ↔ key ∈ titles := by
  simp [HasKey, titlePairs]

theorem mem_titlePairs (titles : List I32) (key id : I32) :
    (key, id) ∈ titlePairs titles ↔ key ∈ titles ∧ id = key := by
  simp only [titlePairs, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, rfl, rfl⟩
    exact ⟨hk, rfl⟩
  · rintro ⟨hk, rfl⟩
    exact ⟨_, hk, rfl, rfl⟩

theorem mem_infoPairs (input : List MovieInfo) (ty key id : I32) :
    (key, id) ∈ infoPairs ty input ↔
      ∃ row ∈ input, row.movie_id = key ∧ row.id = id ∧ row.info_type_id = ty := by
  simp only [infoPairs, List.mem_map, List.mem_filter, Prod.mk.injEq, decide_eq_true_eq]
  constructor
  · rintro ⟨row, ⟨hm, ht⟩, hk, hi⟩
    exact ⟨row, hm, hk, hi, ht⟩
  · rintro ⟨row, hm, hk, hi, ht⟩
    exact ⟨row, ⟨hm, ht⟩, hk, hi⟩

theorem matches_iff_values (db : CompactDb) (r : RowTMiMiIdxCiMk) :
    Matches db r ↔
      r.t_id ∈ valuesFor (titlePairs db.title_ids.val) r.t_id ∧
      r.mi_id ∈ valuesFor (infoPairs 3#i32 db.movie_infos.val) r.t_id ∧
      r.mi_idx_id ∈ valuesFor (infoPairs 100#i32 db.movie_info_idxs.val) r.t_id ∧
      r.ci_id ∈ valuesFor db.cast_infos.val r.t_id ∧
      r.mk_id ∈ valuesFor db.movie_keywords.val r.t_id := by
  simp only [Matches, mem_valuesFor, mem_titlePairs, mem_infoPairs, and_true]

theorem Packed.unretain (rows : List PairRow) (p : I32 → Prop) (h : Packed col keys (retainRows p rows))
    (hp : ∀ k ∈ keys, p k) :
    Packed col keys rows := by
  classical
  refine ⟨h.1, ?_⟩
  intro g hg
  rw [h.2 g hg]
  have hkey := hp keys[g] (List.getElem_mem hg)
  simp only [valuesFor, retainRows, List.filter_filter]
  congr 2
  funext row
  by_cases he : row.1 = keys[g] <;> simp [he, hkey]

def Eligible (db : CompactDb) (key : I32) : Prop :=
  HasKey (infoPairs 100#i32 db.movie_info_idxs.val) key ∧
    HasKey (titlePairs db.title_ids.val) key ∧
    HasKey (infoPairs 3#i32 db.movie_infos.val) key ∧
    HasKey db.movie_keywords.val key ∧
    HasKey db.cast_infos.val key

structure PackedDb (cols : Columns) (db : CompactDb) (keys : List I32) : Prop where
  titles : Packed cols.titles keys (titlePairs db.title_ids.val)
  info : Packed cols.info keys (infoPairs 3#i32 db.movie_infos.val)
  info_idx : Packed cols.info_idx keys (infoPairs 100#i32 db.movie_info_idxs.val)
  cast : Packed cols.cast keys db.cast_infos.val
  keywords : Packed cols.keywords keys db.movie_keywords.val

theorem PackedDb.validColumns (h : PackedDb cols db keys)
    (hkeys : ∀ k ∈ keys, Eligible db k) :
    ValidColumns cols keys.length := by
  refine ⟨h.titles.1, h.info.1, h.info_idx.1, h.cast.1, h.keywords.1, ?_⟩
  intro g hg
  obtain ⟨⟨x, hx⟩, _, _, ⟨k, hk⟩, ⟨c, hc⟩⟩ := hkeys keys[g] (List.getElem_mem hg)
  rw [← groupValues_length, ← groupValues_length, ← groupValues_length,
    h.info_idx.2 g hg, h.cast.2 g hg, h.keywords.2 g hg]
  exact ⟨List.length_pos_of_mem ((mem_valuesFor _ _ _).mpr hx),
    List.length_pos_of_mem ((mem_valuesFor _ _ _).mpr hc),
    List.length_pos_of_mem ((mem_valuesFor _ _ _).mpr hk)⟩

theorem grouped_mem_iff (h : PackedDb cols db keys)
    (hkeys : ∀ k, k ∈ keys ↔ Eligible db k)
    (groups : Usize) (hlen : keys.length = groups.val) (r : RowTMiMiIdxCiMk) :
    r ∈ groupedRows cols ⟨0#usize, groups⟩ ↔ Matches db r := by
  rw [mem_groupedRows, matches_iff_values]
  have hz : (0#usize : Usize).val = 0 := by simp
  simp only [hz, Nat.zero_le, true_and, ← hlen]
  constructor
  · rintro ⟨g, hg, ht, hm, hx, hc, hk⟩
    rw [h.titles.2 g hg, mem_valuesFor, mem_titlePairs] at ht
    have he : r.t_id = keys[g] := ht.2
    rw [he]
    rw [h.info.2 g hg] at hm
    rw [h.info_idx.2 g hg] at hx
    rw [h.cast.2 g hg] at hc
    rw [h.keywords.2 g hg] at hk
    exact ⟨(mem_valuesFor _ _ _).mpr ((mem_titlePairs _ _ _).mpr ⟨ht.1, rfl⟩), hm, hx, hc, hk⟩
  · rintro ⟨ht, hm, hx, hc, hk⟩
    have hel : Eligible db r.t_id := ⟨⟨_, (mem_valuesFor _ _ _).mp hx⟩,
      ⟨_, (mem_valuesFor _ _ _).mp ht⟩, ⟨_, (mem_valuesFor _ _ _).mp hm⟩,
      ⟨_, (mem_valuesFor _ _ _).mp hk⟩, ⟨_, (mem_valuesFor _ _ _).mp hc⟩⟩
    obtain ⟨g, hget⟩ := List.mem_iff_getElem?.mp ((hkeys _).mpr hel)
    obtain ⟨hg, he⟩ := List.getElem?_eq_some_iff.mp hget
    refine ⟨g, hg, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [h.titles.2 _ hg, he] using ht
    · simpa only [h.info.2 _ hg, he] using hm
    · simpa only [h.info_idx.2 _ hg, he] using hx
    · simpa only [h.cast.2 _ hg, he] using hc
    · simpa only [h.keywords.2 _ hg, he] using hk

def answerWeight (db : CompactDb) (t : I32) : Nat :=
  (valuesFor (infoPairs 3#i32 db.movie_infos.val) t).length *
    (valuesFor (infoPairs 100#i32 db.movie_info_idxs.val) t).length *
    (valuesFor db.cast_infos.val t).length *
    (valuesFor db.movie_keywords.val t).length

theorem valuesFor_info_length (input : List MovieInfo) (ty key : I32) :
    (valuesFor (infoPairs ty input) key).length =
      (input.filter fun row => decide (row.movie_id = key ∧ row.info_type_id = ty)).length := by
  induction input with
  | nil => rfl
  | cons row rows ih =>
    rw [show row :: rows = [row] ++ rows from rfl, infoPairs_append, valuesFor_append,
      List.filter_append, List.length_append, List.length_append, ih]
    by_cases h : row.info_type_id = ty <;> by_cases hk : row.movie_id = key <;>
      simp [infoPairs, valuesFor, h, hk]

theorem valuesFor_titles_length (titles : List I32) (key : I32) :
    (valuesFor (titlePairs titles) key).length = (titles.filter fun id => decide (id = key)).length := by
  induction titles with
  | nil => rfl
  | cons t ts ih =>
    rw [show t :: ts = [t] ++ ts from rfl]
    simp only [titlePairs, List.map_append] at ih ⊢
    rw [valuesFor_append, List.filter_append, List.length_append, List.length_append, ih]
    by_cases h : t = key <;> simp [valuesFor, h]

theorem answerCount_weights (db : CompactDb) :
    answerCount db = (db.title_ids.val.map (answerWeight db)).sum := by
  unfold answerCount
  congr 1
  apply List.map_congr_left
  intro key _
  simp only [answerWeight, valuesFor_info_length]
  have h3 (row : MovieInfo) : row.info_type_id = 3#i32 ↔ row.info_type_id.val = 3 := by scalar_tac
  have h100 (row : MovieInfo) : row.info_type_id = 100#i32 ↔ row.info_type_id.val = 100 := by scalar_tac
  simp only [h3, h100, valuesFor, List.length_map]

private theorem weight_partition (titles : List I32) (key : I32) (weight : I32 → Nat) :
    (titles.map weight).sum =
      (titles.filter fun id => decide (id = key)).length * weight key +
        ((titles.filter fun id => decide (id ≠ key)).map weight).sum := by
  induction titles with
  | nil => simp
  | cons t ts ih =>
    by_cases h : t = key
    · subst t
      simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_true, if_true,
        ne_self_iff_false, decide_false, Bool.false_eq_true, if_false, List.length_cons,
        Nat.add_mul, Nat.one_mul, ih]
      omega
    · have hd : decide (t ≠ key) = true := decide_eq_true h
      simp only [List.map_cons, List.sum_cons, List.filter_cons, h, hd, if_true,
        decide_false, Bool.false_eq_true, if_false, ih]
      omega

private theorem sum_by_keys_le (keys titles : List I32) (weight : I32 → Nat)
    (hn : keys.Nodup) :
    (keys.map fun key => (titles.filter fun id => decide (id = key)).length * weight key).sum ≤
      (titles.map weight).sum := by
  induction keys generalizing titles with
  | nil => simp
  | cons k keys ih =>
    obtain ⟨hk, hnd⟩ := List.nodup_cons.mp hn
    let other := titles.filter fun id => decide (id ≠ k)
    have hsame :
        (keys.map fun key => (titles.filter fun id => decide (id = key)).length * weight key) =
          (keys.map fun key => (other.filter fun id => decide (id = key)).length * weight key) := by
      apply List.map_congr_left
      intro key hm
      have hne : key ≠ k := fun e => hk (e ▸ hm)
      simp only [other, List.filter_filter]
      congr 3
      funext id
      by_cases he : id = key <;> simp [he, hne]
    simp only [List.map_cons, List.sum_cons, hsame]
    rw [weight_partition titles k weight]
    exact Nat.add_le_add_left (ih other hnd) _

private theorem range_length_sum (keys : List I32) (rows : Nat → List α) (cost : I32 → Nat)
    (g : Nat) (h : ∀ j (hj : j < keys.length), (rows j).length = cost keys[j]) :
    (rangeRows g keys.length rows).length = ((keys.drop g).map cost).sum := by
  by_cases hg : g < keys.length
  · rw [rangeRows_next _ _ _ hg, List.length_append, List.drop_eq_getElem_cons hg,
      List.map_cons, List.sum_cons, h g hg, range_length_sum keys rows cost (g + 1) h]
  · simp [rangeRows_done _ _ _ (by omega : keys.length ≤ g), List.drop_eq_nil_of_le (by omega : keys.length ≤ g)]
termination_by keys.length - g

theorem grouped_length_le (cols : Columns) (db : CompactDb) (keys : List I32)
    (groups : Usize) (hlen : keys.length = groups.val) (hn : keys.Nodup)
    (h : PackedDb cols db keys) :
    (groupedRows cols ⟨0#usize, groups⟩).length ≤ answerCount db := by
  let cost (k : I32) := (db.title_ids.val.filter fun id => decide (id = k)).length * answerWeight db k
  have hc (g : Nat) (hg : g < keys.length) :
      (titleRows cols (groupRange cols.titles g) g).length = cost keys[g] := by
    rw [titleRows_length]
    change groupSize cols.titles g * groupSize cols.info g * groupSize cols.info_idx g *
      groupSize cols.cast g * groupSize cols.keywords g = _
    rw [← groupValues_length, ← groupValues_length, ← groupValues_length,
      ← groupValues_length, ← groupValues_length, h.titles.2 g hg, h.info.2 g hg,
      h.info_idx.2 g hg, h.cast.2 g hg, h.keywords.2 g hg, valuesFor_titles_length]
    simp only [cost, answerWeight, Nat.mul_assoc]
  rw [answerCount_weights]
  change (rangeRows 0 groups.val fun g => titleRows cols (groupRange cols.titles g) g).length ≤ _
  rw [← hlen, range_length_sum keys _ cost 0 hc, List.drop_zero]
  exact sum_by_keys_le keys db.title_ids.val (answerWeight db) hn

end JoblightCompactRowQ61_optimized
