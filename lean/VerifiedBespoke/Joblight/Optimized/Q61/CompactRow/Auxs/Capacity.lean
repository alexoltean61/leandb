import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Auxs.Answers

open Aeneas Aeneas.Std
open joblight_optimized_compact_q61.optimized.compact.q61 (CompactDb MovieInfo)

namespace JoblightCompactRowQ61_optimized

private theorem title_payloads_length (db : CompactDb) (key : I32) :
    (payloads (titleInput db) key).length =
      (db.title_ids.val.filter fun t => decide (t = key)).length := by
  unfold titleInput
  generalize db.title_ids.val = xs
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t = key <;> simp [payloads, titlePair, h] at ih ⊢ <;>
      exact ih

private theorem info_payloads_length (xs : List MovieInfo) (kind key : I32) :
    (payloads (xs.filterMap (projectInfo kind)) key).length =
      (xs.filter fun row => decide (row.movie_id = key ∧ row.info_type_id.val = kind.val)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases htype : x.info_type_id = kind
    · by_cases hkey : x.movie_id = key <;>
        simp [payloads, projectInfo, htype, hkey] at ih ⊢ <;> exact ih
    · have hv : x.info_type_id.val ≠ kind.val := by
        intro h
        apply htype
        scalar_tac
      simp [payloads, projectInfo, htype, hv] at ih ⊢
      exact ih

private theorem pair_payloads_length (xs : List KeyRow) (key : I32) :
    (payloads xs key).length = (xs.filter fun row => decide (row.1 = key)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hk : x.1 = key
    all_goals simpa [payloads, List.filter_cons, hk] using ih

private def weight (db : CompactDb) (key : I32) : Nat :=
  (payloads (infoInput db) key).length * (payloads (indexInput db) key).length *
  (payloads db.cast_infos.val key).length * (payloads db.movie_keywords.val key).length

private theorem weight_sum_eq (db : CompactDb) :
    (db.title_ids.val.map (weight db)).sum = answerCount db := by
  unfold answerCount
  congr 1
  apply List.map_congr_left
  intro key _
  unfold weight infoInput indexInput
  rw [info_payloads_length, info_payloads_length, pair_payloads_length, pair_payloads_length]
  rfl

private theorem sum_add_maps {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem single_key_weight_le (keys : List I32) (hn : keys.Nodup)
    (t : I32) (f : I32 → Nat) :
    (keys.map (fun key => if t = key then f key else 0)).sum ≤ f t := by
  induction keys with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨hnot, hnodup⟩ := List.nodup_cons.mp hn
    by_cases he : t = k
    · subst k
      have hz : (ks.map (fun key => if t = key then f key else 0)) = ks.map (fun _ => 0) := by
        apply List.map_congr_left
        intro key hm
        have hne : t ≠ key := fun h => hnot (h.symm ▸ hm)
        simp [hne]
      simp [hz]
    · simpa [he] using ih hnodup

private theorem title_group_weight_le (keys titles : List I32) (hn : keys.Nodup)
    (f : I32 → Nat) :
    (keys.map (fun key => (titles.filter fun t => decide (t = key)).length * f key)).sum ≤
      (titles.map f).sum := by
  induction titles with
  | nil => simp
  | cons t ts ih =>
    have hh : (fun key => ((t :: ts).filter fun t => decide (t = key)).length * f key) =
        (fun key => (if t = key then f key else 0) +
          (ts.filter fun t => decide (t = key)).length * f key) := by
      funext key
      by_cases he : t = key <;>
        simp [he, Nat.add_mul, Nat.add_comm]
    rw [hh, sum_add_maps]
    have := single_key_weight_le keys hn t f
    simp only [List.map_cons, List.sum_cons]
    omega

theorem allRows_capacity (db : CompactDb) (keys : List I32) (hn : keys.Nodup)
    (cap : AnswerCapacity db) :
    (allRows keys.length (groupData db keys)).length ≤ Usize.max := by
  have hkeys : (List.range keys.length).map (fun g => keys[g]!) = keys := by
    simpa using range_slice keys 0 keys.length (Nat.zero_le _) (Nat.le_refl _)
  have hrows : (fun g => (groupData db keys g).rows.length) =
      (fun g => (db.title_ids.val.filter fun t => decide (t = keys[g]!)).length *
        weight db keys[g]!) := by
    funext g
    unfold groupData PayloadColumns.rows weight
    rw [productRows_length, title_payloads_length]
    simp only [Nat.mul_assoc]
  unfold allRows
  rw [List.length_flatMap, hrows]
  have he := List.map_map (l := List.range keys.length) (f := fun g => keys[g]!)
    (g := fun key => (db.title_ids.val.filter fun t => decide (t = key)).length * weight db key)
  rw [hkeys] at he
  calc
    _ = (keys.map (fun key => (db.title_ids.val.filter fun t => decide (t = key)).length *
      weight db key)).sum := congrArg List.sum he.symm
    _ ≤ (db.title_ids.val.map (weight db)).sum :=
      title_group_weight_le keys db.title_ids.val hn (weight db)
    _ ≤ Usize.max := by rw [weight_sum_eq]; exact cap

end JoblightCompactRowQ61_optimized
