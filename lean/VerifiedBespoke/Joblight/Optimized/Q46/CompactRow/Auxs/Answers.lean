import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Scan
import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Fol

open Aeneas Aeneas.Std
open joblight_optimized_compact_q46.optimized joblight_optimized_compact_q46.schema joblight_optimized_compact_q46.optimized.compact.q46

namespace JoblightCompactRowQ46_optimized

theorem mem_titleInput (db : CompactDb) (key id : I32) :
    (key, id) ∈ titleInput db ↔
      (∃ t ∈ db.titles.val, t.id = key ∧ 2008 < t.production_year.val ∧
        t.production_year.val < 2014) ∧ id = key := by
  simp only [titleInput, List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, he⟩
    unfold titlePair at he
    split at he
    next h =>
      cases Option.some.inj he
      exact ⟨⟨t, ht, rfl, by scalar_tac, by scalar_tac⟩, rfl⟩
    next => contradiction
  · rintro ⟨⟨t, ht, rfl, hlo, hhi⟩, rfl⟩
    have h : t.production_year > 2008#i32 ∧ t.production_year < 2014#i32 := by
      constructor <;> scalar_tac
    exact ⟨t, ht, by simp [titlePair, h]⟩

theorem mem_castInput (db : CompactDb) (key id : I32) :
    (key, id) ∈ castInput db ↔ ∃ ci ∈ db.cast_infos.val, ci.movie_id = key ∧ ci.id = id := by
  simp [castInput, castPair, List.mem_map]

theorem mem_infoInput (kind : I32) (xs : List MovieInfo) (key id : I32) :
    (key, id) ∈ xs.filterMap (infoPair kind) ↔
      ∃ x ∈ xs, x.movie_id = key ∧ x.id = id ∧ x.info_type_id.val = kind.val := by
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, he⟩
    unfold infoPair at he
    split at he
    next h =>
      cases Option.some.inj he
      exact ⟨x, hx, rfl, rfl, congrArg IScalar.val h⟩
    next => contradiction
  · rintro ⟨x, hx, rfl, rfl, hv⟩
    have he : x.info_type_id = kind := by scalar_tac
    exact ⟨x, hx, by simp [infoPair, he]⟩

theorem mem_payloads {α : Type} [DecidableEq α] (rows : List (α × I32)) (key : α) (id : I32) :
    id ∈ payloads rows key ↔ (key, id) ∈ rows := by
  simp only [payloads, List.mem_filterMap]
  constructor
  · rintro ⟨⟨k, v⟩, hm, he⟩
    split at he
    next h =>
      change k = key at h
      subst k
      cases Option.some.inj he
      exact hm
    next => contradiction
  · exact fun hm => ⟨(key, id), hm, by simp⟩


def groupData (db : CompactDb) (keys : List I32) (group : Nat) : PayloadColumns :=
  let key := keys[group]!
  ⟨payloads (titleInput db) key, payloads (infoInput db) key, payloads (seedInput db) key,
    payloads (castInput db) key⟩

theorem groupData_at (db : CompactDb) {keys : List I32} {g : Nat} {key : I32}
    (hk : keys[g]? = some key) :
    groupData db keys g = ⟨payloads (titleInput db) key, payloads (infoInput db) key,
      payloads (seedInput db) key, payloads (castInput db) key⟩ := by
  rw [groupData, List.getElem!_of_getElem? hk]

theorem rows0_membership (p : PayloadColumns) (row : RowTMiMiIdxCi) :
    row ∈ rows0 p ↔ row.t_id ∈ p.titles ∧ row.mi_id ∈ p.info ∧ row.mi_idx_id ∈ p.indices ∧
      row.ci_id ∈ p.cast := by
  simp only [rows0, rows1, rows2, rows3, List.mem_flatMap, List.mem_singleton]
  constructor
  · rintro ⟨t, ht, mi, hmi, idx, hidx, ci, hci, rfl⟩
    exact ⟨ht, hmi, hidx, hci⟩
  · rintro ⟨ht, hmi, hidx, hci⟩
    exact ⟨row.t_id, ht, row.mi_id, hmi, row.mi_idx_id, hidx, row.ci_id, hci, by cases row; rfl⟩

theorem allRows_membership (db : CompactDb) (keys : List I32)
    (hkeys : ∀ r : RowTMiMiIdxCi, JoinWitness db r → r.t_id ∈ keys) (row : RowTMiMiIdxCi) :
    row ∈ allRows keys.length (groupData db keys) ↔ JoinWitness db row := by
  simp only [allRows, rangeOutputs, Nat.sub_zero, Nat.zero_add, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨g, hg, hrow⟩
    rw [rows0_membership, groupData_at db (List.getElem?_eq_getElem hg)] at hrow
    rcases hrow with ⟨ht, hi, hx, hc⟩
    have ht' := (mem_titleInput db _ _).mp ((mem_payloads _ _ _).mp ht)
    have he : row.t_id = keys[g] := ht'.2
    refine ⟨he.symm ▸ ht'.1, ?_, ?_, ?_⟩
    · rw [he]
      exact (mem_infoInput 3#i32 _ _ _).mp ((mem_payloads _ _ _).mp hi)
    · rw [he]
      exact (mem_infoInput 101#i32 _ _ _).mp ((mem_payloads _ _ _).mp hx)
    · rw [he]
      exact (mem_castInput db _ _).mp ((mem_payloads _ _ _).mp hc)
  · intro hw
    obtain ⟨g, hg⟩ := List.mem_iff_getElem?.mp (hkeys row hw)
    refine ⟨g, (List.getElem?_eq_some_iff.mp hg).1, ?_⟩
    rw [rows0_membership, groupData_at db hg]
    exact ⟨(mem_payloads _ _ _).mpr ((mem_titleInput db _ _).mpr ⟨hw.1, rfl⟩),
      (mem_payloads _ _ _).mpr ((mem_infoInput 3#i32 _ _ _).mpr hw.2.1),
      (mem_payloads _ _ _).mpr ((mem_infoInput 101#i32 _ _ _).mpr hw.2.2.1),
      (mem_payloads _ _ _).mpr ((mem_castInput db _ _).mpr hw.2.2.2)⟩


theorem rows0_length (p : PayloadColumns) :
    (rows0 p).length = p.titles.length * p.info.length * p.indices.length * p.cast.length := by
  simp [rows0, rows1, rows2, rows3, List.length_flatMap, Nat.mul_assoc]

private theorem payload_info_length (rows : List MovieInfo) (kind key : I32) :
    (payloads (rows.filterMap (infoPair kind)) key).length =
      (rows.filter fun row => decide (row.movie_id = key ∧ row.info_type_id.val = kind.val)).length := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    by_cases hk : r.movie_id = key <;> by_cases ht : r.info_type_id = kind
    all_goals
      have hv : r.info_type_id.val = kind.val ↔ r.info_type_id = kind :=
        ⟨fun h => by scalar_tac, congrArg IScalar.val⟩
      simp [infoPair, payloads, hk, ht, hv] at ih ⊢
      omega

private theorem payload_cast_length (rows : List CastInfo) (key : I32) :
    (payloads (rows.map castPair) key).length =
      (rows.filter fun row => decide (row.movie_id = key)).length := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    by_cases hk : r.movie_id = key <;> simp [castPair, payloads, hk] at ih ⊢ <;> omega

private theorem sum_weight_partition (rows : List KeyRow) (keys : List I32)
    (hn : keys.Nodup) (weight : I32 → Nat) :
    (keys.map fun key => (payloads rows key).length * weight key).sum ≤
      (rows.map fun row => weight row.1).sum := by
  induction rows with
  | nil => simp [payloads]
  | cons r rs ih =>
    have hp (key : I32) :
        (payloads (r :: rs) key).length * weight key =
        (payloads rs key).length * weight key + if r.1 = key then weight r.1 else 0 := by
      by_cases hk : r.1 = key <;> simp [payloads, hk, Nat.add_mul, Nat.add_comm]
    simp only [List.map_cons, List.sum_cons]
    have hsum : ∀ ks : List I32, ks.Nodup →
        (ks.map fun key => (payloads (r :: rs) key).length * weight key).sum =
        (ks.map fun key => (payloads rs key).length * weight key).sum +
          (if r.1 ∈ ks then weight r.1 else 0) := by
      intro ks hnodup
      induction ks with
      | nil => simp
      | cons k ks ik =>
        obtain ⟨hk, hn'⟩ := List.nodup_cons.mp hnodup
        simp only [List.map_cons, List.sum_cons, hp k, ik hn', List.mem_cons]
        by_cases e : r.1 = k
        · subst k
          simp [hk]
          omega
        · simp [e]
          omega
    rw [hsum keys hn]
    split <;> omega

private theorem sum_group_indices {α : Type} [Inhabited α] (xs : List α) (f : α → Nat) :
    ((List.range xs.length).map fun i => f xs[i]!).sum = (xs.map f).sum := by
  have h := range_slice xs 0 xs.length (Nat.zero_le _) (Nat.le_refl _)
  simp only [Nat.sub_zero, Nat.zero_add, List.drop_zero, List.take_length] at h
  change ((List.range xs.length).map (f ∘ fun i => xs[i]!)).sum = _
  rw [← List.map_map, h]

theorem allRows_length_le_answerCount (db : CompactDb) (keys : List I32) (hn : keys.Nodup) :
    (allRows keys.length (groupData db keys)).length ≤ answerCount db := by
  let weight : I32 → Nat := fun key => (payloads (infoInput db) key).length *
    (payloads (seedInput db) key).length * (payloads (castInput db) key).length
  have hgroup : (allRows keys.length (groupData db keys)).length =
      (keys.map fun key => (payloads (titleInput db) key).length * weight key).sum := by
    unfold allRows rangeOutputs
    simp only [Nat.sub_zero, Nat.zero_add, List.length_flatMap, rows0_length]
    simpa only [groupData, weight, Nat.mul_assoc] using
      sum_group_indices keys (fun key => (payloads (titleInput db) key).length * weight key)
  rw [hgroup]
  apply (sum_weight_partition _ _ hn weight).trans
  have hweight (key : I32) :
      weight key =
        (db.movie_infos.val.filter fun row => decide (row.movie_id = key ∧ row.info_type_id.val = 3)).length *
        (db.movie_info_idxs.val.filter fun row => decide (row.movie_id = key ∧ row.info_type_id.val = 101)).length *
        (db.cast_infos.val.filter fun row => decide (row.movie_id = key)).length := by
    unfold weight infoInput seedInput castInput
    rw [payload_info_length, payload_info_length, payload_cast_length]
    rfl
  unfold titleInput answerCount
  generalize db.titles.val = titles
  induction titles with
  | nil => simp
  | cons t ts ih =>
    have he : (t.production_year > 2008#i32 ∧ t.production_year < 2014#i32) ↔
        (2008 < t.production_year.val ∧ t.production_year.val < 2014) := Iff.rfl
    by_cases ht : 2008 < t.production_year.val ∧ t.production_year.val < 2014
    · simp only [List.filterMap_cons, titlePair, if_pos (he.mpr ht), List.map_cons,
        List.sum_cons, if_pos ht, hweight]
      exact Nat.add_le_add_left (by simpa only [hweight, titlePair] using ih) _
    · simp only [List.filterMap_cons, titlePair, if_neg (fun h => ht (he.mp h)), List.map_cons,
        List.sum_cons, if_neg ht, Nat.zero_add]
      simpa only [hweight, titlePair] using ih


theorem routed_length_le (idx : index.KeyIndex) (keep : Usize → Bool) (rows : List KeyRow) :
    (routed idx keep rows).length ≤ rows.length :=
  List.length_filterMap_le _ _

theorem mem_routed (idx : index.KeyIndex) (keep : Usize → Bool) (rows : List KeyRow)
    (o : Usize) (id : I32) :
    (o,id) ∈ routed idx keep rows ↔
      ∃ key, (key,id) ∈ rows ∧ ordinalOf idx key = some o ∧ keep o = true := by
  simp only [routed, List.mem_filterMap]
  constructor
  · rintro ⟨⟨key,v⟩, hm, he⟩
    unfold route at he
    split at he
    · contradiction
    next o' ho =>
      split at he
      next hs =>
        cases Option.some.inj he
        exact ⟨key, hm, ho, hs⟩
      · contradiction
  · rintro ⟨key, hrow, ho, hs⟩
    exact ⟨(key,id), hrow, by simp only [route, ho, hs, if_true]⟩

theorem payloads_routed (idx : index.KeyIndex) (hl : LookupRep idx)
    (keep : Usize → Bool) (rows : List KeyRow) (key : I32) (o : Usize)
    (ho : idx.keys.val[o.val]? = some key) :
    payloads (routed idx keep rows) o = if keep o then payloads rows key else [] := by
  have hlookup := (ordinalOf_some idx hl key o).mpr ho
  induction rows with
  | nil => simp [routed, payloads]
  | cons row rows ih =>
    rcases row with ⟨k,id⟩
    by_cases hk : k = key
    · subst k
      cases h : keep o
      · simpa [routed, route, hlookup, payloads, h] using ih
      · simpa [routed, route, hlookup, payloads, h] using congrArg (List.cons id)
          (by simpa [routed, route, payloads, h] using ih)
    · cases h : ordinalOf idx k with
      | none => simpa [routed, route, h, payloads, hk] using ih
      | some o' =>
        have hne : o' ≠ o := by
          intro he
          subst o'
          exact hk (Option.some.inj (((ordinalOf_some idx hl k o).mp h).symm.trans ho))
        cases hkeep : keep o' <;>
          simpa [routed, route, h, hkeep, payloads, hne, hk] using ih

theorem selected_iff {counts : alloc.vec.Vec Usize} {n : Nat} {rows : List OrdinalRow}
    (hc : OrdinalCounts counts n rows) (o : Usize) (ho : o.val < n) :
    selected counts o = true ↔ 0 < (payloads rows o).length := by
  rw [← hc.count_eq o ho]
  constructor
  · intro h
    apply Nat.pos_of_ne_zero
    intro hz
    exact bne_iff_ne.mp h (UScalar.eq_of_val_eq hz)
  · intro h
    apply bne_iff_ne.mpr
    intro he
    have hv : counts.val[o.val]!.val = 0 := congrArg UScalar.val he
    exact (Nat.ne_of_gt h) hv

theorem routed_ordinal_bound (idx : index.KeyIndex) (hl : LookupRep idx)
    (keep : Usize → Bool) (rows : List KeyRow) :
    ∀ row ∈ routed idx keep rows, (row : OrdinalRow).1.val < idx.keys.val.length := by
  rintro ⟨o,id⟩ hr
  obtain ⟨key, _, hk, _⟩ := (mem_routed idx keep rows o id).mp hr
  exact (List.getElem?_eq_some_iff.mp ((ordinalOf_some idx hl key o).mp hk)).1

end JoblightCompactRowQ46_optimized
