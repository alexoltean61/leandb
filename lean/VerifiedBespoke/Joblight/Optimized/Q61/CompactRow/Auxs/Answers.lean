import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Auxs.Codes
import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Auxs.Count
import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Auxs.Fol

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_optimized_compact_q61.optimized joblight_optimized_compact_q61.schema
open joblight_optimized_compact_q61.optimized.compact.q61 (CompactDb MovieInfo)

namespace JoblightCompactRowQ61_optimized

set_option maxHeartbeats 1500000

def titleInput (db : CompactDb) : List KeyRow := db.title_ids.val.map titlePair
def infoInput (db : CompactDb) : List KeyRow := db.movie_infos.val.filterMap (projectInfo 3#i32)
def indexInput (db : CompactDb) : List KeyRow := db.movie_info_idxs.val.filterMap (projectInfo 100#i32)

theorem infoPair_eq_projectInfo (kind : I32) (xs : List MovieInfo) :
    xs.flatMap (infoPair kind) = xs.filterMap (projectInfo kind) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases he : x.info_type_id = kind <;> simp [infoPair, projectInfo, he, ih]

theorem mem_titleInput (db : CompactDb) (key id : I32) :
    (key, id) ∈ titleInput db ↔ key ∈ db.title_ids.val ∧ id = key := by
  simp [titleInput, titlePair, List.mem_map]
  aesop

theorem mem_infoInput (kind : I32) (xs : List MovieInfo) (key id : I32) :
    (key, id) ∈ xs.filterMap (projectInfo kind) ↔
      ∃ x ∈ xs, x.movie_id = key ∧ x.id = id ∧ x.info_type_id.val = kind.val := by
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, he⟩
    unfold projectInfo at he
    split at he
    next h =>
      cases Option.some.inj he
      exact ⟨x, hx, rfl, rfl, congrArg IScalar.val h⟩
    next => contradiction
  · rintro ⟨x, hx, rfl, rfl, hv⟩
    have he : x.info_type_id = kind := by scalar_tac
    exact ⟨x, hx, by simp [projectInfo, he]⟩

theorem hasKey_iff (rows : List KeyRow) (key : I32) :
    hasKey rows key ↔ ∃ id, (key, id) ∈ rows := by
  constructor
  · intro h
    obtain ⟨⟨k, v⟩, hmem, hk⟩ := List.mem_map.mp h
    exact ⟨v, hk ▸ hmem⟩
  · rintro ⟨v, hv⟩
    exact List.mem_map_of_mem hv

theorem mem_payloads (rows : List KeyRow) (key id : I32) :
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

theorem payloads_positive {rows : List KeyRow} {key : I32} (h : hasKey rows key) :
    0 < (payloads rows key).length := by
  obtain ⟨id, hid⟩ := (hasKey_iff rows key).mp h
  exact List.length_pos_of_mem ((mem_payloads rows key id).mpr hid)

theorem payloads_screen (idx : index.KeyIndex) (levels : I32 → Nat) (stage : Usize)
    (rows : List KeyRow) (key : I32) (hk : eligible idx levels stage key) :
    payloads (screen idx levels stage rows) key = payloads rows key := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨k, v⟩
    by_cases he : k = key
    · subst k
      simp [screen, payloads, hk] at ih ⊢
      exact ih
    · by_cases keep : eligible idx levels stage k
      all_goals simpa [screen, payloads, List.filter_cons, he, keep] using ih

theorem screen_length_le (idx : index.KeyIndex) (levels : I32 → Nat) (stage : Usize)
    (rows : List KeyRow) : (screen idx levels stage rows).length ≤ rows.length :=
  List.length_filter_le _ _

def raiseStage (stage : Usize) (rows : List KeyRow) (levels : I32 → Nat) (key : I32) : Nat :=
  if key ∈ rows.map Prod.fst then stage.val else levels key

structure StageInvariant (idx : index.KeyIndex) (levels : I32 → Nat) (stage : Nat)
    (accept : I32 → Prop) : Prop where
  bound : ∀ key, levels key ≤ stage
  accepted : ∀ key, key ∈ idx.keys.val ∧ levels key = stage ↔ accept key

theorem eligible_iff {idx levels n accept} (h : StageInvariant idx levels n accept)
    (stage : Usize) (hs : stage.val = n + 1) (key : I32) :
    eligible idx levels stage key ↔ accept key := by
  have hb := h.bound key
  rw [← h.accepted key]
  unfold eligible
  constructor
  · rintro ⟨hm, hl⟩
    exact ⟨hm, by omega⟩
  · rintro ⟨hm, he⟩
    exact ⟨hm, by omega⟩

theorem advance_stage {idx levels n accept} (h : StageInvariant idx levels n accept)
    (stage : Usize) (hs : stage.val = n + 1) (raw : List KeyRow) :
    StageInvariant idx (raiseStage stage (screen idx levels stage raw) levels) stage.val
      (fun key => accept key ∧ hasKey raw key) := by
  constructor
  · intro key
    have hb := h.bound key
    unfold raiseStage
    split <;> omega
  · intro key
    have hh : hasKey (screen idx levels stage raw) key ↔ accept key ∧ hasKey raw key := by
      simp only [hasKey_iff, screen, List.mem_filter, decide_eq_true_eq]
      rw [← eligible_iff h stage hs key]
      constructor
      · rintro ⟨id, hm, he⟩
        exact ⟨he, id, hm⟩
      · rintro ⟨he, id, hm⟩
        exact ⟨id, hm, he⟩
    change (key ∈ idx.keys.val ∧
      (if hasKey (screen idx levels stage raw) key then stage.val else levels key) = stage.val) ↔ _
    rw [← hh]
    by_cases hk : hasKey (screen idx levels stage raw) key
    · have hm := ((eligible_iff h stage hs key).mpr (hh.mp hk).1).1
      rw [if_pos hk]
      simp [hm, hk]
    · have hb := h.bound key
      have hn : levels key ≠ stage.val := by omega
      rw [if_neg hk]
      simp [hn, hk]

theorem hasKey_screen {idx levels n accept} (h : StageInvariant idx levels n accept)
    (stage : Usize) (hs : stage.val = n + 1) {raw : List KeyRow} {key : I32}
    (ha : accept key) (hk : hasKey raw key) :
    hasKey (screen idx levels stage raw) key := by
  obtain ⟨id, hid⟩ := (hasKey_iff raw key).mp hk
  apply (hasKey_iff _ _).mpr
  exact ⟨id, List.mem_filter.mpr ⟨hid, decide_eq_true ((eligible_iff h stage hs key).mpr ha)⟩⟩

/-- The group model uses the original relations at each surviving key, so it
    preserves duplicates within every column. -/
def groupData (db : CompactDb) (keys : List I32) (g : Nat) : PayloadColumns :=
  let key := keys[g]!
  ⟨payloads (titleInput db) key, payloads (infoInput db) key, payloads (indexInput db) key,
    payloads db.cast_infos.val key, payloads db.movie_keywords.val key⟩

theorem groupData_at (db : CompactDb) {keys : List I32} {g : Nat} {key : I32}
    (hk : keys[g]? = some key) :
    groupData db keys g = ⟨payloads (titleInput db) key, payloads (infoInput db) key,
      payloads (indexInput db) key, payloads db.cast_infos.val key,
      payloads db.movie_keywords.val key⟩ := by
  rw [groupData, List.getElem!_of_getElem? hk]

theorem productRows_membership (p : PayloadColumns) (row : RowTMiMiIdxCiMk) :
    row ∈ p.rows ↔ row.t_id ∈ p.titles ∧ row.mi_id ∈ p.info ∧ row.mi_idx_id ∈ p.infoIdx ∧
      row.ci_id ∈ p.cast ∧ row.mk_id ∈ p.keywords := by
  constructor
  · unfold PayloadColumns.rows productRows infoRows indexRows castRows keywordRows
    simp only [List.mem_flatMap, List.mem_map]
    rintro ⟨t, ht, mi, hmi, idx, hidx, ci, hci, mk, hmk, rfl⟩
    exact ⟨ht, hmi, hidx, hci, hmk⟩
  · rintro ⟨ht, hmi, hidx, hci, hmk⟩
    unfold PayloadColumns.rows productRows infoRows indexRows castRows keywordRows
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨row.t_id, ht, row.mi_id, hmi, row.mi_idx_id, hidx, row.ci_id, hci, row.mk_id, hmk, rfl⟩

theorem witness_keys {db : CompactDb} {r : RowTMiMiIdxCiMk} (h : JoinWitness db r) :
    hasKey (indexInput db) r.t_id ∧ hasKey (titleInput db) r.t_id ∧ hasKey (infoInput db) r.t_id ∧
      hasKey db.movie_keywords.val r.t_id ∧ hasKey db.cast_infos.val r.t_id := by
  refine ⟨(hasKey_iff _ _).mpr ⟨r.mi_idx_id, ?_⟩,
    (hasKey_iff _ _).mpr ⟨r.t_id, (mem_titleInput db _ _).mpr ⟨h.1, rfl⟩⟩,
    (hasKey_iff _ _).mpr ⟨r.mi_id, ?_⟩,
    (hasKey_iff _ _).mpr ⟨r.mk_id, h.2.2.2.2⟩,
    (hasKey_iff _ _).mpr ⟨r.ci_id, h.2.2.2.1⟩⟩
  · exact (mem_infoInput 100#i32 db.movie_info_idxs.val _ _).mpr h.2.2.1
  · exact (mem_infoInput 3#i32 db.movie_infos.val _ _).mpr h.2.1

theorem allRows_membership (db : CompactDb) (keys : List I32)
    (hkeys : ∀ r : RowTMiMiIdxCiMk, JoinWitness db r → r.t_id ∈ keys) (row : RowTMiMiIdxCiMk) :
    row ∈ allRows keys.length (groupData db keys) ↔ JoinWitness db row := by
  simp only [allRows, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨g, hg, hrow⟩
    rw [productRows_membership, groupData_at db (List.getElem?_eq_getElem hg)] at hrow
    rcases hrow with ⟨ht, hi, hx, hc, hm⟩
    have ht' := (mem_titleInput db _ _).mp ((mem_payloads _ _ _).mp ht)
    have he : row.t_id = keys[g] := ht'.2
    refine ⟨he.symm ▸ ht'.1, ?_, ?_, he.symm ▸ (mem_payloads _ _ _).mp hc,
      he.symm ▸ (mem_payloads _ _ _).mp hm⟩
    · rw [he]
      exact (mem_infoInput 3#i32 _ _ _).mp ((mem_payloads _ _ _).mp hi)
    · rw [he]
      exact (mem_infoInput 100#i32 _ _ _).mp ((mem_payloads _ _ _).mp hx)
  · intro hw
    obtain ⟨g, hg⟩ := List.mem_iff_getElem?.mp (hkeys row hw)
    refine ⟨g, (List.getElem?_eq_some_iff.mp hg).1, ?_⟩
    rw [productRows_membership, groupData_at db hg]
    refine ⟨(mem_payloads _ _ _).mpr ((mem_titleInput db _ _).mpr ⟨hw.1, rfl⟩),
      (mem_payloads _ _ _).mpr ((mem_infoInput 3#i32 _ _ _).mpr hw.2.1),
      (mem_payloads _ _ _).mpr ((mem_infoInput 100#i32 _ _ _).mpr hw.2.2.1),
      (mem_payloads _ _ _).mpr hw.2.2.2.1,
      (mem_payloads _ _ _).mpr hw.2.2.2.2⟩

end JoblightCompactRowQ61_optimized
