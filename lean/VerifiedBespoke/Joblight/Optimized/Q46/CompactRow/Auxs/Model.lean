import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Generated

open Aeneas Aeneas.Std alloc.vec Result
open joblight_optimized_compact_q46.optimized

namespace JoblightCompactRowQ46_optimized

abbrev KeyRow := I32 × I32

def payloads {α : Type} [DecidableEq α] (rows : List (α × I32)) (key : α) : List I32 :=
  rows.filterMap (fun row => if row.1 = key then some row.2 else none)

/-- Total lookup returns exactly the ordinal of a key in the concrete key vector. -/
def LookupRep (idx : index.KeyIndex) : Prop :=
  ∀ key, index.KeyIndex.lookup idx key ⦃ result =>
    (result = none ↔ key ∉ idx.keys.val) ∧
    (∀ ordinal, result = some ordinal ↔ idx.keys.val[ordinal.val]? = some key) ⦄

def IndexRep (idx : index.KeyIndex) (rows : List KeyRow) : Prop :=
  LookupRep idx ∧ idx.keys.val.Nodup ∧
  (∀ key, key ∈ idx.keys.val ↔ ∃ value, (key, value) ∈ rows)

def activeRows (active : I32 → Bool) (rows : List KeyRow) : List KeyRow :=
  rows.filter (fun row => active row.1)

/-- Zero denotes an absent key; surviving keys have compact, one-based group codes. -/
def GroupCodeRep (idx : index.KeyIndex) (ids : Vec Usize) (keys : List I32) (active : I32 → Bool) : Prop :=
  ∀ key, join.group_code idx ids key ⦃ code =>
    (code.val = 0 ↔ ¬ (key ∈ keys ∧ active key = true)) ∧
    (∀ group : Nat, code.val = group + 1 ↔ keys[group]? = some key ∧ active key = true) ⦄

/-- Every CSR interval is the exact filtered payload list, including duplicates. -/
def ColumnRep {α : Type} [DecidableEq α]
    (column : join.GroupColumn) (keys : List α) (rows : List (α × I32)) : Prop :=
  column.offsets.val.length = keys.length + 1 ∧
  column.values.val.length ≤ rows.length ∧
  ∀ group key, keys[group]? = some key → ∃ lo hi : Usize,
    column.offsets.val[group]? = some lo ∧
    column.offsets.val[group + 1]? = some hi ∧
    lo.val ≤ hi.val ∧ hi.val ≤ column.values.val.length ∧
    (column.values.val.drop lo.val).take (hi.val - lo.val) = payloads rows key

end JoblightCompactRowQ46_optimized
