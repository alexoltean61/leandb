import VerifiedBespoke.Joblight.Optimized.Q30.CompactRow.Spec

open Aeneas Aeneas.Std
open joblight_optimized_compact_q30.schema joblight_optimized_compact_q30.optimized.compact.q30

namespace JoblightCompactRowQ30_optimized

abbrev KeyRow := I32 × I32

def payloads {α : Type} [DecidableEq α] (rows : List (α × I32)) (key : α) : List I32 :=
  rows.filterMap (fun row => if row.1 = key then some row.2 else none)

def titleCount (titles : List KeyRow) (key : I32) : Nat :=
  (payloads titles key).length

def projectedRows (movie cast : I32) (ids : List I32) : List RowTCiMc :=
  ids.map fun id => ⟨movie, cast, id⟩

def repeatedRows (n : Nat) (rows : List RowTCiMc) : List RowTCiMc :=
  (List.replicate n rows).flatten

def castRows (titles companies : List KeyRow) (cast : KeyRow) : List RowTCiMc :=
  repeatedRows (titleCount titles cast.1) (projectedRows cast.1 cast.2 (payloads companies cast.1))

def denseKey (movie : I32) : Nat := (IScalar.hcast .Usize movie).val

theorem denseKey_injective : Function.Injective denseKey := by
  intro a b h
  simp only [denseKey, IScalar.hcast_val_eq] at h
  have ha : -2147483648 ≤ a.val ∧ a.val ≤ 2147483647 := by scalar_tac
  have hb : -2147483648 ≤ b.val ∧ b.val ≤ 2147483647 := by scalar_tac
  have hb32 := System.Platform.numBits_eq
  change _ = _ ∨ _ = _ at hb32
  have eq : a.val = b.val := by
    rcases hb32 with h32 | h64
    · simp only [UScalarTy.numBits, h32, show (2 : Int)^32 = 4294967296 by decide] at h
      omega
    · simp only [UScalarTy.numBits, h64,
        show (2 : Int)^64 = 18446744073709551616 by decide] at h
      omega
  scalar_tac

/-- The dense index contains at most one qualifying title per key and an exact
slice of company payloads for every represented key. -/
def DenseRep (idx : DenseTitleIndex) (titles companies : List KeyRow) : Prop :=
  (∀ movie, titleCount titles movie ≤ 1) ∧
  (∀ movie, 0 < titleCount titles movie → denseKey movie < idx.ranges.val.length) ∧
  ∀ movie range, idx.ranges.val[denseKey movie]? = some range →
    range.start.val ≤ range.end.val ∧ range.end.val ≤ idx.companies.val.length ∧
    (idx.companies.val.drop range.start.val).take (range.end.val - range.start.val) =
      (if 0 < titleCount titles movie then payloads companies movie else [])

end JoblightCompactRowQ30_optimized
