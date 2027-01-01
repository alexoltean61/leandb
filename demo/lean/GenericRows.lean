import VerifiedBespoke.Abstraction

open Aeneas Aeneas.Std

namespace VerifiedBespoke.GenericRows

def intAt (readInt : α → Option Int) (row : List α) (position : Nat) : Option Int :=
  row[position]? >>= readInt

def project (readInt : α → Option Int) (row : List α) :
    (positions : List Nat) → Option (DBTuple (positions.map fun _ => DBSort.integer))
  | [] => some ()
  | [position] => intAt readInt row position
  | position :: next :: rest => do
    let value ← intAt readInt row position
    let tail ← project readInt row (next :: rest)
    pure (value, tail)

def decodeRow (readInt : α → Option Int) (positions : List Nat) (row : List α) :
    Option (DBTuple (positions.map fun _ => DBSort.integer)) :=
  if row.length = positions.length then project readInt row positions else none

def decodeOutput (readInt : α → Option Int) (positions : List Nat)
    (rows : alloc.vec.Vec (alloc.vec.Vec α)) :
    Result (alloc.vec.Vec (DBTuple (positions.map fun _ => DBSort.integer))) :=
  match rows.val.mapM (fun row => decodeRow readInt positions row.val) with
  | none => .fail .assertionFailure
  | some decoded =>
    if lengthBound : decoded.length ≤ Usize.max then .ok ⟨decoded, lengthBound⟩
    else .fail .maximumSizeExceeded

end VerifiedBespoke.GenericRows
