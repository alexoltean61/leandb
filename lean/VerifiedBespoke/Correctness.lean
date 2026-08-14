import VerifiedBespoke.Relational
import VerifiedBespoke.Abstraction

open Aeneas Std

variable [S : Schema]
variable {δ : Type} [DBAbs δ]

structure CorrectnessSolution (rust : δ → Result (alloc.vec.Vec α)) (q : Query) [RecordAbs α q] where
  hyp : δ → Prop
  refines : ∀ db : δ, hyp db → rust db ⦃ res => ↟res = q.output ↟db ⦄
