import VerifiedBespoke.Joblight.HashJoin.Q3.FullRow.Auxs.Range

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_hash_join_q3.hash_join joblight_hash_join_q3.schema

namespace JoblightHashJoinQ3

def emitLast (a b : I32) (cs : List I32) : List RowMcTMiIdx :=
  cs.map fun c => ⟨a, b, c⟩

def emitMiddle (a : I32) (bs cs : List I32) : List RowMcTMiIdx :=
  bs.flatMap fun b => emitLast a b cs

def emitProduct (xs bs cs : List I32) : List RowMcTMiIdx :=
  xs.flatMap fun a => emitMiddle a bs cs

theorem emitProduct_length (xs bs cs : List I32) :
    (emitProduct xs bs cs).length = xs.length * bs.length * cs.length := by
  unfold emitProduct
  rw [length_flatMap_const _ _ (bs.length * cs.length), Nat.mul_assoc]
  intro a
  exact length_flatMap_const _ _ _ (by simp [emitLast])

theorem mem_emitProduct (xs bs cs : List I32) (r : RowMcTMiIdx) :
    r ∈ emitProduct xs bs cs ↔
      r.mc_id ∈ xs ∧ r.t_id ∈ bs ∧ r.mi_idx_id ∈ cs := by
  cases r
  simp [emitProduct, emitMiddle, emitLast]

private theorem emit_2_spec (groups : Vec (Vec I32)) (cs : Vec I32)
    (hc : groups.val[2]? = some cs) (a b : I32) (res : Vec RowMcTMiIdx)
    (hcap : res.val.length + cs.val.length ≤ Usize.max) :
    q3_4.emit_2 groups a b res ⦃ out => out.val = res.val ++ emitLast a b cs.val ⦄ := by
  have hidx := index_eq groups 2#usize cs hc
  simp only [q3_4.emit_2, Vec.index_slice_index, hidx, bind_tc_ok, q3_4.emit_2_loop]
  unfold emitLast
  rw [← flatMap_one]
  apply whole_range_append_spec cs res (fun c => [⟨a,b,c⟩]) 1 (by simp)
    (by simpa using hcap) (fun c r => Vec.push r ⟨a,b,c⟩)
  · intro x r h
    step
    assumption
  · intros
    simp only [q3_4.emit_2_loop.body, Vec.index_slice_index, hidx, bind_tc_ok]
    rfl

private theorem emit_1_spec (groups : Vec (Vec I32)) (bs cs : Vec I32)
    (hb : groups.val[1]? = some bs) (hc : groups.val[2]? = some cs)
    (a : I32) (res : Vec RowMcTMiIdx)
    (hcap : res.val.length + bs.val.length * cs.val.length ≤ Usize.max) :
    q3_4.emit_1 groups a res ⦃ out => out.val = res.val ++ emitMiddle a bs.val cs.val ⦄ := by
  have hidx := index_eq groups 1#usize bs hb
  simp only [q3_4.emit_1, Vec.index_slice_index, hidx, bind_tc_ok, q3_4.emit_1_loop, emitMiddle]
  apply whole_range_append_spec bs res (fun b => emitLast a b cs.val) cs.val.length
    (by simp [emitLast]) hcap (q3_4.emit_2 groups a)
  · intro b r h
    exact emit_2_spec groups cs hc a b r h
  · intros
    simp only [q3_4.emit_1_loop.body, Vec.index_slice_index, hidx, bind_tc_ok]
    rfl

theorem emit_0_spec (groups : Vec (Vec I32)) (xs bs cs : Vec I32)
    (ha : groups.val[0]? = some xs) (hb : groups.val[1]? = some bs)
    (hc : groups.val[2]? = some cs) (res : Vec RowMcTMiIdx)
    (hcap : res.val.length + xs.val.length * bs.val.length * cs.val.length ≤ Usize.max) :
    q3_4.emit_0 groups res ⦃ out => out.val = res.val ++ emitProduct xs.val bs.val cs.val ⦄ := by
  have hidx := index_eq groups 0#usize xs ha
  simp only [q3_4.emit_0, Vec.index_slice_index, hidx, bind_tc_ok, q3_4.emit_0_loop, emitProduct]
  apply whole_range_append_spec xs res (fun a => emitMiddle a bs.val cs.val)
    (bs.val.length * cs.val.length)
    (fun a => length_flatMap_const _ _ _ (by simp [emitLast]))
    (by rwa [← Nat.mul_assoc])
    (q3_4.emit_1 groups)
  · intro a r h
    exact emit_1_spec groups bs cs hb hc a r h
  · intros
    simp only [q3_4.emit_0_loop.body, Vec.index_slice_index, hidx, bind_tc_ok]
    rfl

end JoblightHashJoinQ3
