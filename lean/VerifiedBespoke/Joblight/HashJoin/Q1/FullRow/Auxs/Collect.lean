import VerifiedBespoke.Joblight.HashJoin.Q1.FullRow.Auxs.Spec
import VerifiedBespoke.ForEach

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_hash_join_q1.schema joblight_hash_join_q1.hash_join

namespace JoblightHashJoinQ1

/-- Exact filter/projection traversal, retaining duplicate rows. -/
theorem collect_spec {α β : Type} (v : Vec α) (f : α → Option β)
    (body : core.ops.range.Range Usize → Vec β →
      Result (ControlFlow (core.ops.range.Range Usize × Vec β) (Vec β)))
    (hbody : ∀ iter acc, body iter acc = do
      let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
      match o with
      | none => ok (done acc)
      | some i =>
        let x ← Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i
        match f x with
        | none => ok (cont (iter1, acc))
        | some y =>
          let acc1 ← Vec.push acc y
          ok (cont (iter1, acc1))) :
    loop (fun (iter, acc) => body iter acc)
      ({ start := 0#usize, «end» := v.len }, Vec.new β) ⦃ res =>
        res.val = v.val.filterMap f ⦄ := by
  apply loop.spec_decr_nat
    (inv := fun ⟨iter, acc⟩ => iter.end = v.length ∧ iter.start ≤ iter.end ∧
      acc.val = (v.val.take iter.start.val).filterMap f)
    (measure := fun (iter, _) => iter.end - iter.start)
  · rintro ⟨iter, acc⟩ ⟨hend, hstart, hacc⟩
    dsimp only
    rw [hbody]
    simp only [Vec.index_slice_index]
    step
    split
    · simp only [WP.spec_ok]
      simpa [show iter.start.val = v.val.length by grind] using hacc
    next i =>
      simp at o_post1
      step
      have htake : v.val.take iter1.start.val = v.val.take iter.start.val ++ [x] := by
        rw [o_post1.2.2]
        rw [List.take_add_one]
        congr 1
        have hx : v.val[iter.start.val]? = some x := by grind
        simp [hx]
      have hcap : acc.val.length < Usize.max := by
        have := List.length_filterMap_le f (v.val.take iter.start.val)
        rw [← hacc] at this
        have := List.length_take_le iter.start.val v.val
        have hv : v.val.length ≤ Usize.max := v.property
        have hi : iter.start.val < v.val.length := by grind
        omega
      split
      next hnone =>
        simp only [WP.spec_ok]
        refine ⟨by grind, by grind, ?_, by grind⟩
        simpa only [htake, List.filterMap_append, List.filterMap_cons,
          List.filterMap_nil, hnone, List.append_nil] using hacc
      next y hsome =>
        step as ⟨acc1, hacc1⟩
        refine ⟨by grind, by grind, ?_, by grind⟩
        simpa only [htake, List.filterMap_append, List.filterMap_cons,
          List.filterMap_nil, hsome, hacc1] using congrArg (· ++ [y]) hacc

  · simp

@[step]
theorem collect_mc_spec (v : Vec MovieCompanies) :
    q1.query_loop0 2#i32 { start := 0#usize, «end» := v.len } v (Vec.new _) ⦃ res =>
      res.val = v.val.filterMap (fun mc =>
        if mc.company_type_id = 2#i32 then some (mc.movie_id, mc.id) else none) ⦄ := by
  apply collect_spec
  intros
  simp only [q1.query_loop0.body]
  congr 1
  funext p
  rcases p with ⟨o, iter1⟩
  cases o <;> simp
  intro mc _
  split <;> simp_all

@[step]
theorem collect_t_spec (v : Vec Title) :
    q1.query_loop1 { start := 0#usize, «end» := v.len } v (Vec.new _) ⦃ res =>
      res.val = v.val.map (fun t => (t.id, t.id)) ⦄ := by
  simpa only [q1.query_loop1, List.filterMap_eq_map'] using
    collect_spec v (fun t => some (t.id, t.id)) (q1.query_loop1.body v) (by intros; rfl)

@[step]
theorem collect_mi_spec (v : Vec MovieInfoIdx) :
    q1.query_loop2 112#i32 { start := 0#usize, «end» := v.len } v (Vec.new _) ⦃ res =>
      res.val = v.val.filterMap (fun mi =>
        if mi.info_type_id = 112#i32 then some (mi.movie_id, mi.id) else none) ⦄ := by
  apply collect_spec
  intros
  simp only [q1.query_loop2.body]
  congr 1
  funext p
  rcases p with ⟨o, iter1⟩
  cases o <;> simp
  intro mi _
  split <;> simp_all

end JoblightHashJoinQ1
