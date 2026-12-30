import VerifiedBespoke.Joblight.HashJoin.Q1.FullRow.Auxs.Spec
import VerifiedBespoke.ForEach

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_hash_join_q1.schema joblight_hash_join_q1.hash_join

namespace JoblightHashJoinQ1

@[step]
theorem collect_mc_spec (v : Vec MovieCompanies) :
    q1.query_loop0 2#i32 { start := 0#usize, «end» := v.len } v (Vec.new _) ⦃ res =>
      res.val = v.val.filterMap (fun mc =>
        if mc.company_type_id = 2#i32 then some (mc.movie_id, mc.id) else none) ⦄ := by
  apply Verif.collect_spec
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
    Verif.collect_spec v (fun t => some (t.id, t.id)) (q1.query_loop1.body v) (by intros; rfl)

@[step]
theorem collect_mi_spec (v : Vec MovieInfoIdx) :
    q1.query_loop2 112#i32 { start := 0#usize, «end» := v.len } v (Vec.new _) ⦃ res =>
      res.val = v.val.filterMap (fun mi =>
        if mi.info_type_id = 112#i32 then some (mi.movie_id, mi.id) else none) ⦄ := by
  apply Verif.collect_spec
  intros
  simp only [q1.query_loop2.body]
  congr 1
  funext p
  rcases p with ⟨o, iter1⟩
  cases o <;> simp
  intro mi _
  split <;> simp_all

end JoblightHashJoinQ1
