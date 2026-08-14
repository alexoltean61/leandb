import VerifiedBespoke.Joblight.HashJoin.Q1.FullRow.Auxs.Collect
import VerifiedBespoke.Joblight.HashJoin.Q2.FullRow.Generated

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_hash_join_q2.schema joblight_hash_join_q2.hash_join

namespace JoblightHashJoinQ2

def companyRows (db : Db) : List (I32 × I32) :=
  db.movie_companies.val.filterMap fun mc =>
    if mc.company_type_id = 2#i32 then some (mc.movie_id, mc.id) else none

def titleRows (db : Db) : List (I32 × I32) :=
  db.titles.val.filterMap fun t =>
    if t.production_year > 2005#i32 ∧ t.production_year < 2010#i32
      then some (t.id, t.id) else none

def infoRows (db : Db) : List (I32 × I32) :=
  db.movie_info_idxs.val.filterMap fun mi =>
    if mi.info_type_id = 113#i32 then some (mi.movie_id, mi.id) else none

theorem scan_company_spec (db : Db) :
    q2.scan_0 2#i32 db ⦃ res => res.val = companyRows db ⦄ := by
  unfold q2.scan_0 q2.scan_0_loop companyRows
  apply JoblightHashJoinQ1.collect_spec
  intros
  simp only [q2.scan_0_loop.body]
  congr 1
  funext p
  rcases p with ⟨o, iter1⟩
  cases o <;> simp
  intro mc _
  split <;> simp_all

theorem scan_title_spec (db : Db) :
    q2.scan_1 2005#i32 2010#i32 db ⦃ res => res.val = titleRows db ⦄ := by
  unfold q2.scan_1 q2.scan_1_loop titleRows
  apply JoblightHashJoinQ1.collect_spec
  intros
  simp only [q2.scan_1_loop.body]
  congr 1
  funext p
  rcases p with ⟨o, iter1⟩
  cases o <;> simp
  intro t _
  by_cases hl : 2005 < t.production_year.val <;>
    by_cases hu : t.production_year.val < 2010 <;> simp [hl, hu]

theorem scan_info_spec (db : Db) :
    q2.scan_2 113#i32 db ⦃ res => res.val = infoRows db ⦄ := by
  unfold q2.scan_2 q2.scan_2_loop infoRows
  apply JoblightHashJoinQ1.collect_spec
  intros
  simp only [q2.scan_2_loop.body]
  congr 1
  funext p
  rcases p with ⟨o, iter1⟩
  cases o <;> simp
  intro mi _
  split <;> simp_all

end JoblightHashJoinQ2
