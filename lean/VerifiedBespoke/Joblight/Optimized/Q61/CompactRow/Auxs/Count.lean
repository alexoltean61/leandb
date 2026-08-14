import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Auxs.Emit

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_optimized_compact_q61.optimized

namespace JoblightCompactRowQ61_optimized

set_option maxHeartbeats 1200000

theorem productRows_length (ts mi idx ci mk : List I32) :
    (productRows ts mi idx ci mk).length =
      ts.length * mi.length * idx.length * ci.length * mk.length := by
  simp [productRows, infoRows, indexRows, castRows, keywordRows, List.length_flatMap,
    List.sum_replicate, Nat.mul_assoc]

private theorem group_len_spec (column : join.GroupColumn) (group : Usize) (xs : List I32)
    (h : SliceRep column group.val xs) :
    q61.group_len column group ⦃ res => res.val = xs.length ⦄ := by
  obtain ⟨lo, hi, hlo, hhi, hord, hbound, hxs⟩ := h.bounds
  unfold q61.group_len
  have hplus : group.val + 1 ≤ Usize.max := by
    have hh := (List.getElem?_eq_some_iff.mp hhi).1
    have hlen := column.offsets.property
    omega
  step as ⟨upper, hupper⟩
  apply bind_eq_spec (readAt_spec column.offsets upper hi (by simpa only [hupper] using hhi))
  apply bind_eq_spec (readAt_spec column.offsets group lo hlo)
  have hlen := congrArg List.length hxs
  simp only [List.length_take, List.length_drop] at hlen
  have hs : hi.val - lo.val = xs.length := by omega
  step as ⟨res, hres⟩
  omega

private theorem group_count_step (cols : q61.Columns) (group acc : Usize)
    (p : PayloadColumns) (hp : GroupSlices cols group.val p)
    (hidx : 0 < p.infoIdx.length)
    (hci : 0 < p.cast.length) (hmk : 0 < p.keywords.length)
    (hsize : acc.val + p.rows.length ≤ Usize.max) :
    (do
      let a ← q61.group_len cols.titles group
      let b ← q61.group_len cols.info group
      let ab ← a * b
      let c ← q61.group_len cols.info_idx group
      let abc ← ab * c
      let d ← q61.group_len cols.cast group
      let abcd ← abc * d
      let e ← q61.group_len cols.keywords group
      let abcde ← abcd * e
      acc + abcde) ⦃ res => res.val = acc.val + p.rows.length ⦄ := by
  have hprod : p.rows.length =
      p.titles.length * p.info.length * p.infoIdx.length * p.cast.length * p.keywords.length :=
    productRows_length _ _ _ _ _
  have mul_le_self (a b : Nat) (hb : 0 < b) : a ≤ a * b := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left a (show 1 ≤ b by omega)
  have h4 := mul_le_self (p.titles.length * p.info.length * p.infoIdx.length * p.cast.length)
    p.keywords.length hmk
  have h3 := mul_le_self (p.titles.length * p.info.length * p.infoIdx.length) p.cast.length hci
  have h2 := mul_le_self (p.titles.length * p.info.length) p.infoIdx.length hidx
  apply WP.spec_bind (group_len_spec _ group _ hp.titles)
  intro a ha
  apply WP.spec_bind (group_len_spec _ group _ hp.info)
  intro b hb
  have habCap : a.val * b.val ≤ Usize.max := by rw [ha, hb]; omega
  step as ⟨ab, hab⟩
  apply WP.spec_bind (group_len_spec _ group _ hp.infoIdx)
  intro c hc
  have habcCap : ab.val * c.val ≤ Usize.max := by rw [hab, ha, hb, hc]; omega
  step as ⟨abc, habc⟩
  apply WP.spec_bind (group_len_spec _ group _ hp.cast)
  intro d hd
  have habcdCap : abc.val * d.val ≤ Usize.max := by rw [habc, hab, ha, hb, hc, hd]; omega
  step as ⟨abcd, habcd⟩
  apply WP.spec_bind (group_len_spec _ group _ hp.keywords)
  intro e he
  have hlast : abcd.val * e.val = p.rows.length := by
    rw [habcd, habc, hab, ha, hb, hc, hd, he, hprod]
  have hlastCap : abcd.val * e.val ≤ Usize.max := by omega
  step as ⟨abcde, habcde⟩
  have hadd : acc.val + abcde.val ≤ Usize.max := by omega
  step as ⟨res, hres⟩
  omega

theorem count_groups_spec (cols : q61.Columns) (groups : Usize)
    (data : Nat → PayloadColumns) (hs : ∀ g < groups.val, GroupSlices cols g (data g))
    (hn : ∀ g < groups.val,
      0 < (data g).infoIdx.length ∧
      0 < (data g).cast.length ∧ 0 < (data g).keywords.length)
    (hsize : (allRows groups.val data).length ≤ Usize.max) :
    q61.execute_loop4 {start := 0#usize, «end» := groups} cols.titles cols.info cols.info_idx
      cols.cast cols.keywords 0#usize ⦃ res => res.val = (allRows groups.val data).length ⦄ := by
  unfold q61.execute_loop4
  have he (n : Nat) : rangeOutputs (fun i => (data i).rows) 0 n = allRows n data := by
    simp [rangeOutputs, allRows]
  apply WP.spec_mono (rangeLoop_spec 0#usize groups 0#usize
    (q61.execute_loop4.body cols.titles cols.info cols.info_idx cols.cast cols.keywords)
    id _ (fun n u => u.val = (allRows n data).length)
    (by intros; rfl) (by scalar_tac) (by simp [allRows]) ?_)
  · rintro _ ⟨res, rfl, hr⟩
    exact hr
  · intro iter g acc _ hg hacc
    rcases hn g.val hg with ⟨hidx, hci, hmk⟩
    have hnext : allRows (g.val + 1) data = allRows g.val data ++ (data g.val).rows := by
      simpa only [he] using rangeOutputs_succ (fun i => (data i).rows) (Nat.zero_le g.val)
    have hcap : acc.val + (data g.val).rows.length ≤ Usize.max := by
      rw [hacc, ← List.length_append, ← hnext]
      have hle := rangeOutputs_length_le (fun i => (data i).rows) 0 (Nat.succ_le_of_lt hg)
      rw [he, he] at hle
      exact hle.trans hsize
    have hstep := group_count_step cols g acc (data g.val) (hs _ hg) hidx hci hmk hcap
    have hrun := WP.spec_bind (Pₖ := fun (r : ControlFlow (Range × Usize) Usize) => ∃ res, r = cont (iter, res) ∧
        res.val = (allRows (g.val + 1) data).length)
      (k := fun res => ok (cont (iter, res))) hstep
      (fun res hres => ⟨res, rfl, by rw [hres, hacc, hnext, List.length_append]⟩)
    change (Bind.bind _ _) ⦃ _ ⦄ at hrun
    simpa only [bind_assoc_eq] using hrun

end JoblightCompactRowQ61_optimized
