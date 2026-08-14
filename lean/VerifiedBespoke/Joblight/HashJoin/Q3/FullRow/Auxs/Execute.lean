import VerifiedBespoke.Joblight.HashJoin.Q3.FullRow.Auxs.Probe
import VerifiedBespoke.Joblight.HashJoin.Q3.FullRow.Auxs.Emit

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_hash_join_q3.hash_join joblight_hash_join_q3.schema

namespace JoblightHashJoinQ3

set_option maxHeartbeats 2000000

def JoinRows (a b c : List KeyRow) (row : RowMcTMiIdx) : Prop :=
  ∃ key, (key, row.mc_id) ∈ a ∧ (key, row.t_id) ∈ b ∧ (key, row.mi_idx_id) ∈ c

private theorem slots_nodup : slots.Nodup := by decide

theorem make_layout {inputs : Vec (Vec KeyRow)} {plan : join.JoinPlan} {a b : Usize}
    (hi : inputs.val.length = 3) (ho : plan.order.val = [a,b,plan.probe])
    (hp : plan.order.val.Perm slots) (ht : TablesRep plan.tables inputs plan.probe) :
    Nonempty (ProbeLayout inputs plan) := by
  have hnd := hp.nodup_iff.mpr slots_nodup
  simp [ho] at hnd
  have ha : a.val < inputs.val.length := by
    rw [hi]
    exact slot_bound (hp.mem_iff.mp (by simp [ho]))
  have hb : b.val < inputs.val.length := by
    rw [hi]
    exact slot_bound (hp.mem_iff.mp (by simp [ho]))
  have hc : plan.probe.val < inputs.val.length := by
    rw [hi]
    exact slot_bound (hp.mem_iff.mp (by simp [ho]))
  have hab : a ≠ b := fun he => hnd.1 (congrArg (fun u : Usize => u.val) he)
  have hap : a ≠ plan.probe := fun he => hnd.2.1 (congrArg (fun u : Usize => u.val) he)
  have hbp : b ≠ plan.probe := fun he => hnd.2.2 (congrArg (fun u : Usize => u.val) he)
  have hag := List.getElem?_eq_getElem ha
  have hbg := List.getElem?_eq_getElem hb
  obtain ⟨ta, hta, hra⟩ := ht.2 a hap _ hag
  obtain ⟨tb, htb, hrb⟩ := ht.2 b hbp _ hbg
  exact ⟨⟨a, b, _, _, _, ta, tb, ho, hp, hab, hap, hbp,
    hag, hbg, List.getElem?_eq_getElem hc, hta, htb, hra, hrb⟩⟩

private theorem layout_cases {inputs plan} (l : ProbeLayout inputs plan) :
    (l.first = 0#usize ∧ l.second = 1#usize ∧ plan.probe = 2#usize) ∨
    (l.first = 0#usize ∧ l.second = 2#usize ∧ plan.probe = 1#usize) ∨
    (l.first = 1#usize ∧ l.second = 0#usize ∧ plan.probe = 2#usize) ∨
    (l.first = 1#usize ∧ l.second = 2#usize ∧ plan.probe = 0#usize) ∨
    (l.first = 2#usize ∧ l.second = 0#usize ∧ plan.probe = 1#usize) ∨
    (l.first = 2#usize ∧ l.second = 1#usize ∧ plan.probe = 0#usize) := by
  have ha := slot_mem l.first_bound
  have hb := slot_mem l.second_bound
  have hc := slot_mem l.probe_bound
  have h₁ := l.firstNeSecond
  have h₂ := l.firstNeProbe
  have h₃ := l.secondNeProbe
  simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    rcases hc with hc | hc | hc <;> simp_all

theorem layout_capacity {inputs plan} (l : ProbeLayout inputs plan) (a b c : Vec KeyRow)
    (hin : inputs.val = [a,b,c]) :
    l.probeRows.val.length * (l.firstRows.val.length * l.secondRows.val.length) =
      a.val.length * b.val.length * c.val.length := by
  have ha := l.firstInput
  have hb := l.secondInput
  have hc := l.probeInput
  rcases layout_cases l with h | h | h | h | h | h <;>
    obtain ⟨h₀, h₁, h₂⟩ := h <;>
    simp [hin, h₀, h₁, h₂] at ha hb hc <;>
    simp [← ha, ← hb, ← hc, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem layout_witness {inputs plan} (l : ProbeLayout inputs plan) (a b c : Vec KeyRow)
    (hin : inputs.val = [a,b,c]) (r : RowMcTMiIdx) :
    ProbeWitness l 0 l.probeRows.val.length r ↔ JoinRows a.val b.val c.val r := by
  have ha := l.firstInput
  have hb := l.secondInput
  have hc := l.probeInput
  rcases layout_cases l with h | h | h | h | h | h <;>
    obtain ⟨h₀, h₁, h₂⟩ := h <;>
    simp [hin, h₀, h₁, h₂] at ha hb hc <;>
    simp [ProbeWitness, JoinRows, rowId, slice, h₀, h₁, h₂, ← ha, ← hb, ← hc,
      and_assoc, and_comm, and_left_comm]

private theorem found_emission {inputs plan} (l : ProbeLayout inputs plan)
    (groups : Vec (Vec I32)) (start stop : Nat) (hfound : FoundGroup l groups start stop) :
    ∃ xs ys zs : Vec I32,
      groups.val[0]? = some xs ∧ groups.val[1]? = some ys ∧ groups.val[2]? = some zs ∧
      xs.val.length * ys.val.length * zs.val.length ≤
        (stop - start) * (l.firstRows.val.length * l.secondRows.val.length) ∧
      ∀ row, row ∈ emitProduct xs.val ys.val zs.val ↔ ProbeWitness l start stop row := by
  obtain ⟨mid, key, hstart, hmid, hnone, hkey, ha, hb, hc⟩ := hfound
  obtain ⟨a, ha, hla, hma⟩ := ha
  obtain ⟨b, hb, hlb, hmb⟩ := hb
  obtain ⟨c, hc, hlc, hmc⟩ := hc
  have hbound : c.val.length * (a.val.length * b.val.length) ≤
      (stop - start) * (l.firstRows.val.length * l.secondRows.val.length) :=
    Nat.mul_le_mul (hlc.trans ((List.length_take_le _ _).trans (by omega))) (Nat.mul_le_mul hla hlb)
  have hm (row : RowMcTMiIdx) : ProbeWitness l start stop row ↔
      rowId l.first row ∈ a.val ∧ rowId l.second row ∈ b.val ∧
        rowId plan.probe row ∈ c.val := by
    rw [probeWitness_split l start mid stop hstart (Nat.le_of_lt hmid)]
    simp only [show ¬ ProbeWitness l start mid row from hnone row, false_or,
      hma, hmb, hmc]
    constructor
    · rintro ⟨k, h₁, h₂, h₃⟩
      have hk : k = key := hkey _ h₃
      exact hk ▸ ⟨h₁,h₂,h₃⟩
    · exact fun h => ⟨key, h⟩
  rcases layout_cases l with h | h | h | h | h | h
  · refine ⟨a,b,c,?_,?_,?_,?_,?_⟩
    all_goals obtain ⟨h₀,h₁,h₂⟩ := h
    · simpa [h₀] using ha
    · simpa [h₁] using hb
    · simpa [h₂] using hc
    · simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hbound
    · intro row
      rw [mem_emitProduct, hm]
      simp [rowId, h₀,h₁,h₂]
  · obtain ⟨h₀,h₁,h₂⟩ := h
    refine ⟨a,c,b,by simpa [h₀] using ha,by simpa [h₂] using hc,by simpa [h₁] using hb,?_,?_⟩
    · simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hbound
    · intro row
      rw [mem_emitProduct, hm]
      simp [rowId, h₀,h₁,h₂, and_comm]
  · obtain ⟨h₀,h₁,h₂⟩ := h
    refine ⟨b,a,c,by simpa [h₁] using hb,by simpa [h₀] using ha,by simpa [h₂] using hc,?_,?_⟩
    · simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hbound
    · intro row
      rw [mem_emitProduct, hm]
      simp [rowId, h₀,h₁,h₂, and_left_comm]
  · obtain ⟨h₀,h₁,h₂⟩ := h
    refine ⟨c,a,b,by simpa [h₂] using hc,by simpa [h₀] using ha,by simpa [h₁] using hb,?_,?_⟩
    · simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hbound
    · intro row
      rw [mem_emitProduct, hm]
      simp [rowId, h₀,h₁,h₂, and_assoc, and_comm]
  · obtain ⟨h₀,h₁,h₂⟩ := h
    refine ⟨b,c,a,by simpa [h₁] using hb,by simpa [h₂] using hc,by simpa [h₀] using ha,?_,?_⟩
    · simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hbound
    · intro row
      rw [mem_emitProduct, hm]
      simp [rowId, h₀,h₁,h₂, and_comm, and_left_comm]
  · obtain ⟨h₀,h₁,h₂⟩ := h
    refine ⟨c,b,a,by simpa [h₂] using hc,by simpa [h₁] using hb,by simpa [h₀] using ha,?_,?_⟩
    · simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hbound
    · intro row
      rw [mem_emitProduct, hm]
      simp [rowId, h₀,h₁,h₂, and_assoc, and_comm]

/-- The cursor accounts for every probe row in its processed prefix. The
product of the build input sizes bounds the output charged to one probe row. -/
theorem query_loop_spec {inputs plan} (l : ProbeLayout inputs plan) (hne : plan.empty = false)
    (hcap : l.probeRows.val.length * (l.firstRows.val.length * l.secondRows.val.length) ≤ Usize.max) :
    q3_4.query_loop 0#usize inputs plan (Vec.new _) ⦃ out =>
      ∀ row, row ∈ out.val ↔ ProbeWitness l 0 l.probeRows.val.length row ⦄ := by
  let cost := l.firstRows.val.length * l.secondRows.val.length
  unfold q3_4.query_loop
  apply loop.spec_decr_nat
    (inv := fun (pos, res) => pos.val ≤ l.probeRows.val.length ∧
      res.val.length ≤ pos.val * cost ∧ ∀ row, row ∈ res.val ↔ ProbeWitness l 0 pos.val row)
    (measure := fun (pos, _) => l.probeRows.val.length - pos.val)
  · rintro ⟨pos, res⟩ ⟨hpos, hres, hmem⟩
    dsimp only
    unfold q3_4.query_loop.body
    step with next_group_spec l hne pos hpos as ⟨groups, stop, hle, hstop, hgroup⟩
    cases groups with
    | none =>
      obtain ⟨hfull, hnone⟩ := hgroup
      intro row
      rw [hmem, ← hfull, probeWitness_split l 0 pos.val stop.val (by omega) hle row]
      simp [hnone row]
    | some groups =>
      obtain ⟨xs, ys, zs, hx, hy, hz, hlen, hrows⟩ := found_emission l groups _ _ hgroup
      have hsum : pos.val * cost + (stop.val - pos.val) * cost = stop.val * cost := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hle]
      have hnew : res.val.length + xs.val.length * ys.val.length * zs.val.length ≤
          stop.val * cost := by
        have h := Nat.add_le_add hres hlen
        exact h.trans_eq hsum
      have hroom := hnew.trans ((Nat.mul_le_mul_right cost hstop).trans hcap)
      step with emit_0_spec groups xs ys zs hx hy hz res hroom as ⟨out, hout⟩
      refine ⟨hstop, ?_, ?_, ?_⟩
      · simpa [hout, emitProduct_length] using hnew
      · intro row
        rw [hout, List.mem_append, hmem, hrows, probeWitness_split l 0 pos.val stop.val (by omega) hle row]
      · obtain ⟨mid, _, hm, hp, _⟩ := hgroup
        omega
  · simp [ProbeWitness, slice]

theorem empty_query_loop (inputs : Vec (Vec KeyRow)) (plan : join.JoinPlan)
    (he : plan.empty = true) :
    q3_4.query_loop 0#usize inputs plan (Vec.new _) = ok (Vec.new _) := by
  unfold q3_4.query_loop
  rw [loop]
  simp [q3_4.query_loop.body, join.next_group, he, bind_tc_ok]

end JoblightHashJoinQ3
