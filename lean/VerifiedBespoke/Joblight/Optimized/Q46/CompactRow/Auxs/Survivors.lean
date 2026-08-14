import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Answers
import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Packing
import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Cast

open Aeneas Aeneas.Std alloc.vec Result
open joblight_optimized_compact_q46.optimized joblight_optimized_compact_q46.schema
open joblight_optimized_compact_q46.optimized.compact.q46 (CompactDb)

namespace JoblightCompactRowQ46_optimized

set_option maxHeartbeats 1600000

theorem witness_payloads {db : CompactDb} {row : RowTMiMiIdxCi} (h : JoinWitness db row) :
    row.t_id ∈ payloads (titleInput db) row.t_id ∧
    row.mi_id ∈ payloads (infoInput db) row.t_id ∧
    row.mi_idx_id ∈ payloads (seedInput db) row.t_id ∧
    row.ci_id ∈ payloads (castInput db) row.t_id := by
  exact ⟨(mem_payloads _ _ _).mpr ((mem_titleInput db _ _).mpr ⟨h.1,rfl⟩),
    (mem_payloads _ _ _).mpr ((mem_infoInput 3#i32 _ _ _).mpr h.2.1),
    (mem_payloads _ _ _).mpr ((mem_infoInput 101#i32 _ _ _).mpr h.2.2.1),
    (mem_payloads _ _ _).mpr ((mem_castInput db _ _).mpr h.2.2.2)⟩

theorem lookup_seed_witness (db : CompactDb) (idx : index.KeyIndex)
    (hi : IndexRep idx (seedInput db)) (row : RowTMiMiIdxCi) (hw : JoinWitness db row) :
    ∃ o : Usize, idx.keys.val[o.val]? = some row.t_id := by
  have hmem := (hi.2.2 row.t_id).mpr
    ⟨row.mi_idx_id, (mem_payloads _ _ _).mp (witness_payloads hw).2.2.1⟩
  obtain ⟨r, _, hnone, hsome⟩ := WP.spec_imp_exists (hi.1 row.t_id)
  cases r with
  | none => exact False.elim ((hnone.mp rfl) hmem)
  | some o => exact ⟨o, (hsome o).mp rfl⟩

abbrev TitleRep (db : CompactDb) (idx : index.KeyIndex) (titles : q46.MatchedRows) :=
  MatchedRep titles idx.keys.val.length (routed idx (fun _ => true) (titleInput db))

abbrev InfoRep (db : CompactDb) (idx : index.KeyIndex) (titles info : q46.MatchedRows) :=
  MatchedRep info idx.keys.val.length (routed idx (selected titles.counts) (infoInput db))

abbrev CastRep (db : CompactDb) (idx : index.KeyIndex) (info : q46.MatchedRows)
    (cast : Vec OrdinalRow) (counts : Vec Usize) :=
  cast.val = routed idx (selected info.counts) (castInput db) ∧
    OrdinalCounts counts idx.keys.val.length cast.val

theorem title_payloads {db idx titles} (hr : TitleRep db idx titles) (hl : LookupRep idx)
    {o : Usize} {key : I32} (ho : idx.keys.val[o.val]? = some key) :
    payloads titles.rows.val o = payloads (titleInput db) key := by
  rw [hr.rows_eq, payloads_routed idx hl _ _ _ _ ho]
  rfl

theorem witness_has_title {db idx titles} (hr : TitleRep db idx titles) (hl : LookupRep idx)
    {o : Usize} {row : RowTMiMiIdxCi} (ho : idx.keys.val[o.val]? = some row.t_id)
    (h : JoinWitness db row) :
    selected titles.counts o = true := by
  apply (selected_iff hr.counts o (List.getElem?_eq_some_iff.mp ho).1).mpr
  rw [payloads_routed idx hl _ _ _ _ ho]
  exact List.length_pos_of_mem (witness_payloads h).1

theorem witness_has_info {db idx titles info} (ht : TitleRep db idx titles)
    (hi : InfoRep db idx titles info) (hl : LookupRep idx)
    {o : Usize} {row : RowTMiMiIdxCi} (ho : idx.keys.val[o.val]? = some row.t_id)
    (h : JoinWitness db row) :
    selected info.counts o = true := by
  apply (selected_iff hi.counts o (List.getElem?_eq_some_iff.mp ho).1).mpr
  rw [payloads_routed idx hl _ _ _ _ ho, if_pos (witness_has_title ht hl ho h)]
  exact List.length_pos_of_mem (witness_payloads h).2.1

def decodeKey (idx : index.KeyIndex) (o : Usize) : I32 := idx.keys.val[o.val]!

private theorem decode_at (idx : index.KeyIndex) {keys : List Usize} {g : Nat} {o : Usize}
    (h : keys[g]? = some o) :
    (keys.map (decodeKey idx))[g]? = some (decodeKey idx o) := by
  simp only [List.getElem?_map, h, Option.map_some]

theorem decode_get (idx : index.KeyIndex) (o : Usize) (h : o.val < idx.keys.val.length) :
    idx.keys.val[o.val]? = some (decodeKey idx o) := by
  rw [decodeKey, getElem!_pos idx.keys.val o.val h, List.getElem?_eq_getElem h]

private theorem decode_injective (idx : index.KeyIndex) (hn : idx.keys.val.Nodup)
    (a b : Usize) (ha : a.val < idx.keys.val.length) (hb : b.val < idx.keys.val.length)
    (he : decodeKey idx a = decodeKey idx b) : a = b := by
  apply UScalar.eq_of_val_eq
  apply hn.getElem_inj_iff.mp
  unfold decodeKey at he
  rwa [getElem!_pos idx.keys.val a.val ha, getElem!_pos idx.keys.val b.val hb] at he

theorem decode_nodup (idx : index.KeyIndex) (hn : idx.keys.val.Nodup) (os : List Usize)
    (ho : os.Nodup) (hb : ∀ o ∈ os, (o : Usize).val < idx.keys.val.length) :
    (os.map (decodeKey idx)).Nodup := by
  induction os with
  | nil => exact List.nodup_nil
  | cons o os ih =>
    obtain ⟨hnot, hrest⟩ := List.nodup_cons.mp ho
    apply List.nodup_cons.mpr
    refine ⟨?_, ih hrest (fun j hj => hb j (List.mem_cons_of_mem _ hj))⟩
    intro h
    obtain ⟨j,hj,hjk⟩ := List.mem_map.mp h
    have he := decode_injective idx hn j o (hb j (List.mem_cons_of_mem _ hj))
      (hb o List.mem_cons_self) hjk
    exact hnot (he ▸ hj)

theorem seed_codes (idx : index.KeyIndex) (ids : Vec Usize) (os : List Usize)
    (hl : LookupRep idx) (hn : idx.keys.val.Nodup)
    (hid : OrdinalIds ids os idx.keys.val.length)
    (hb : ∀ o ∈ os, (o : Usize).val < idx.keys.val.length) :
    GroupCodeRep idx ids (os.map (decodeKey idx)) (fun _ => true) := by
  intro key
  unfold join.group_code
  apply WP.spec_bind (hl key)
  intro found hf
  cases found with
  | none =>
    have hnot : key ∉ os.map (decodeKey idx) := by
      intro hm
      obtain ⟨o,ho,e⟩ := List.mem_map.mp hm
      exact (hf.1.mp rfl) (e ▸ List.mem_of_getElem? (decode_get idx o (hb o ho)))
    refine ⟨by simp [hnot], ?_⟩
    intro g
    simp only [and_true]
    exact iff_of_false (by change ¬ 0 = g + 1; omega) (fun h => hnot (List.mem_of_getElem? h))
  | some o =>
    have ho := (hf.2 o).mp rfl
    have hi := (List.getElem?_eq_some_iff.mp ho).1
    apply WP.spec_mono (readAt_default_spec ids o (hid.length_eq ▸ hi))
    intro code hc
    change code = ids.val[o.val]! at hc
    subst code
    have he : decodeKey idx o = key := Option.some.inj ((decode_get idx o hi).symm.trans ho)
    have equiv (g : Nat) : os[g]? = some o ↔ (os.map (decodeKey idx))[g]? = some key := by
      constructor
      · intro hg
        exact he ▸ decode_at idx hg
      · simp only [List.getElem?_map]
        cases hg : os[g]? with
        | none => simp
        | some j =>
          simp only [Option.map_some, Option.some.injEq]
          intro hj
          exact decode_injective idx hn j o (hb j (List.mem_of_getElem? hg)) hi (hj.trans he.symm)
    have hmem : o ∈ os ↔ key ∈ os.map (decodeKey idx) := by
      simp only [List.mem_iff_getElem?]
      exact exists_congr equiv
    have hcode := hid.code_at o hi
    exact ⟨by simpa only [hmem, Bool.true_eq, and_true] using hcode.1,
      fun g => by simpa only [Bool.true_eq, and_true] using (hcode.2 g).trans (equiv g)⟩

theorem surviving_payloads {db idx titles info cast counts}
    (ht : TitleRep db idx titles) (hi : InfoRep db idx titles info)
    (hc : CastRep db idx info cast counts) (hl : LookupRep idx)
    {os : List Usize} (hs : LiveOrdinals counts os) (o : Usize) (hm : o ∈ os) :
    let key := decodeKey idx o
    payloads titles.rows.val o = payloads (titleInput db) key ∧
    payloads info.rows.val o = payloads (infoInput db) key ∧
    payloads cast.val o = payloads (castInput db) key := by
  obtain ⟨hob, hpos⟩ := (hs.mem_iff o).mp hm
  have ho : o.val < idx.keys.val.length := hc.2.length_eq ▸ hob
  have hkey := decode_get idx o ho
  have hp : 0 < (payloads cast.val o).length := by rwa [← hc.2.count_eq o ho]
  have hcast := payloads_routed idx hl (selected info.counts) (castInput db) _ _ hkey
  rw [← hc.1] at hcast
  have him : selected info.counts o = true := by
    cases h : selected info.counts o with
    | true => rfl
    | false => simp only [h, Bool.false_eq_true, if_false] at hcast; rw [hcast] at hp; contradiction
  have hinfo := payloads_routed idx hl (selected titles.counts) (infoInput db) _ _ hkey
  rw [← hi.rows_eq] at hinfo
  have htit : selected titles.counts o = true := by
    have hp' := (selected_iff hi.counts o ho).mp him
    rw [← hi.rows_eq, hinfo] at hp'
    cases h : selected titles.counts o with
    | true => rfl
    | false => simp [h] at hp'
  exact ⟨title_payloads ht hl hkey, by simpa only [him, htit, if_true] using hinfo,
    by simpa only [him, if_true] using hcast⟩

theorem surviving_complete {db idx titles info cast counts}
    (hidx : IndexRep idx (seedInput db)) (ht : TitleRep db idx titles)
    (hi : InfoRep db idx titles info) (hc : CastRep db idx info cast counts)
    {os : List Usize} (hs : LiveOrdinals counts os) {row : RowTMiMiIdxCi} (hw : JoinWitness db row) :
    row.t_id ∈ os.map (decodeKey idx) := by
  obtain ⟨o,ho⟩ := lookup_seed_witness db idx hidx row hw
  have hb := (List.getElem?_eq_some_iff.mp ho).1
  have hsel := witness_has_info ht hi hidx.1 ho hw
  have hcast : row.ci_id ∈ payloads cast.val o := by
    rw [hc.1, payloads_routed idx hidx.1 _ _ _ _ ho, if_pos hsel]
    exact (witness_payloads hw).2.2.2
  have hm : o ∈ os := by
    apply (hs.mem_iff o).mpr
    exact ⟨hc.2.length_eq.symm ▸ hb, (hc.2.count_eq o hb).symm ▸ List.length_pos_of_mem hcast⟩
  exact List.mem_map.mpr ⟨o, hm, Option.some.inj ((decode_get idx o hb).symm.trans ho)⟩

end JoblightCompactRowQ46_optimized
