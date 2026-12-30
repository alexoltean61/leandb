import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Query
import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Seed
import VerifiedBespoke.Joblight.Optimized.Q46.CompactRow.Auxs.Scans

open Aeneas Aeneas.Std
open joblight_optimized_compact_q46 optimized.q46 optimized.compact.q46 optimized.index

namespace JoblightCompactRowQ46_optimized

theorem seed_mem (db : CompactDb) (kind : I32) (row : MovieInfo)
    (hrow : row ∈ db.movie_info_idxs.val) (hkind : row.info_type_id = kind) :
    (row.movie_id, row.id) ∈ db.movie_info_idxs.val.flatMap (seedRow kind) :=
  List.mem_flatMap.mpr ⟨row, hrow, by simp [seedRow, hkind]⟩

theorem keyOrdinal_of_mem (index : KeyIndex) (key : I32) (h : key ∈ index.keys.val) :
    ∃ ord, keyOrdinal index key = some ord ∧ index.keys.val[ord.val]? = some key := by
  unfold keyOrdinal
  rw [if_pos h]
  refine ⟨_, rfl, ?_⟩
  rw [UScalar.ofNatCore_val_eq]
  exact List.getElem?_idxOf h

theorem live_of_match (n : Nat) (m : MatchedRows) (hm : MatchedAt n m)
    (ord : Usize) (payload : I32) (ho : ord.val < n) (hr : (ord, payload) ∈ m.rows.val) :
    liveOrdinal m.counts ord := by
  have hcount := hm.count_eq _ ho
  have hpos : 0 < m.rows.val.countP (fun p => decide (p.1.val = ord.val)) :=
    List.countP_pos_iff.mpr ⟨(ord, payload), hr, by simp⟩
  have hi : ord.val < m.counts.val.length := by rw [hm.counts_length]; exact ho
  unfold liveOrdinal
  rw [List.getElem?_eq_getElem hi] at hcount ⊢
  intro hz
  change m.counts.val[ord.val] = 0#usize at hz
  rw [hz] at hcount
  have h : 0 = m.rows.val.countP (fun p => decide (p.1.val = ord.val)) := Option.some.inj hcount
  omega

theorem title_witness_retained (db : CompactDb) (t : Title) (mi mx : MovieInfo) (ci : CastInfo)
    (h : Joined db t mi mx ci) (index : KeyIndex) (seed : alloc.vec.Vec (I32 × I32))
    (hseed : seed.val = db.movie_info_idxs.val.flatMap (seedRow 101#i32))
    (hidx : IndexFor seed.val index) (titles : MatchedRows)
    (htitles : titles.rows.val = db.titles.val.filterMap (titleMatch index 2008#i32 2014#i32)) :
    ∃ ord, keyOrdinal index t.id = some ord ∧ index.keys.val[ord.val]? = some t.id ∧
      (ord, t.id) ∈ titles.rows.val := by
  obtain ⟨ht, _, hx, _, _, hxkey, _, _, htype, hlo, hhi⟩ := h
  have htype' : mx.info_type_id = 101#i32 := IScalar.eq_of_val_eq htype
  have hseedRow := seed_mem db 101#i32 mx hx htype'
  rw [← hseed] at hseedRow
  have hidxKey : t.id ∈ index.keys.val :=
    (hidx.2.2.2 t.id).mpr ⟨(mx.movie_id, mx.id), hseedRow, hxkey⟩
  obtain ⟨ord, ho, hpos⟩ := keyOrdinal_of_mem index t.id hidxKey
  refine ⟨ord, ho, hpos, ?_⟩
  rw [htitles]
  apply List.mem_filterMap.mpr
  refine ⟨t, ht, ?_⟩
  have hlo' : 2008#i32 < t.production_year := hlo
  have hhi' : t.production_year < 2014#i32 := hhi
  simp only [titleMatch, if_pos (And.intro hlo' hhi'), ho, Option.map_some]

theorem info_witness_retained (db : CompactDb) (t : Title) (mi mx : MovieInfo) (ci : CastInfo)
    (h : Joined db t mi mx ci) (index : KeyIndex) (ord : Usize)
    (ho : keyOrdinal index t.id = some ord) (hpos : index.keys.val[ord.val]? = some t.id)
    (titles info : MatchedRows) (ht : MatchedAt index.keys.val.length titles)
    (htitle : (ord, t.id) ∈ titles.rows.val)
    (hinfo : info.rows.val = db.movie_infos.val.filterMap (infoMatch index titles.counts 3#i32)) :
    (ord, mi.id) ∈ info.rows.val := by
  obtain ⟨_, hm, _, _, hmkey, _, _, hmtype, _, _, _⟩ := h
  have htype : mi.info_type_id = 3#i32 := IScalar.eq_of_val_eq hmtype
  have hb := (List.getElem?_eq_some_iff.mp hpos).choose
  have hlive := live_of_match index.keys.val.length titles ht ord t.id hb htitle
  rw [hinfo]
  exact List.mem_filterMap.mpr ⟨mi, hm, by simp [infoMatch, htype, hmkey, ho, hlive]⟩

theorem cast_witness_retained (db : CompactDb) (t : Title) (mi mx : MovieInfo) (ci : CastInfo)
    (h : Joined db t mi mx ci) (index : KeyIndex) (ord : Usize)
    (ho : keyOrdinal index t.id = some ord) (hpos : index.keys.val[ord.val]? = some t.id)
    (info : MatchedRows) (hi : MatchedAt index.keys.val.length info)
    (hinfo : (ord, mi.id) ∈ info.rows.val) :
    (ord, ci.id) ∈ db.cast_infos.val.filterMap (castMatch index info.counts) := by
  obtain ⟨_, _, _, hc, _, _, hckey, _, _, _, _⟩ := h
  have hb := (List.getElem?_eq_some_iff.mp hpos).choose
  have hlive := live_of_match index.keys.val.length info hi ord mi.id hb hinfo
  exact List.mem_filterMap.mpr ⟨ci, hc, by simp [castMatch, hckey, ho, hlive]⟩

end JoblightCompactRowQ46_optimized
