import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Auxs.Groups
import VerifiedBespoke.Joblight.Optimized.Q61.CompactRow.Auxs.Range

open Aeneas Aeneas.Std alloc.vec Result ControlFlow
open joblight_optimized_compact_q61.optimized joblight_optimized_compact_q61.schema

namespace JoblightCompactRowQ61_optimized

set_option maxHeartbeats 1200000

abbrev Output := Vec RowTMiMiIdxCiMk

def readAt {α : Type} (v : Vec α) (i : Usize) : Result α :=
  Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i

theorem readAt_spec {α : Type} (v : Vec α) (i : Usize) (x : α)
    (h : v.val[i.val]? = some x) :
    readAt v i ⦃ result => result = x ⦄ := by
  unfold readAt
  have hb := (List.getElem?_eq_some_iff.mp h).1
  step as ⟨value, hv⟩
  grind

theorem readAt_default_spec {α : Type} [Inhabited α] (v : Vec α) (i : Usize)
    (h : i.val < v.val.length) :
    readAt v i ⦃ result => result = v.val[i.val]! ⦄ :=
  readAt_spec v i _ (by
    rw [List.getElem?_eq_getElem h, getElem!_pos v.val i.val h])

theorem bind_eq_spec {α β : Type} {r : Result α} {k : α → Result β} {x : α}
    {post : β → Prop} (hr : r ⦃ y => y = x ⦄) (hk : k x ⦃ post ⦄) :
    (r >>= k) ⦃ post ⦄ := by
  apply WP.spec_bind hr
  intro y hy
  cases hy
  exact hk

structure SliceRep (column : join.GroupColumn) (group : Nat) (xs : List I32) : Prop where
  bounds : ∃ lo hi : Usize,
    column.offsets.val[group]? = some lo ∧ column.offsets.val[group + 1]? = some hi ∧
    lo.val ≤ hi.val ∧ hi.val ≤ column.values.val.length ∧
    (column.values.val.drop lo.val).take (hi.val - lo.val) = xs

theorem column_slice {column : join.GroupColumn} {keys : List I32} {rows : List KeyRow}
    (h : ColumnRep column keys rows) {group : Nat} {key : I32}
    (hk : keys[group]? = some key) :
    SliceRep column group (payloads rows key) :=
  ⟨h.2.2 group key hk⟩

def withSlice {β : Type} (column : join.GroupColumn) (group : Usize)
    (next : Usize → Usize → Result β) : Result β := do
  let lo ← readAt column.offsets group
  let upper ← group + 1#usize
  let hi ← readAt column.offsets upper
  next lo hi

theorem withSlice_spec {β : Type} {column : join.GroupColumn} {group : Usize} {xs : List I32}
    (h : SliceRep column group.val xs) (next : Usize → Usize → Result β)
    (post : β → Prop)
    (hnext : ∀ lo hi, lo.val ≤ hi.val → hi.val ≤ column.values.val.length →
      (column.values.val.drop lo.val).take (hi.val - lo.val) = xs → next lo hi ⦃ post ⦄) :
    withSlice column group next ⦃ post ⦄ := by
  obtain ⟨lo, hi, hlo, hhi, hord, hbound, hxs⟩ := h.bounds
  unfold withSlice
  apply bind_eq_spec (readAt_spec _ _ _ hlo)
  have hplus : group.val + 1 ≤ Usize.max := by
    have hh := (List.getElem?_eq_some_iff.mp hhi).1
    have hlen := column.offsets.property
    omega
  step as ⟨upper, hupper⟩
  apply bind_eq_spec (readAt_spec _ _ hi (by simpa only [hupper] using hhi))
  exact hnext lo hi hord hbound hxs

def keywordRows (t mi idx ci : I32) (keywords : List I32) : List RowTMiMiIdxCiMk :=
  keywords.map fun mk => ⟨t, mi, idx, ci, mk⟩

def castRows (t mi idx : I32) (cast keywords : List I32) : List RowTMiMiIdxCiMk :=
  cast.flatMap fun ci => keywordRows t mi idx ci keywords

def indexRows (t mi : I32) (indices cast keywords : List I32) : List RowTMiMiIdxCiMk :=
  indices.flatMap fun idx => castRows t mi idx cast keywords

def infoRows (t : I32) (info indices cast keywords : List I32) : List RowTMiMiIdxCiMk :=
  info.flatMap fun mi => indexRows t mi indices cast keywords

def productRows (titles info indices cast keywords : List I32) : List RowTMiMiIdxCiMk :=
  titles.flatMap fun t => infoRows t info indices cast keywords

private theorem keyword_loop_spec (v : Vec I32) (lo hi : Usize) (t mi idx ci : I32)
    (out : Output) (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ v.val.length)
    (keys : List I32) (hkeys : (v.val.drop lo.val).take (hi.val - lo.val) = keys)
    (hcap : out.val.length + (keywordRows t mi idx ci keys).length ≤ Usize.max) :
    q61.emit_loop0_loop0_loop0 {start := lo, «end» := hi} v t mi out idx ci
      ⦃ result => result.val = out.val ++ keywordRows t mi idx ci keys ⦄ := by
  unfold q61.emit_loop0_loop0_loop0
  let f := fun mk : I32 => ([⟨t, mi, idx, ci, mk⟩] : List RowTMiMiIdxCiMk)
  have he := rangeOutputs_values v.val f hlo hhi
  rw [hkeys] at he
  have heq : rangeOutputs (fun i => f v.val[i]!) lo.val hi.val = keywordRows t mi idx ci keys :=
    he.trans (List.map_eq_flatMap (f := fun mk => (⟨t, mi, idx, ci, mk⟩ : RowTMiMiIdxCiMk))).symm
  apply WP.spec_mono (rangeAppend_spec lo hi out (fun i => f v.val[i]!)
    (q61.emit_loop0_loop0_loop0.body v t mi idx ci) id _ (by intros; rfl)
    hlo (by simpa only [heq] using hcap) ?_)
  · rintro _ ⟨res, rfl, hr⟩
    simpa only [id_eq, heq] using hr
  · intro iter i res _ hib hsize
    apply bind_eq_spec (readAt_default_spec v i (by omega))
    have hlen : res.val.length < Usize.max := by
      change res.val.length + 1 ≤ Usize.max at hsize
      omega
    step as ⟨out', hout'⟩
    exact ⟨out', rfl, hout'⟩

private theorem cast_loop_spec (v : Vec I32) (lo hi : Usize) (kw : join.GroupColumn)
    (group : Usize) (t mi idx : I32) (out : Output)
    (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ v.val.length)
    (cast keys : List I32) (hcast : (v.val.drop lo.val).take (hi.val - lo.val) = cast)
    (hkeys : SliceRep kw group.val keys)
    (hcap : out.val.length + (castRows t mi idx cast keys).length ≤ Usize.max) :
    q61.emit_loop0_loop0 {start := lo, «end» := hi} v kw group t mi out idx
      ⦃ result => result.1 = kw ∧ result.2.val = out.val ++ castRows t mi idx cast keys ⦄ := by
  unfold q61.emit_loop0_loop0
  let f := fun ci => keywordRows t mi idx ci keys
  have he := rangeOutputs_values v.val f hlo hhi
  rw [hcast] at he
  apply WP.spec_mono (rangeAppend_spec lo hi out (fun i => f v.val[i]!)
    (q61.emit_loop0_loop0.body v kw group t mi idx) (fun res => (kw, res)) _
    (by intros; rfl) hlo (by simpa only [he, castRows, f] using hcap) ?_)
  · rintro _ ⟨res, rfl, hr⟩
    exact ⟨rfl, by simpa only [he, castRows, f] using hr⟩
  · intro iter i res _ hib hsize
    apply bind_eq_spec (readAt_default_spec v i (by omega))
    apply withSlice_spec hkeys
    intro a b ha hb hs
    apply WP.spec_bind (keyword_loop_spec kw.values a b t mi idx v.val[i.val]! res ha hb keys hs hsize)
    intro res' hr
    exact ⟨res', rfl, hr⟩

private theorem index_loop_spec (v : Vec I32) (lo hi : Usize) (cast kw : join.GroupColumn)
    (group : Usize) (t mi : I32) (out : Output)
    (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ v.val.length)
    (indices cs keys : List I32) (hidx : (v.val.drop lo.val).take (hi.val - lo.val) = indices)
    (hcast : SliceRep cast group.val cs) (hkeys : SliceRep kw group.val keys)
    (hcap : out.val.length + (indexRows t mi indices cs keys).length ≤ Usize.max) :
    q61.emit_loop0 {start := lo, «end» := hi} v cast kw group t mi out
      ⦃ result => result.val = out.val ++ indexRows t mi indices cs keys ⦄ := by
  unfold q61.emit_loop0
  let f := fun idx => castRows t mi idx cs keys
  have he := rangeOutputs_values v.val f hlo hhi
  rw [hidx] at he
  apply WP.spec_mono (rangeAppendThread_spec lo hi kw out (fun i => f v.val[i]!)
    (fun iter curr res => q61.emit_loop0.body v cast group t mi iter curr res) _
    (by intros; rfl) hlo (by simpa only [he, indexRows, f] using hcap) ?_)
  · intro res hr
    simpa only [he, indexRows, f] using hr
  · intro iter i res _ hib hsize
    apply bind_eq_spec (readAt_default_spec v i (by omega))
    apply withSlice_spec hcast
    intro a b ha hb hs
    apply WP.spec_bind (cast_loop_spec cast.values a b kw group t mi v.val[i.val]! res ha hb
      cs keys hs hkeys hsize)
    rintro ⟨kw', res'⟩ ⟨hkw, hr⟩
    change kw' = kw at hkw
    subst kw'
    exact ⟨res', rfl, hr⟩

theorem emit_spec (cols : q61.Columns) (group : Usize) (t mi : I32) (out : Output)
    (indices cs keys : List I32) (hidx : SliceRep cols.info_idx group.val indices)
    (hcast : SliceRep cols.cast group.val cs) (hkeys : SliceRep cols.keywords group.val keys)
    (hcap : out.val.length + (indexRows t mi indices cs keys).length ≤ Usize.max) :
    q61.emit cols group t mi out
      ⦃ result => result.val = out.val ++ indexRows t mi indices cs keys ⦄ := by
  unfold q61.emit
  apply withSlice_spec hidx
  intro lo hi hlo hhi hx
  exact index_loop_spec cols.info_idx.values lo hi cols.cast cols.keywords group t mi
    out hlo hhi indices cs keys hx hcast hkeys hcap


structure PayloadColumns where
  titles : List I32
  info : List I32
  infoIdx : List I32
  cast : List I32
  keywords : List I32

def PayloadColumns.rows (p : PayloadColumns) : List RowTMiMiIdxCiMk :=
  productRows p.titles p.info p.infoIdx p.cast p.keywords

structure GroupSlices (cols : q61.Columns) (group : Nat) (p : PayloadColumns) : Prop where
  titles : SliceRep cols.titles group p.titles
  info : SliceRep cols.info group p.info
  infoIdx : SliceRep cols.info_idx group p.infoIdx
  cast : SliceRep cols.cast group p.cast
  keywords : SliceRep cols.keywords group p.keywords

private theorem info_loop_spec (cols : q61.Columns) (group t : Usize) (out : Output)
    (lo hi : Usize) (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ cols.info.values.val.length)
    (ht : t.val < cols.titles.values.val.length)
    (p : PayloadColumns) (hp : GroupSlices cols group.val p)
    (hxs : (cols.info.values.val.drop lo.val).take (hi.val - lo.val) = p.info)
    (hcap : out.val.length +
      (infoRows cols.titles.values.val[t.val]! p.info p.infoIdx p.cast p.keywords).length ≤ Usize.max) :
    q61.execute_loop5_loop0_loop0 {start := lo, «end» := hi} cols.titles.offsets cols.titles.values
      cols.info.offsets cols.info.values cols.info_idx cols.cast cols.keywords out group t
      ⦃ res => res.val = out.val ++
        infoRows cols.titles.values.val[t.val]! p.info p.infoIdx p.cast p.keywords ⦄ := by
  unfold q61.execute_loop5_loop0_loop0
  let f := fun mi => indexRows cols.titles.values.val[t.val]! mi p.infoIdx p.cast p.keywords
  have he := rangeOutputs_values cols.info.values.val f hlo hhi
  rw [hxs] at he
  apply WP.spec_mono (rangeAppend_spec lo hi out (fun i => f cols.info.values.val[i]!)
    (q61.execute_loop5_loop0_loop0.body cols.titles.offsets cols.titles.values cols.info.offsets
      cols.info.values cols.info_idx cols.cast cols.keywords group t)
    id _ (by intros; rfl) hlo (by simpa only [he, infoRows, f] using hcap) ?_)
  · rintro _ ⟨res, rfl, hr⟩
    simpa only [id_eq, he, infoRows, f] using hr
  · intro iter i res _ hib hsize
    apply bind_eq_spec (readAt_default_spec cols.titles.values t ht)
    apply bind_eq_spec (readAt_default_spec cols.info.values i (by omega))
    apply WP.spec_bind (emit_spec cols group cols.titles.values.val[t.val]!
      cols.info.values.val[i.val]! res p.infoIdx p.cast p.keywords hp.infoIdx hp.cast hp.keywords hsize)
    intro out' hout'
    exact ⟨out', rfl, hout'⟩

private theorem title_loop_spec (cols : q61.Columns) (group : Usize) (out : Output)
    (lo hi : Usize) (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ cols.titles.values.val.length)
    (p : PayloadColumns) (hp : GroupSlices cols group.val p)
    (hxs : (cols.titles.values.val.drop lo.val).take (hi.val - lo.val) = p.titles)
    (hcap : out.val.length + p.rows.length ≤ Usize.max) :
    q61.execute_loop5_loop0 {start := lo, «end» := hi} cols.titles.offsets cols.titles.values
      cols.info cols.info_idx cols.cast cols.keywords out group
      ⦃ res => res.1 = cols.info ∧ res.2.val = out.val ++ p.rows ⦄ := by
  unfold q61.execute_loop5_loop0
  let f := fun t => infoRows t p.info p.infoIdx p.cast p.keywords
  have he := rangeOutputs_values cols.titles.values.val f hlo hhi
  rw [hxs] at he
  apply WP.spec_mono (rangeAppend_spec lo hi out (fun i => f cols.titles.values.val[i]!)
    (q61.execute_loop5_loop0.body cols.titles.offsets cols.titles.values cols.info cols.info_idx
      cols.cast cols.keywords group) (fun res => (cols.info, res)) _
    (by intros; rfl) hlo (by simpa only [he, PayloadColumns.rows, productRows, f] using hcap) ?_)
  · rintro _ ⟨res, rfl, hr⟩
    exact ⟨rfl, by simpa only [he, PayloadColumns.rows, productRows, f] using hr⟩
  · intro iter i res _ hib hsize
    apply withSlice_spec hp.info
    intro a b ha hb hs
    apply WP.spec_bind (info_loop_spec cols group i res a b ha hb (by omega) p hp hs hsize)
    intro out' hout'
    exact ⟨out', rfl, hout'⟩

def allRows (groups : Nat) (data : Nat → PayloadColumns) : List RowTMiMiIdxCiMk :=
  (List.range groups).flatMap (fun i => (data i).rows)

theorem emit_groups_spec (cols : q61.Columns) (groups : Usize) (out : Output)
    (data : Nat → PayloadColumns) (hs : ∀ g < groups.val, GroupSlices cols g (data g))
    (hsize : out.val.length + (allRows groups.val data).length ≤ Usize.max) :
    q61.execute_loop5 {start := 0#usize, «end» := groups} cols.titles cols.info cols.info_idx
      cols.cast cols.keywords out ⦃ res => res.val = out.val ++ allRows groups.val data ⦄ := by
  unfold q61.execute_loop5
  have he : rangeOutputs (fun i => (data i).rows) 0#usize.val groups.val =
      allRows groups.val data := by
    simp [rangeOutputs, allRows]
  apply WP.spec_mono (rangeAppendThread_spec 0#usize groups cols.info out (fun i => (data i).rows)
    (fun iter info res => q61.execute_loop5.body cols.titles cols.info_idx cols.cast cols.keywords
      iter info res) _ (by intros; rfl) (by scalar_tac) (by simpa only [he] using hsize) ?_)
  · intro res hr
    simpa only [he] using hr
  · intro iter g res _ hg hcap
    have hp := hs g.val hg
    apply withSlice_spec hp.titles
    intro lo hi hlo hhi hxs
    apply WP.spec_bind (title_loop_spec cols g res lo hi hlo hhi (data g.val) hp hxs hcap)
    rintro ⟨info, res'⟩ ⟨heq, hout⟩
    change info = cols.info at heq
    subst info
    exact ⟨res', rfl, hout⟩

end JoblightCompactRowQ61_optimized
