import VerifiedBespoke.Abstraction
import VerifiedBespoke.VerifiedBespoke

open Aeneas Aeneas.Std verified_bespoke

namespace Verif

set_option maxHeartbeats 1000000

section Spec

/-! # Schema definition

    At some point these definitions should be automatically derived
-/

inductive Rel where
  | castInfo
  | title
deriving DecidableEq, Fintype

scoped instance : Schema where
  Rel := Rel
  attrs
    | .castInfo =>
      [ ⟨"id", .integer⟩,
        ⟨"person_id", .integer⟩,
        ⟨"movie_id", .integer⟩,
        ⟨"person_role_id", .integer⟩,
        ⟨"note", .string⟩,
        ⟨"nr_order", .integer⟩,
        ⟨"role_id", .integer⟩ ]
    | .title =>
      [ ⟨"id", .integer⟩,
        ⟨"title", .string⟩,
        ⟨"imdb_index", .string⟩,
        ⟨"kind_id", .integer⟩,
        ⟨"production_year", .integer⟩,
        ⟨"imdb_id", .integer⟩,
        ⟨"phonetic_code", .string⟩,
        ⟨"episode_of_id", .integer⟩,
        ⟨"season_nr", .integer⟩,
        ⟨"episode_nr", .integer⟩,
        ⟨"series_years", .string⟩,
        ⟨"md5sum", .string⟩ ]

scoped instance : HasSorts Rel where
  sorts R := Schema.sorts R

abbrev CastInfo : Rel := .castInfo
abbrev Title : Rel := .title

/--
SELECT `t.imdb_id`, `ci.person_id`, `t.imdb_id` FROM `cast_info ci`,`title t`
    WHERE `t.id` = `ci.movie_id`;
-/
def q1_fol : Query :=
  {{ (t.imdb_id: int, ci.person_id: int, t.imdb_id: int) |
        CastInfo(ci.id,
          ci.person_id, ci.movie_id, ci.person_role_id,
          ci.note, ci.nr_order, ci.role_id) ∧
        Title(t.id,
            t.title, t.imdb_index, t.kind_id,
            t.production_year, t.imdb_id, t.phonetic_code,
            t.episode_of_id, t.season_nr, t.episode_nr,
            t.series_years, t.md5sum) ∧
        t.id: int = ci.movie_id }}

/-! # Abstraction instances

    Converting Rust structs into DBTuples, and Rust databases into Lean databases.

    At some point these definitions should be automatically derived.
-/

instance : RecordAbs verified_bespoke.CastInfo CastInfo where
  abs ci :=
    ⟨↟ci.id, ↟ci.person_id, ↟ci.movie_id, ↟ci.person_role_id, ↟ci.note, ↟ci.nr_order, ↟ci.role_id⟩
instance : RecordAbs verified_bespoke.Title Title where
  abs t :=
    ⟨↟t.id, ↟t.title, ↟t.imdb_index, ↟t.kind_id, ↟t.production_year, ↟t.imdb_id, ↟t.phonetic_code,
    ↟t.episode_of_id, ↟t.season_nr, ↟t.episode_nr, ↟t.series_years, ↟t.md5sum⟩
instance : RecordAbs Q1 q1_fol where
  abs (q : Q1) :=
    ⟨↟q.t_imdb_id, ↟q.ci_person_id, ↟q.t_imdb_id_2⟩
instance : DBAbs Db where
  abs rust := Database.mk fun R =>
    match R with
    | .castInfo => ↟rust.cast_infos
    | .title    => ↟rust.titles

end Spec

/-! # Correctness proof for Q1 -/

lemma spec_iff {pgm : Result β} {P Q : WP.Post β}:
  pgm ⦃ res => P res → Q res ⦄ →
  (pgm ⦃ res => P res → Q res ⦄ → pgm ⦃ res => Q res → P res ⦄) →
    pgm ⦃ res => P res ↔ Q res ⦄ := by
  intro h1 h2
  cases pgm <;> grind

lemma spec_if {pgm : Result β} {P : Prop} {Q : WP.Post β}
  (h1 : P → pgm ⦃ res => Q res ⦄) (h2 : pgm ⦃ _ => True ⦄) :
    pgm ⦃ res => P → Q res ⦄ := by
  cases pgm <;> grind

lemma spec_dependentIf {α : Sort u}
  {pgm : Result β} {Q : α → WP.Post β}
  (h1 : (x : α) → pgm ⦃ res => Q x res ⦄) (h2 : pgm ⦃ _ => True ⦄) :
    pgm ⦃ res => (x : α) → Q x res ⦄ := by
  cases pgm <;> grind

lemma spec_true {pgm : Result β} {P : WP.Post β}
  (h1 : pgm ⦃ P ⦄)  :
    pgm ⦃ _ => True ⦄ := by
  cases pgm <;> grind

lemma spec_all {α : Type u} [Inhabited α]
  {pgm : Result β} {P : α → WP.Post β}:
  (∀ x : α, pgm ⦃ res => P x res ⦄) →
    pgm ⦃ res => ∀ x : α, P x res ⦄ := by
  intro h1
  apply spec_dependentIf h1
  apply spec_true (h1 _)
  apply Inhabited.default

lemma spec_all' {α : Type u}
  {pgm : Result β} {P : α → WP.Post β}:
  pgm ⦃ res => ∀ x : α, P x res ⦄ →
    ∀ x : α, pgm ⦃ res => P x res ⦄ := by
  cases pgm <;> grind

lemma spec_allIff {α : Type u} [Inhabited α]
  {pgm : Result β} {P : α → WP.Post β}:
    pgm ⦃ res => ∀ x : α, P x res ⦄ ↔ ∀ x : α, pgm ⦃ res => P x res ⦄ :=
  Iff.intro spec_all' spec_all

lemma get_title_spec (db : Db) :
  (get_title db idx) ⦃ res =>
      ((∀ t ∈ db.titles.1, idx ≠ t.id) ∧ res = none) ∨
      ∃ t ∈ db.titles.1, idx = t.id ∧ res = some t ⦄ := by
  apply loop.spec_decr_nat
      (inv := fun iter =>
        iter.end = db.titles.length ∧ iter.start ≤ iter.end ∧
        (∀ i < iter.start.val, ∀ t,
          db.titles.1[i]? = some t → idx ≠ t.id))
      (measure := fun iter => iter.end - iter.start)
  · intro iter ⟨hInvEnd, hInvStart, hInvIdx⟩
    unfold get_title_loop.body
    step
    split
    · simp [List.mem_iff_getElem?]
      grind
    next i =>
      simp at o_post1
      step
      split <;> grind
  · grind

lemma castInfo_asSet_subset_domain (db : Db) (ci : verified_bespoke.CastInfo)
    (h : ci ∈ (↑db.cast_infos : List _)) :
    (↟ci : DBTuple (sorts CastInfo)).asSet ⊆ (↟db : Database).domain :=
  Database.asSet_subset_domain (R := CastInfo) (by
    simp only [DBAbs.abs, RecordAbs.relAbs, List.mem_toFinset]
    exact List.mem_map_of_mem h)

lemma title_asSet_subset_domain (db : Db) (t : verified_bespoke.Title)
    (h : t ∈ (↑db.titles : List _)) :
    (↟t : DBTuple (sorts Title)).asSet ⊆ (↟db : Database).domain :=
  Database.asSet_subset_domain (R := Title) (by
    simp only [DBAbs.abs, RecordAbs.relAbs, List.mem_toFinset]
    exact List.mem_map_of_mem h)

theorem q1_sound (db : Db) :
  (q1 db) ⦃ res => tuple ∈ ↟res → tuple ∈ q1_fol.output ↟db ⦄ := by
  simp only [Query.output, Set.mem_toFinset]
  apply loop.spec_decr_nat
      (inv := fun ⟨iter, res⟩ =>
          iter.end = db.cast_infos.length ∧ iter.start ≤ iter.end ∧
          res.length ≤ iter.start ∧
          (tuple ∈ ↟res → tuple.satQuery q1_fol ↟db))
      (measure := fun (iter, _) => iter.end - iter.start)
  · intro ⟨iter, res⟩ ⟨hInvEnd, hInvStart, hInvRes, hResLen⟩
    unfold q1_loop.body
    simp only [alloc.vec.Vec.index_slice_index] at hInvRes ⊢
    step ; split
    next =>
      simp only [WP.spec_ok,] ; assumption
    next i =>
      simp only [Option.some.injEq, reduceCtorEq, false_and, if_false_right] at o_post1
      obtain ⟨o_post1, o_post3, o_post4⟩ := o_post1
      step
      step with get_title_spec
      split
      · grind
      next t =>
      · simp at o1_post
        step
        · apply And.intro _ (And.intro _ (And.intro _ (And.intro _ _)))
          · grind
          · grind
          · grind
          · simp [recordAbsAppend res1_post, RecordAbs.abs]
            intro h ; apply Or.elim h
            · clear h hInvRes res1_post res1
              intro h; subst h
              let η := @Assignment.fromIm
                [⟨_, "ci.id"⟩, ⟨_, "ci.person_id"⟩, ⟨_, "ci.person_role_id"⟩, ⟨_, "ci.note"⟩, ⟨_, "ci.nr_order"⟩, ⟨_, "ci.role_id"⟩, ⟨_, "t.title"⟩, ⟨_, "t.imdb_index"⟩, ⟨_, "t.kind_id"⟩, ⟨_, "t.production_year"⟩, ⟨_, "t.imdb_id"⟩, ⟨_, "t.phonetic_code"⟩, ⟨_, "t.episode_of_id"⟩, ⟨_, "t.season_nr"⟩, ⟨_, "t.episode_nr"⟩, ⟨_, "t.series_years"⟩, ⟨_, "t.md5sum"⟩, ⟨_, "t.id"⟩, ⟨_, "ci.movie_id"⟩]
                (↟ci.id, ↟ci.person_id, ↟ci.person_role_id, ↟ci.note, ↟ci.nr_order, ↟ci.role_id, ↟t.title, ↟t.imdb_index, ↟t.kind_id, ↟t.production_year, ↟t.imdb_id, ↟t.phonetic_code, ↟t.episode_of_id, ↟t.season_nr, ↟t.episode_nr, ↟t.series_years, ↟t.md5sum, ↟t.id, ↟ci.movie_id)
              exists ⟨η,
                by rw [Assignment.fromImDom, ←Form.fvListFinset]; decide,
                by
                  have hci := castInfo_asSet_subset_domain db ci (by aesop)
                  have ht := title_asSet_subset_domain db t (h := o1_post.1)
                  simp [DBTuple.asSet, RecordAbs.abs] at hci ht
                  intro var hvar
                  rw [adom]
                  apply Finset.mem_union_right
                  simp [q1_fol] at hvar
                  simp [η, Assignment.fromIm, Assignment.eval]
                  fin_cases hvar <;>
                    first | { apply hci ; simp } | { apply ht ; simp }
              ⟩
              apply And.intro
              · unfold Form.sat
                simp [q1_fol, satConj]
                simp [Form.sat', η]
                simp [Assignment.evalT, Assignment.eval]
                clear η
                -- Checkpoint here, look at infoview
                apply And.intro _ (And.intro _ _)
                · simp [DBAbs.abs, RecordAbs.relAbs]
                  exists ci -- should be just grind:
                  simp [RecordAbs.abs, Assignment.fromIm]
                  grind
                · simp [DBAbs.abs, RecordAbs.relAbs]
                  exists t
                  apply And.intro
                  · exact o1_post.1
                  · -- should be just grind:
                    simp [RecordAbs.abs, Assignment.fromIm]
                · simp [TypeAbs.abs, o1_post.2, Assignment.fromIm]
              · -- should be just grind:
                simp [Assignment.fromIm, Assignment.eval, Assignment.evalVars, η, q1_fol]
            · assumption
          · grind
  · simp [RecordAbs.relAbs, OfNat.ofNat]

lemma castInfo_invariant {db : Db} :
    ∀ ciAbs ∈ (↟db).fact CastInfo,
    ∃ i : ℕ, ∃ rec,
      db.cast_infos[i]? = some rec ∧ ↟rec = ciAbs := by
  intro ciAbs h
  simp [DBAbs.abs, RecordAbs.relAbs] at h
  obtain ⟨rec, hmem, habs⟩ := h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  exact ⟨i, rec, hi, habs⟩

lemma title_invariant {db : Db} :
    ∀ tAbs ∈ (↟db).fact Title,
    ∃ i : ℕ, ∃ rec,
      db.titles[i]? = some rec ∧ ↟rec = tAbs := by
  intro tAbs h
  simp [DBAbs.abs, RecordAbs.relAbs] at h
  obtain ⟨rec, hmem, habs⟩ := h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  exact ⟨i, rec, hi, habs⟩

theorem q1_complete (db : Db)
  (h : tuple ∈ q1_fol.output ↟db)
  (hPk : ∀ t₁ ∈ db.titles.val, ∀ t₂ ∈ db.titles.val, t₁.id = t₂.id → t₁ = t₂) :
    (q1 db) ⦃ res => tuple ∈ ↟res ⦄ := by
  simp only [Query.output, Set.mem_toFinset, DBTuple.satQuery] at h
  obtain ⟨η, hSat, hTup⟩ := h
  simp [q1_fol, Assignment.evalVars] at hTup
  simp [q1_fol, Form.sat, Form.domain, TermL.domain,
    satConj, Form.sat', Assignment.evalT] at hSat
  obtain ⟨hCi, hTit, hEq⟩ := hSat
  obtain ⟨i, at_i, hi, abs_i⟩ := @castInfo_invariant _ _ hCi
  obtain ⟨j, at_j, hj, abs_j⟩ := @title_invariant _ _ hTit
  clear hCi hTit
  apply loop.spec_decr_nat
      (inv := fun ⟨iter, res⟩ =>
          iter.end = db.cast_infos.length ∧ iter.start ≤ iter.end ∧
          res.length ≤ iter.start ∧
          (iter.start < i+1 ∨ tuple ∈ ↟res))
      (measure := fun (iter, _) => iter.end - iter.start)
  · intro ⟨iter, res⟩ ⟨hInvEnd, hInvStart, hResLen, hInv⟩
    unfold q1_loop.body
    simp only [alloc.vec.Vec.index_slice_index] at hInv ⊢
    step ; split
    next => grind
    next currIdx =>
      simp at o_post1
      step
      step with get_title_spec
      split
      next =>
        subst ci_post
        simp at ⊢ o1_post
        apply
          And.intro (by grind)
            (And.intro (by grind)
              (And.intro (by grind)
                (And.intro _ (by grind))))
        simp [o_post1] at ⊢ o1_post
        apply Or.elim hInv
        · intro h
          apply Or.inl
          apply Nat.lt_of_le_of_ne
          · grind
          · intro hIter ; subst hIter ; clear h hInv
            apply o1_post at_j
            · grind
            · simp [RecordAbs.abs, TypeAbs.abs, hEq] at abs_i abs_j
              clear hEq
              rw [Prod.eq_iff_fst_eq_snd_eq] at abs_j
              simp at abs_j
              rw [abs_j.1] ; clear abs_j
              rw [Prod.eq_iff_fst_eq_snd_eq, Prod.eq_iff_fst_eq_snd_eq, Prod.eq_iff_fst_eq_snd_eq] at abs_i
              simp at abs_i
              rw [←abs_i.2.2.1] ; clear abs_i
              grind
        · grind
      next t =>
        simp at o1_post
        obtain ⟨t_inDb, hEq2⟩ := o1_post
        step
        apply
          And.intro (by grind)
            (And.intro (by grind)
              (And.intro (by grind)
                (And.intro _ (by grind))))
        apply Or.elim hInv
        · intro h ; clear hInv
          simp [Nat.le_iff_lt_or_eq] at h
          simp [o_post1, recordAbsAppend res1_post, RecordAbs.abs]
          clear res1_post
          apply Or.elim h
          · grind
          · clear h
            intro heqi ; subst heqi
            simp ; apply Or.inl
            simp [←hTup, TypeAbs.abs]
            clear hTup
            simp [RecordAbs.abs] at abs_j abs_i
            rw [Prod.eq_iff_fst_eq_snd_eq, Prod.eq_iff_fst_eq_snd_eq, Prod.eq_iff_fst_eq_snd_eq, Prod.eq_iff_fst_eq_snd_eq, Prod.eq_iff_fst_eq_snd_eq, Prod.eq_iff_fst_eq_snd_eq] at abs_j
            rw [Prod.eq_iff_fst_eq_snd_eq, Prod.eq_iff_fst_eq_snd_eq] at abs_i
            simp at abs_j abs_i
            simp [←abs_j.2.2.2.2.2.1, ←abs_i.2.1]
            simp [←abs_j.1, ←abs_i.2.2.1, TypeAbs.abs] at hEq
            clear abs_j abs_i
            obtain ⟨_, currIdxEq, _⟩ := o_post1
            subst currIdxEq ; subst ci_post
            -- look at hi
            have : ↑iter.start < db.cast_infos.len := by grind
            have : db.cast_infos[↑iter.start] = at_i := by grind
            subst this ; clear hi
            --
            suffices t = at_j from by
              subst this; simp [TypeAbs.abs]
            replace hEq2 : at_j.id = t.id := by grind
            clear hEq
            apply hPk <;> grind
        · simp [recordAbsAppend res1_post]
          grind
  · simp

lemma Finset.eq_iff_equimem {s₁ s₂ : Finset α} : s₁ = s₂ ↔ (∀ x, x ∈ s₁ ↔ x ∈ s₂) := by
  apply Iff.intro
  · intro a x
    subst a
    simp_all only
  · intro a
    ext a_1 : 1
    simp_all only

theorem q1_sat_spec (db : Db)
  (hPk : ∀ t₁ ∈ db.titles.val, ∀ t₂ ∈ db.titles.val, t₁.id = t₂.id → t₁ = t₂) :
    (q1 db) ⦃ res => ↟res = q1_fol.output ↟db ⦄ := by
  simp [Finset.eq_iff_equimem]
  apply spec_all
  intro tuple
  apply spec_iff
  · apply q1_sound
  · intro hSound
    apply spec_if _ (spec_true hSound)
    intro
    apply q1_complete
    repeat assumption

end Verif
