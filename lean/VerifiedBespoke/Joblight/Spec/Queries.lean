import VerifiedBespoke.Joblight.Spec.Schema

open JOBLight

/--
SELECT mc.id, t.id, mi_idx.id
FROM movie_companies mc, title t, movie_info_idx mi_idx
WHERE t.id = mc.movie_id AND t.id = mi_idx.movie_id
  AND mi_idx.info_type_id = 112 AND mc.company_type_id = 2.
-/
def q1_fol : Query :=
  {{ (mc.id: int, movie: int, mi.id: int) |
    movie_companies(mc.id, movie, mc.company_id, 2, mc.note) ∧
    title(movie, t.title, t.imdb_index, t.kind_id, t.production_year, t.imdb_id,
      t.phonetic_code, t.episode_of_id, t.season_nr, t.episode_nr, t.series_years, t.md5sum) ∧
    movie_info_idx(mi.id, movie, 112, mi.info, mi.note) }}

/--
SELECT mc.id, t.id, mi_idx.id FROM
movie_companies mc,title t,movie_info_idx mi_idx
WHERE t.id=mc.movie_id
  AND t.id=mi_idx.movie_id AND mi_idx.info_type_id=113
  AND mc.company_type_id=2 AND t.production_year>2005
  AND t.production_year<2010;
-/
def q2_fol : Query :=
  {{ (mc.id: int, movie: int, mi.id: int) |
    movie_companies(mc.id, movie, mc.company_id, 2, mc.note) ∧
    title(movie, t.title, t.imdb_index, t.kind_id, t.production_year, t.imdb_id,
      t.phonetic_code, t.episode_of_id, t.season_nr, t.episode_nr, t.series_years, t.md5sum) ∧
    movie_info_idx(mi.id, movie, 113, mi.info, mi.note) ∧
    t.production_year: int > 2005 ∧ t.production_year: int < 2010 }}

/--
SELECT mc.id, t.id, mi_idx.id
FROM movie_companies mc, title t, movie_info_idx mi_idx
WHERE t.id = mc.movie_id AND t.id = mi_idx.movie_id
  AND mi_idx.info_type_id = 112 AND mc.company_type_id = 2
  AND t.production_year > 2010;
-/
def q3_fol : Query :=
  {{ (mc.id: int, movie: int, mi.id: int) |
    movie_companies(mc.id, movie, mc.company_id, 2, mc.note) ∧
    title(movie, t.title, t.imdb_index, t.kind_id, t.production_year, t.imdb_id,
      t.phonetic_code, t.episode_of_id, t.season_nr, t.episode_nr, t.series_years, t.md5sum) ∧
    movie_info_idx(mi.id, movie, 112, mi.info, mi.note) ∧
    t.production_year: int > 2010 }}

/--
SELECT ci.id, t.id, mc.id
FROM cast_info ci, title t, movie_companies mc
WHERE t.id = ci.movie_id AND t.id = mc.movie_id
  AND ci.role_id = 4;
-/
def q24_fol : Query :=
  {{ (ci.id: int, movie: int, mc.id: int) |
    cast_info(ci.id, ci.person_id, movie, ci.person_role_id, ci.note, ci.nr_order, 4) ∧
    title(movie, t.title, t.imdb_index, t.kind_id, t.production_year, t.imdb_id,
      t.phonetic_code, t.episode_of_id, t.season_nr, t.episode_nr, t.series_years, t.md5sum) ∧
    movie_companies(mc.id, movie, mc.company_id, mc.company_type_id, mc.note) }}

/--
SELECT t.id, ci.id, mc.id
FROM title t, cast_info ci, movie_companies mc
WHERE t.id = mc.movie_id AND t.id = ci.movie_id
  AND t.production_year > 1990;
-/
def q30_fol : Query :=
  {{ (movie: int, ci.id: int, mc.id: int) |
    title(movie, t.title, t.imdb_index, t.kind_id, t.production_year, t.imdb_id,
      t.phonetic_code, t.episode_of_id, t.season_nr, t.episode_nr, t.series_years, t.md5sum) ∧
    cast_info(ci.id, ci.person_id, movie, ci.person_role_id, ci.note, ci.nr_order, ci.role_id) ∧
    movie_companies(mc.id, movie, mc.company_id, mc.company_type_id, mc.note) ∧
    t.production_year: int > 1990 }}

/--
SELECT t.id, mi.id, mi_idx.id, ci.id
FROM title t, movie_info mi, movie_info_idx mi_idx, cast_info ci
WHERE t.id = mi.movie_id AND t.id = mi_idx.movie_id AND t.id = ci.movie_id
  AND mi.info_type_id = 3 AND mi_idx.info_type_id = 101
  AND t.production_year > 2008 AND t.production_year < 2014;
-/
def q46_fol : Query :=
  {{ (movie: int, mi.id: int, mi_idx.id: int, ci.id: int) |
    title(movie, t.title, t.imdb_index, t.kind_id, t.production_year, t.imdb_id,
      t.phonetic_code, t.episode_of_id, t.season_nr, t.episode_nr, t.series_years, t.md5sum) ∧
    movie_info(mi.id, movie, 3, mi.info, mi.note) ∧
    movie_info_idx(mi_idx.id, movie, 101, mi_idx.info, mi_idx.note) ∧
    cast_info(ci.id, ci.person_id, movie, ci.person_role_id, ci.note, ci.nr_order, ci.role_id) ∧
    t.production_year: int > 2008 ∧ t.production_year: int < 2014 }}

/--
SELECT t.id, mi.id, mi_idx.id, ci.id, mk.id
FROM title t, movie_info mi, movie_info_idx mi_idx, cast_info ci, movie_keyword mk
WHERE t.id = mi.movie_id AND t.id = mi_idx.movie_id AND t.id = ci.movie_id
  AND t.id = mk.movie_id
  AND mi.info_type_id = 3 AND mi_idx.info_type_id = 100;
-/
def q61_fol : Query :=
  {{ (movie: int, mi.id: int, mi_idx.id: int, ci.id: int, mk.id: int) |
    title(movie, t.title, t.imdb_index, t.kind_id, t.production_year, t.imdb_id,
      t.phonetic_code, t.episode_of_id, t.season_nr, t.episode_nr, t.series_years, t.md5sum) ∧
    movie_info(mi.id, movie, 3, mi.info, mi.note) ∧
    movie_info_idx(mi_idx.id, movie, 100, mi_idx.info, mi_idx.note) ∧
    cast_info(ci.id, ci.person_id, movie, ci.person_role_id, ci.note, ci.nr_order, ci.role_id) ∧
    movie_keyword(mk.id, movie, mk.keyword_id) }}
