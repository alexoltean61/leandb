-- Fixed specification used by the existing hash-join Q3 proof.
import VerifiedBespoke.Joblight.Spec
import VerifiedBespoke.Joblight.HashJoin.Q3.FullRow.Generated

open Aeneas Aeneas.Std joblight_hash_join_q3.schema
open JOBLight
open scoped JOBLight

namespace JoblightHashJoinQ3

instance : RecordAbs CastInfo Rel.castInfo where
  abs x :=
    ⟨↟x.id, ↟x.person_id, ↟x.movie_id, ↟x.person_role_id, ↟x.note, ↟x.nr_order, ↟x.role_id⟩

instance : RecordAbs MovieCompanies Rel.movieCompanies where
  abs x := ⟨↟x.id, ↟x.movie_id, ↟x.company_id, ↟x.company_type_id, ↟x.note⟩

instance : RecordAbs Title Rel.title where
  abs x :=
    ⟨↟x.id, ↟x.title, ↟x.imdb_index, ↟x.kind_id, ↟x.production_year, ↟x.imdb_id,
      ↟x.phonetic_code, ↟x.episode_of_id, ↟x.season_nr, ↟x.episode_nr, ↟x.series_years, ↟x.md5sum⟩

instance : RecordAbs MovieInfo Rel.movie_info where
  abs x :=
    ⟨↟x.id, ↟x.movie_id, ↟x.info_type_id, ↟x.info, ↟x.note⟩

instance : RecordAbs MovieKeyword Rel.movie_keyword where
  abs x := ⟨↟x.id, ↟x.movie_id, ↟x.keyword_id⟩

instance : RecordAbs MovieInfoIdx Rel.movie_info_idx where
  abs x := ⟨↟x.id, ↟x.movie_id, ↟x.info_type_id, ↟x.info, ↟x.note⟩

instance : RecordAbs RowMcTMiIdx q3_fol where
  abs r := ⟨↟r.mc_id, ↟r.t_id, ↟r.mi_idx_id⟩

instance : DBAbs Db where
  abs db := Database.mk fun R =>
    match R with
    | .castInfo => ↟db.cast_infos
    | .movieCompanies => ↟db.movie_companies
    | .title => ↟db.titles
    | .movie_info => ↟db.movie_infos
    | .movie_info_idx => ↟db.movie_info_idxs
    | .movie_keyword => ↟db.movie_keywords

end JoblightHashJoinQ3
