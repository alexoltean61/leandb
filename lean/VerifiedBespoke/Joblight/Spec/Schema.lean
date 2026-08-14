import VerifiedBespoke.Abstraction
import VerifiedBespoke.VerifiedBespoke

namespace JOBLight

inductive Rel where
  | castInfo
  | movieCompanies
  | title
  | movie_info
  | movie_info_idx
  | movie_keyword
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
    | .movieCompanies =>
      [⟨"id", .integer⟩,
        ⟨"movie_id", .integer⟩,
        ⟨"company_id", .integer⟩,
        ⟨"company_type_id", .integer⟩,
        ⟨"note", .string⟩]
    | .title =>
      [⟨"id", .integer⟩,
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
        ⟨"md5sum", .string⟩]
    | .movie_info =>
      [⟨"id", .integer⟩,
        ⟨"movie_id", .integer⟩,
        ⟨"info_type_id", .integer⟩,
        ⟨"info", .string⟩,
        ⟨"note", .string⟩]
    | .movie_info_idx =>
      [⟨"id", .integer⟩,
        ⟨"movie_id", .integer⟩,
        ⟨"info_type_id", .integer⟩,
        ⟨"info", .string⟩,
        ⟨"note", .string⟩]
    | .movie_keyword =>
      [⟨"id", .integer⟩, ⟨"movie_id", .integer⟩, ⟨"keyword_id", .integer⟩]

scoped instance : HasSorts Rel where
  sorts R := Schema.sorts R

abbrev cast_info : Rel := .castInfo
abbrev title : Rel := .title
abbrev movie_companies : Rel := .movieCompanies
abbrev movie_info : Rel := .movie_info
abbrev movie_info_idx : Rel := .movie_info_idx
abbrev movie_keyword : Rel := .movie_keyword

end JOBLight
