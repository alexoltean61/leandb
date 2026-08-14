const MAX_TITLE_KEYS: usize = 1_000_000;

/*
CREATE TABLE cast_info (
    id integer NOT NULL PRIMARY KEY,
    person_id integer NOT NULL,
    movie_id integer NOT NULL,
    person_role_id integer,
    note text,
    nr_order integer,
    role_id integer NOT NULL
);
*/
pub struct CastInfo {
    pub id: i32,
    pub person_id: i32,
    pub movie_id: i32,
    pub person_role_id: i32,
    pub note: String,
    pub nr_order: i32,
    pub role_id: i32,
}

/*
CREATE TABLE title (
    id integer NOT NULL PRIMARY KEY,
    title text NOT NULL,
    imdb_index character varying(12),
    kind_id integer NOT NULL,
    production_year integer,
    imdb_id integer,
    phonetic_code character varying(5),
    episode_of_id integer,
    season_nr integer,
    episode_nr integer,
    series_years character varying(49),
    md5sum character varying(32)
);
*/
pub struct Title {
    pub id: i32,
    pub title: String,
    pub imdb_index: String,
    pub kind_id: i32,
    pub production_year: i32,
    pub imdb_id: i32,
    pub phonetic_code: String,
    pub episode_of_id: i32,
    pub season_nr: i32,
    pub episode_nr: i32,
    pub series_years: String,
    pub md5sum: String,
}

pub struct Db {
    pub cast_infos: Vec<CastInfo>,
    pub titles: Vec<Title>,
}

pub struct Q1 {
    pub t_imdb_id: i32,
    pub ci_person_id: i32,
    pub t_imdb_id_2: i32,
}

pub fn get_title(db: &Db, idx: i32) -> Option<&Title>
{
    for i in 0..db.titles.len()
    {
        let t = &db.titles[i];
        if t.id == idx {
            return Some(t);
        }
    }
    return None;
}

/*
SELECT t.imdb_id, ci.person_id, t.imdb_id FROM cast_info ci,title t
    WHERE t.id=ci.movie_id;
*/
pub fn q1(db: &Db) -> Vec<Q1>
{
    let mut res: Vec<Q1> = Vec::new();

    for i in 0..db.cast_infos.len()
    {
        let ci = &db.cast_infos[i];
        match get_title(db, ci.movie_id) {
            Some(t) => res.push(Q1 {
                t_imdb_id: t.imdb_id,
                ci_person_id: ci.person_id,
                t_imdb_id_2: t.imdb_id,
            }),
            None => (),
        }
    }

    res
}

// Both implementations equal `q1_spec(db)`, so their output sequences are equal.
// Exec functions cannot be called directly in Verus specifications.
pub fn q1_inline(db: &Db) -> Vec<Q1>
{
    let mut res = Vec::new();

    for i in 0..db.cast_infos.len()
    {
        let ci = &db.cast_infos[i];
        for j in 0..db.titles.len()
        {
            let t = &db.titles[j];
            if t.id == ci.movie_id {
                res.push(Q1 {
                    t_imdb_id: t.imdb_id,
                    ci_person_id: ci.person_id,
                    t_imdb_id_2: t.imdb_id,
                });

                // Keep the first matching title, just like `get_title`.
                break;
            }
        }
    }

    res
}

// Reversed nested-loop join: scan titles first and then find their cast rows.
// This returns the same rows as `q1`, although their order can differ because
// results are now grouped by title rather than by cast-info row.
// Compile these alternative joins only in tests so the extracted binary keeps
// the same set of functions.
#[cfg(test)]
pub fn q1_titles_first(db: &Db) -> Vec<Q1> {
    let mut res = Vec::new();

    for t in &db.titles {
        for ci in &db.cast_infos {
            if t.id == ci.movie_id {
                res.push(Q1 {
                    t_imdb_id: t.imdb_id,
                    ci_person_id: ci.person_id,
                    t_imdb_id_2: t.imdb_id,
                });
            }
        }
    }

    res
}


// Iterator version of the reversed loop. `flat_map` turns each title's list
// of matching cast rows into one flat result vector.
//
// The vector iterators used here are outside the extracted implementation.
// Keeping this test-only lets the suite compare traversal order and multiplicity
// with the loop-based variant.
#[cfg(test)]
pub fn q1_titles_first_iter(db: &Db) -> Vec<Q1> {
    db.titles
        .iter()
        .flat_map(|t| {
            db.cast_infos
                .iter()
                .filter(move |ci| t.id == ci.movie_id)
                .map(move |ci| Q1 {
                    t_imdb_id: t.imdb_id,
                    ci_person_id: ci.person_id,
                    t_imdb_id_2: t.imdb_id,
                })
        })
        .collect()
}

// Build an index once, then perform an O(1) average-time lookup for each cast
// row. This keeps `q1`'s cast-info ordering and avoids repeatedly scanning the
// title table.
#[cfg(test)]
pub fn q1_indexed(db: &Db) -> Vec<Q1> {
    use std::collections::HashMap;

    let titles_by_id: HashMap<i32, &Title> = db.titles.iter().map(|t| (t.id, t)).collect();

    db.cast_infos
        .iter()
        .filter_map(|ci| {
            titles_by_id.get(&ci.movie_id).map(|t| Q1 {
                t_imdb_id: t.imdb_id,
                ci_person_id: ci.person_id,
                t_imdb_id_2: t.imdb_id,
            })
        })
        .collect()
}

pub struct Q2 {
    pub count: u32,
}

/*
SELECT COUNT(*) FROM cast_info ci,title t
    WHERE t.id=ci.movie_id
        AND t.production_year>LOWER_BOUND
        AND t.production_year<BOUND_BOUND;
*/
pub fn q2(db: &Db, lower_bound: i32, upper_bound: i32) -> Vec<Q2> {
    let mut count: u32 = 0;

    // Declare a fixed-size frequency array on the heap (Box::new)
    let mut titles_index = Box::new([false; MAX_TITLE_KEYS]);
    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        if t.production_year > lower_bound && t.production_year < upper_bound {
            titles_index[t.id as usize] = true;
        }
    }

    for i in 0..db.cast_infos.len() {
        let ci = &db.cast_infos[i];
        if (ci.movie_id as usize) < MAX_TITLE_KEYS && titles_index[ci.movie_id as usize] {
            count += 1;
        }
    }

    Vec::from([Q2 { count: count }])
}

pub fn main() {}
