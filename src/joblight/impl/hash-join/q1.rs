use super::table::{ChainTable, build};
use super::schema::{Db, RowMcTMiIdx};

/// The largest filtered relation is scanned; the other two are built.
pub enum ProbeSide {
    Companies,
    Titles,
    InfoIdx,
}

/// Choose by post-filter cardinalities. Ties prefer companies, then titles.
pub fn choose_probe(companies: usize, titles: usize, infos: usize) -> ProbeSide {
    if companies >= titles && companies >= infos {
        ProbeSide::Companies
    } else if titles >= infos {
        ProbeSide::Titles
    } else {
        ProbeSide::InfoIdx
    }
}

/// Probe two chaining tables and emit every matching pair of build rows.
/// Build-side order is (titles, infos), (companies, infos), or
/// (companies, titles), respectively, for the three probe-side choices.
pub fn probe(
    rows: &Vec<(i32, i32)>,
    left: &ChainTable,
    right: &ChainTable,
    side: &ProbeSide,
) -> Vec<RowMcTMiIdx> {
    let mut result = Vec::new();
    for i in 0..rows.len() {
        let row = rows[i];
        let mut left_cursor = left.head(row.0);
        while let Some(left_index) = left_cursor {
            let l = left.entry(left_index);
            if l.key == row.0 {
                let mut right_cursor = right.head(row.0);
                while let Some(right_index) = right_cursor {
                    let r = right.entry(right_index);
                    if r.key == row.0 {
                        let output = match side {
                            ProbeSide::Companies => RowMcTMiIdx {
                                mc_id: row.1,
                                t_id: l.value,
                                mi_idx_id: r.value,
                            },
                            ProbeSide::Titles => RowMcTMiIdx {
                                mc_id: l.value,
                                t_id: row.1,
                                mi_idx_id: r.value,
                            },
                            ProbeSide::InfoIdx => RowMcTMiIdx {
                                mc_id: l.value,
                                t_id: r.value,
                                mi_idx_id: row.1,
                            },
                        };
                        result.push(output);
                    }
                    right_cursor = r.next;
                }
            }
            left_cursor = l.next;
        }
    }
    result
}

/*
SELECT mc.id, t.id, mi_idx.id
FROM movie_companies mc, title t, movie_info_idx mi_idx
WHERE t.id = mc.movie_id AND t.id = mi_idx.movie_id
  AND mi_idx.info_type_id = MI_IDX_INFO_TYPE_ID
  AND mc.company_type_id = MC_COMPANY_TYPE_ID;
*/
/// Filter/project, build the two smallest inputs, and probe with the largest.
/// No aggregate and no uniqueness assumption: duplicates produce all matches.
/// Output order depends on the chosen plan; SQL bag semantics are preserved.
pub fn query<const MI_IDX_INFO_TYPE_ID: i32, const MC_COMPANY_TYPE_ID: i32>(
    db: &Db,
) -> Vec<RowMcTMiIdx> {
    let mut companies = Vec::new();
    for i in 0..db.movie_companies.len() {
        let mc = &db.movie_companies[i];
        if mc.company_type_id == MC_COMPANY_TYPE_ID {
            companies.push((mc.movie_id, mc.id));
        }
    }
    let mut titles = Vec::new();
    for i in 0..db.titles.len() {
        let t = &db.titles[i];
        titles.push((t.id, t.id));
    }
    let mut infos = Vec::new();
    for i in 0..db.movie_info_idxs.len() {
        let mi = &db.movie_info_idxs[i];
        if mi.info_type_id == MI_IDX_INFO_TYPE_ID {
            infos.push((mi.movie_id, mi.id));
        }
    }
    let side = choose_probe(companies.len(), titles.len(), infos.len());
    match side {
        ProbeSide::Companies => probe(&companies, &build(&titles), &build(&infos), &side),
        ProbeSide::Titles => probe(&titles, &build(&companies), &build(&infos), &side),
        ProbeSide::InfoIdx => probe(&infos, &build(&companies), &build(&titles), &side),
    }
}

pub fn q1(db: &Db) -> Vec<RowMcTMiIdx> {
    query::<112, 2>(db)
}
