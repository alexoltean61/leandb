/// Cap direct-address storage at 32 MiB on 64-bit hosts. Negative or wider keys
/// use an index-linked hash fallback, with no assumptions about the database.
const DENSE_LIMIT: i32 = 4_194_304;

pub fn filled(len: usize, value: usize) -> Vec<usize> {
    let mut result = Vec::new();
    for _ in 0..len {
        result.push(value);
    }
    result
}

fn dense_size(rows: &Vec<(i32, i32)>) -> usize {
    let mut suitable = true;
    let mut largest = 0;
    for i in 0..rows.len() {
        let key = rows[i].0;
        if key < 0 || key >= DENSE_LIMIT {
            suitable = false;
        } else if key > largest {
            largest = key;
        }
    }
    if suitable { largest as usize + 1 } else { 0 }
}

/// Map distinct signed join keys to compact ordinals. Zero denotes an empty
/// slot/link; stored ordinals are shifted by one. Duplicate keys share an ordinal.
pub struct KeyIndex {
    keys: Vec<i32>,
    slots: Vec<usize>,
    next: Vec<usize>,
    dense: bool,
}

impl KeyIndex {
    pub fn new(rows: &Vec<(i32, i32)>) -> Self {
        let direct = dense_size(rows);
        let size = if direct > 0 {
            direct
        } else if rows.len() > 0 {
            rows.len()
        } else {
            1
        };
        let mut index = Self {
            keys: Vec::new(),
            slots: filled(size, 0),
            next: Vec::new(),
            dense: direct > 0,
        };
        for i in 0..rows.len() {
            index.insert(rows[i].0);
        }
        index
    }

    pub fn len(&self) -> usize {
        self.keys.len()
    }
    pub fn is_dense(&self) -> bool {
        self.dense
    }

    #[inline(always)]
    pub fn lookup(&self, key: i32) -> Option<usize> {
        if self.dense {
            if key < 0 {
                return None;
            }
            let position = key as usize;
            if position >= self.slots.len() {
                return None;
            }
            let code = self.slots[position];
            if code == 0 { None } else { Some(code - 1) }
        } else {
            let bucket = (key as u32 as usize) % self.slots.len();
            let mut code = self.slots[bucket];
            let mut result = None;
            let mut searching = true;
            while searching && code != 0 {
                let ordinal = code - 1;
                if self.keys[ordinal] == key {
                    result = Some(ordinal);
                    searching = false;
                } else {
                    code = self.next[ordinal];
                }
            }
            result
        }
    }

    fn insert(&mut self, key: i32) {
        if let None = self.lookup(key) {
            self.keys.push(key);
            let code = self.keys.len();
            if self.dense {
                self.slots[key as usize] = code;
            } else {
                let bucket = (key as u32 as usize) % self.slots.len();
                self.next.push(self.slots[bucket]);
                self.slots[bucket] = code;
            }
        }
    }
}
