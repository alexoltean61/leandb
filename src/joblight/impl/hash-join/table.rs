/// One build row. Equal keys retain distinct entries (SQL bag semantics).
pub struct Entry {
    pub key: i32,
    pub value: i32,
    pub next: Option<usize>,
}

/// Separate chaining using indices rather than heap-linked nodes.
/// Invariant: bucket heads index entries, and each next index is strictly smaller
/// than the index of its node. Insertion preserves this acyclic-chain invariant.
pub struct ChainTable {
    buckets: Vec<Option<usize>>,
    entries: Vec<Entry>,
}

impl ChainTable {
    /// Zero requested buckets becomes one, so hashing never divides by zero.
    pub fn new(bucket_count: usize) -> Self {
        let count = if bucket_count == 0 { 1 } else { bucket_count };
        let mut buckets = Vec::new();
        for _ in 0..count {
            buckets.push(None);
        }
        Self {
            buckets,
            entries: Vec::new(),
        }
    }

    fn bucket(&self, key: i32) -> usize {
        // Casting through u32 handles the full i32 domain, including MIN.
        (key as u32 as usize) % self.buckets.len()
    }

    pub fn insert(&mut self, key: i32, value: i32) {
        let bucket = self.bucket(key);
        let next = self.buckets[bucket];
        let index = self.entries.len();
        self.entries.push(Entry { key, value, next });
        self.buckets[bucket] = Some(index);
    }

    /// Start a bucket scan; callers must still compare the complete key.
    pub fn head(&self, key: i32) -> Option<usize> {
        self.buckets[self.bucket(key)]
    }

    pub fn entry(&self, index: usize) -> &Entry {
        &self.entries[index]
    }
}

/// Build a multimap from (join key, projected row ID) pairs.
pub fn build(rows: &Vec<(i32, i32)>) -> ChainTable {
    let mut table = ChainTable::new(rows.len());
    // Prepending in reverse retains input order inside each bucket.
    let mut remaining = rows.len();
    while remaining > 0 {
        remaining -= 1;
        let row = rows[remaining];
        table.insert(row.0, row.1);
    }
    table
}
