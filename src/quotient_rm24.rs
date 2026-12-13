// Priority 1 & Priority 2 Core Engine:
// 1. Expected-O(m) 3D Coset-Quotient Projection (RREF 3-pivot O(1) linear homomorphism +
//    flat open-addressing hash table + single linear scan for min & second-min, ZERO sorting!).
// 2. Exact 2D Coset-Quotient Weight-23/24 RM(n-4, n) Search:
//    - Theorem 2: U-invariant subcode = {S subset F_2^n/U : |S| even, XOR(S) = 0}.
//    - Theorem 3a: Exact O(m) collapse of ALL empty-coset Weight-23/24 moves via top-5 active cosets.
//    - Theorem 3c: Exact Balanced-Split Threshold MITM + Depth-3 Avoidance-Tree Buckets (O(1) worst-case
//      insert & query per triple, ZERO quadratic bucket collision blowup!).
// 3. Exhaustive Brute-Force Exactness Oracle Test + FullSignature Verification +
//    Real Benchmark Timing & Stuck-State Escape Experiments.

use std::collections::{HashMap, HashSet};
use std::fs::{self, File};
use std::io::Write;
use std::time::Instant;

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self { Self(seed.max(1)) }
    #[inline]
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    #[inline]
    fn usize(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }
}

#[derive(PartialEq, Eq, Debug)]
struct FullSignature {
    lin: u64,
    quad: Vec<(u8, u8)>,
    cubic: Vec<(u8, u8, u8)>,
}

fn compute_full_signature(n: usize, cols: &[u64]) -> FullSignature {
    let mut lin = 0u64;
    for &v in cols { lin ^= v; }
    let mut quad = Vec::new();
    let mut cubic = Vec::new();
    for i in 0..n {
        let bi = 1u64 << i;
        for j in (i + 1)..n {
            let bij = bi | (1u64 << j);
            let mut qp = 0u8;
            for &v in cols {
                if (v & bij) == bij { qp ^= 1; }
            }
            if qp == 1 { quad.push((i as u8, j as u8)); }
            for k in (j + 1)..n {
                let mask = bij | (1u64 << k);
                let mut cp = 0u8;
                for &v in cols {
                    if (v & mask) == mask { cp ^= 1; }
                }
                if cp == 1 { cubic.push((i as u8, j as u8, k as u8)); }
            }
        }
    }
    FullSignature { lin, quad, cubic }
}

#[inline]
fn simplify_cols(cols: &mut Vec<u64>) {
    cols.sort_unstable();
    let mut out = Vec::with_capacity(cols.len());
    let mut i = 0;
    while i < cols.len() {
        let v = cols[i];
        let mut j = i + 1;
        while j < cols.len() && cols[j] == v { j += 1; }
        if v != 0 && ((j - i) & 1) == 1 { out.push(v); }
        i = j;
    }
    *cols = out;
}

fn load_parity_file(path: &str) -> Option<(usize, Vec<u64>)> {
    let text = fs::read_to_string(path).ok()?;
    let mut n = 0usize;
    let mut cols = Vec::new();
    for line in text.lines() {
        let s = line.trim();
        if s.is_empty() || s.starts_with('#') {
            if let Some(rest) = s.strip_prefix("# n =") {
                if let Some(num) = rest.split(',').next() {
                    if let Ok(v) = num.trim().parse::<usize>() { n = v; }
                }
            }
            continue;
        }
        let bits = s.split_whitespace().next().unwrap();
        if n == 0 { n = bits.len(); }
        let mut val = 0u64;
        for (idx, ch) in bits.chars().rev().enumerate() {
            if ch == '1' { val |= 1u64 << idx; }
        }
        if val != 0 { cols.push(val); }
    }
    simplify_cols(&mut cols);
    Some((n, cols))
}

fn save_parity_file(path: &str, title: &str, n: usize, cols: &[u64]) {
    let mut f = File::create(path).unwrap();
    writeln!(f, "# {}", title).unwrap();
    writeln!(f, "# n = {}, T-count = {}", n, cols.len()).unwrap();
    for &v in cols {
        let mut s = String::with_capacity(n);
        for b in (0..n).rev() {
            s.push(if ((v >> b) & 1) == 1 { '1' } else { '0' });
        }
        writeln!(f, "{}  (0x{:x})", s, v).unwrap();
    }
}

// ============================================================================
// Reusable O(1)-clear Open-Addressing Hash Tables (FxHash for u64 keys)
// ============================================================================

#[inline(always)]
fn hash_u64(x: u64) -> usize {
    (x.wrapping_mul(0x9E3779B97F4A7C15) >> 32) as usize
}

/// Fast O(m) occupancy counter for coset quotient projections.
/// Uses generation stamping so clear() is O(1) and scan over touched slots is O(k) <= O(m).
struct CosetCounter {
    keys: Vec<u64>,
    counts: Vec<u8>,
    gens: Vec<u32>,
    touched: Vec<usize>,
    mask: usize,
    cur_gen: u32,
}

impl CosetCounter {
    fn new(min_cap: usize) -> Self {
        let cap = min_cap.next_power_of_two().max(64);
        Self {
            keys: vec![0; cap],
            counts: vec![0; cap],
            gens: vec![0; cap],
            touched: Vec::with_capacity(cap / 2),
            mask: cap - 1,
            cur_gen: 1,
        }
    }

    #[inline]
    fn ensure_capacity(&mut self, needed: usize) {
        if needed * 2 + 8 > self.keys.len() {
            let cap = (needed * 2 + 8).next_power_of_two();
            self.keys.resize(cap, 0);
            self.counts.resize(cap, 0);
            self.gens.resize(cap, 0);
            self.mask = cap - 1;
            self.cur_gen = 1;
            for g in &mut self.gens { *g = 0; }
        }
    }

    #[inline]
    fn clear(&mut self) {
        self.touched.clear();
        self.cur_gen = self.cur_gen.wrapping_add(1);
        if self.cur_gen == 0 {
            for g in &mut self.gens { *g = 0; }
            self.cur_gen = 1;
        }
    }

    #[inline(always)]
    fn inc(&mut self, key: u64) {
        let g = self.cur_gen;
        let mask = self.mask;
        let mut idx = hash_u64(key) & mask;
        loop {
            if self.gens[idx] != g {
                self.gens[idx] = g;
                self.keys[idx] = key;
                self.counts[idx] = 1;
                self.touched.push(idx);
                return;
            }
            if self.keys[idx] == key {
                self.counts[idx] += 1;
                return;
            }
            idx = (idx + 1) & mask;
        }
    }

    #[inline(always)]
    fn get(&self, key: u64) -> u8 {
        let g = self.cur_gen;
        let mask = self.mask;
        let mut idx = hash_u64(key) & mask;
        loop {
            if self.gens[idx] != g { return 0; }
            if self.keys[idx] == key { return self.counts[idx]; }
            idx = (idx + 1) & mask;
        }
    }
}

// ============================================================================
// PRIORITY 2: RREF Canonical Linear Homomorphism + Expected-O(m) 3D Projection
// ============================================================================

#[derive(Clone, Copy)]
struct Basis3 {
    b: [u64; 3],
    p: [u32; 3],
}

#[inline]
fn rref_3d(mut v0: u64, mut v1: u64, mut v2: u64) -> Option<Basis3> {
    if v0 == 0 { return None; }
    let p0 = v0.trailing_zeros();
    if ((v1 >> p0) & 1) != 0 { v1 ^= v0; }
    if ((v2 >> p0) & 1) != 0 { v2 ^= v0; }
    if v1 == 0 { return None; }
    let p1 = v1.trailing_zeros();
    if ((v0 >> p1) & 1) != 0 { v0 ^= v1; }
    if ((v2 >> p1) & 1) != 0 { v2 ^= v1; }
    if v2 == 0 { return None; }
    let p2 = v2.trailing_zeros();
    if ((v0 >> p2) & 1) != 0 { v0 ^= v2; }
    if ((v1 >> p2) & 1) != 0 { v1 ^= v2; }
    Some(Basis3 { b: [v0, v1, v2], p: [p0, p1, p2] })
}

#[inline(always)]
fn proj3(mut x: u64, basis: &Basis3) -> u64 {
    x ^= ((x >> basis.p[0]) & 1).wrapping_neg() & basis.b[0];
    x ^= ((x >> basis.p[1]) & 1).wrapping_neg() & basis.b[1];
    x ^= ((x >> basis.p[2]) & 1).wrapping_neg() & basis.b[2];
    x
}

/// Expected-O(m) 3D Coset-Quotient Global 4-Cube Projection (ZERO sorting!).
/// Returns (best_4cube_delta, c1, c2, best_multicoset_delta).
fn project_3d_om(
    cols: &[u64],
    basis: &Basis3,
    allow_zero_coset: bool,
    counter: &mut CosetCounter,
) -> (i32, u64, u64, i32) {
    counter.ensure_capacity(cols.len() + 2);
    counter.clear();
    for &v in cols {
        counter.inc(proj3(v, basis));
    }

    let mut best1_cost = 100i32;
    let mut best1_key = u64::MAX;
    let mut best2_cost = 100i32;
    let mut best2_key = u64::MAX;

    let mut neg_sum = 0i32;
    let mut neg_cnt = 0usize;
    let mut max_neg = -100i32;
    let mut min_nonneg = 100i32;

    let mut saw_zero = false;
    for &slot in &counter.touched {
        let key = counter.keys[slot];
        let occ = counter.counts[slot] as i32;
        if key == 0 { saw_zero = true; }
        let cost = if key == 0 && allow_zero_coset {
            7 - 2 * occ
        } else {
            8 - 2 * occ
        };
        if cost < best1_cost {
            best2_cost = best1_cost;
            best2_key = best1_key;
            best1_cost = cost;
            best1_key = key;
        } else if cost < best2_cost {
            best2_cost = cost;
            best2_key = key;
        }
        if cost < 0 {
            neg_sum += cost;
            neg_cnt += 1;
            if cost > max_neg { max_neg = cost; }
        } else if cost < min_nonneg {
            min_nonneg = cost;
        }
    }

    // Consider empty zero-coset (cost 7) if allowed and not seen
    if allow_zero_coset && !saw_zero {
        let cost = 7;
        if cost < best1_cost {
            best2_cost = best1_cost;
            best2_key = best1_key;
            best1_cost = cost;
            best1_key = 0;
        } else if cost < best2_cost {
            best2_cost = cost;
            best2_key = 0;
        }
        if cost < min_nonneg { min_nonneg = cost; }
    }
    // Empty standard coset has cost 8
    if best2_cost > 8 {
        best2_cost = 8;
        best2_key = u64::MAX - 1;
    }
    if min_nonneg > 8 { min_nonneg = 8; }

    let delta_4cube = best1_cost + best2_cost;
    let delta_multi = if neg_cnt == 0 {
        delta_4cube
    } else if (neg_cnt & 1) == 0 {
        neg_sum
    } else {
        let opt_add = neg_sum + min_nonneg;
        if neg_cnt >= 3 {
            opt_add.min(neg_sum - max_neg)
        } else {
            opt_add
        }
    };

    (delta_4cube, best1_key, best2_key, delta_multi)
}

/// Baseline O(m log m) sort-based 3D projection for micro-benchmark comparison.
fn project_3d_sort_baseline(cols: &[u64], w: [u64; 3], allow_zero_coset: bool) -> i32 {
    let mut reps: Vec<u64> = Vec::with_capacity(cols.len());
    let c0 = 0u64;
    let c1 = w[0];
    let c2 = w[1];
    let c3 = w[0] ^ w[1];
    let c4 = w[2];
    let c5 = w[0] ^ w[2];
    let c6 = w[1] ^ w[2];
    let c7 = w[0] ^ w[1] ^ w[2];
    for &v in cols {
        let mut r = v ^ c0;
        let t = v ^ c1; if t < r { r = t; }
        let t = v ^ c2; if t < r { r = t; }
        let t = v ^ c3; if t < r { r = t; }
        let t = v ^ c4; if t < r { r = t; }
        let t = v ^ c5; if t < r { r = t; }
        let t = v ^ c6; if t < r { r = t; }
        let t = v ^ c7; if t < r { r = t; }
        reps.push(r);
    }
    reps.sort_unstable();
    let mut best1 = 100i32;
    let mut best2 = 100i32;
    let mut saw_zero = false;
    let mut i = 0;
    while i < reps.len() {
        let key = reps[i];
        let mut j = i + 1;
        while j < reps.len() && reps[j] == key { j += 1; }
        if key == 0 { saw_zero = true; }
        let occ = (j - i) as i32;
        let cost = if key == 0 && allow_zero_coset { 7 - 2 * occ } else { 8 - 2 * occ };
        if cost < best1 { best2 = best1; best1 = cost; }
        else if cost < best2 { best2 = cost; }
        i = j;
    }
    if allow_zero_coset && !saw_zero {
        let cost = 7;
        if cost < best1 { best2 = best1; best1 = cost; }
        else if cost < best2 { best2 = cost; }
    }
    if best2 > 8 { best2 = 8; }
    best1 + best2
}

// ============================================================================
// PRIORITY 1: Exact 2D Coset-Quotient Weight-23/24 RM(n-4, n) Search
// ============================================================================

#[derive(Clone, Copy)]
struct Basis2 {
    b: [u64; 2],
    p: [u32; 2],
}

#[inline]
fn rref_2d(mut v0: u64, mut v1: u64) -> Option<Basis2> {
    if v0 == 0 { return None; }
    let p0 = v0.trailing_zeros();
    if ((v1 >> p0) & 1) != 0 { v1 ^= v0; }
    if v1 == 0 { return None; }
    let p1 = v1.trailing_zeros();
    if ((v0 >> p1) & 1) != 0 { v0 ^= v1; }
    Some(Basis2 { b: [v0, v1], p: [p0, p1] })
}

#[inline(always)]
fn proj2(mut x: u64, basis: &Basis2) -> u64 {
    x ^= ((x >> basis.p[0]) & 1).wrapping_neg() & basis.b[0];
    x ^= ((x >> basis.p[1]) & 1).wrapping_neg() & basis.b[1];
    x
}

/// Depth-3 Avoidance Tree node for O(1) worst-case disjoint-triple lookup per XOR bucket!
#[derive(Clone, Copy)]
struct AvoidNode {
    t: [u16; 3],
    w: i8,
    children: [u32; 3],
}

#[inline]
fn query_avoid(arena: &[AvoidNode], mut cur: u32, q: [u16; 3]) -> Option<([u16; 3], i8)> {
    while cur != 0 {
        let node = &arena[cur as usize];
        let r0 = node.t[0];
        if r0 == q[0] || r0 == q[1] || r0 == q[2] {
            cur = node.children[0];
            continue;
        }
        let r1 = node.t[1];
        if r1 == q[0] || r1 == q[1] || r1 == q[2] {
            cur = node.children[1];
            continue;
        }
        let r2 = node.t[2];
        if r2 == q[0] || r2 == q[1] || r2 == q[2] {
            cur = node.children[2];
            continue;
        }
        return Some((node.t, node.w));
    }
    None
}

fn insert_avoid(arena: &mut Vec<AvoidNode>, root: &mut u32, t: [u16; 3], w: i8, depth: u8) {
    if *root == 0 {
        let idx = arena.len() as u32;
        arena.push(AvoidNode { t, w, children: [0, 0, 0] });
        *root = idx;
        return;
    }
    if depth == 3 { return; }
    let node_idx = *root as usize;
    let rep = arena[node_idx].t;
    for slot in 0..3 {
        let x = rep[slot];
        if x != t[0] && x != t[1] && x != t[2] {
            let mut child = arena[node_idx].children[slot];
            insert_avoid(arena, &mut child, t, w, depth + 1);
            arena[node_idx].children[slot] = child;
        }
    }
}

/// Open-addressing hash map: xor_sum: u64 -> AvoidanceTree root idx (u32), O(1) clear via generation tag.
struct XorBucketTable {
    keys: Vec<u64>,
    roots: Vec<u32>,
    gens: Vec<u32>,
    mask: usize,
    cur_gen: u32,
    used: usize,
    arena: Vec<AvoidNode>,
}

impl XorBucketTable {
    fn new(cap: usize) -> Self {
        let cap = cap.next_power_of_two().max(1024);
        let mut arena = Vec::with_capacity(cap);
        arena.push(AvoidNode { t: [0, 0, 0], w: 0, children: [0, 0, 0] }); // dummy 0
        Self {
            keys: vec![0; cap],
            roots: vec![0; cap],
            gens: vec![0; cap],
            mask: cap - 1,
            cur_gen: 1,
            used: 0,
            arena,
        }
    }

    fn reset(&mut self, expected_items: usize) {
        let need = (expected_items * 2 + 16).next_power_of_two();
        if need > self.keys.len() {
            self.keys.resize(need, 0);
            self.roots.resize(need, 0);
            self.gens.resize(need, 0);
            self.mask = need - 1;
            self.cur_gen = 1;
            for g in &mut self.gens { *g = 0; }
        } else {
            self.cur_gen = self.cur_gen.wrapping_add(1);
            if self.cur_gen == 0 {
                for g in &mut self.gens { *g = 0; }
                self.cur_gen = 1;
            }
        }
        self.used = 0;
        self.arena.truncate(1);
    }

    #[inline(always)]
    fn find_root(&self, key: u64) -> u32 {
        let g = self.cur_gen;
        let mask = self.mask;
        let mut idx = hash_u64(key) & mask;
        loop {
            if self.gens[idx] != g { return 0; }
            if self.keys[idx] == key { return self.roots[idx]; }
            idx = (idx + 1) & mask;
        }
    }

    #[inline(always)]
    fn get_or_create_slot(&mut self, key: u64) -> usize {
        if self.used * 2 + 8 >= self.keys.len() {
            self.grow();
        }
        let g = self.cur_gen;
        let mask = self.mask;
        let mut idx = hash_u64(key) & mask;
        loop {
            if self.gens[idx] != g {
                self.gens[idx] = g;
                self.keys[idx] = key;
                self.roots[idx] = 0;
                self.used += 1;
                return idx;
            }
            if self.keys[idx] == key { return idx; }
            idx = (idx + 1) & mask;
        }
    }

    fn grow(&mut self) {
        let old_cap = self.keys.len();
        let new_cap = old_cap * 2;
        let new_mask = new_cap - 1;
        let mut new_keys = vec![0u64; new_cap];
        let mut new_roots = vec![0u32; new_cap];
        let mut new_gens = vec![0u32; new_cap];
        let g = self.cur_gen;
        for i in 0..old_cap {
            if self.gens[i] == g {
                let k = self.keys[i];
                let mut idx = hash_u64(k) & new_mask;
                while new_gens[idx] == g { idx = (idx + 1) & new_mask; }
                new_gens[idx] = g;
                new_keys[idx] = k;
                new_roots[idx] = self.roots[i];
            }
        }
        self.keys = new_keys;
        self.roots = new_roots;
        self.gens = new_gens;
        self.mask = new_mask;
    }
}

#[derive(Clone, Debug)]
struct Rm24Move {
    delta: i32,
    cosets: [u64; 6], // 6 distinct coset reps in F_2^n / U with XOR sum = 0
    is_4cube: bool,   // true if an empty-coset collapse triggered a dominating 4-cube (cosets[0..4])
    phase1_triples: usize,
    phase2_probes: usize,
}

struct Rm24Scratch {
    counter: CosetCounter,
    buckets_by_w: [Vec<u64>; 8],       // w in -4..=3 -> idx (w + 4)
    sorted_c: Vec<u64>,
    sorted_w: Vec<i8>,
    phase1_by_w: [Vec<[u16; 3]>; 13],  // triple weight in -12..=0 -> idx (w + 12)
    xor_table: XorBucketTable,
}

impl Rm24Scratch {
    fn new() -> Self {
        Self {
            counter: CosetCounter::new(512),
            buckets_by_w: Default::default(),
            sorted_c: Vec::with_capacity(512),
            sorted_w: Vec::with_capacity(512),
            phase1_by_w: Default::default(),
            xor_table: XorBucketTable::new(4096),
        }
    }
}

/// Apply a valid 6-coset Weight-23/24 codeword (or 4-coset 4-cube) lifted by U = Basis2 to `cols`.
fn apply_2d_codeword(cols: &[u64], basis: &Basis2, cosets: &[u64]) -> Vec<u64> {
    let u0 = 0u64;
    let u1 = basis.b[0];
    let u2 = basis.b[1];
    let u3 = basis.b[0] ^ basis.b[1];
    let mut out = Vec::with_capacity(cols.len() + cosets.len() * 4);
    out.extend_from_slice(cols);
    for &c in cosets {
        for &u in &[u0, u1, u2, u3] {
            let pt = c ^ u;
            if pt != 0 { out.push(pt); }
        }
    }
    simplify_cols(&mut out);
    out
}

/// Pick an empty coset e in V \ (A union forbidden) for Case (0,2)/(1,1)/(0,3) completion.
/// Given delta = e1 ^ e2 != 0, finds e1, e2 not in active or forbidden with e1 ^ e2 = diff.
fn find_empty_pair(
    n: usize,
    basis: &Basis2,
    diff: u64,
    counter: &CosetCounter,
    forbidden: &[u64],
) -> Option<(u64, u64)> {
    // Any vector with pivot bits p0, p1 cleared is a valid canonical coset representative in V.
    let mut seed = 1u64;
    for _ in 0..4096 {
        let mut e1 = proj2(seed, basis);
        // Ensure e1 < 2^n
        e1 &= (1u64 << n) - 1;
        let e2 = e1 ^ diff;
        if e1 != 0 && e2 != 0 && e1 != e2
            && counter.get(e1) == 0 && counter.get(e2) == 0
            && !forbidden.contains(&e1) && !forbidden.contains(&e2)
        {
            return Some((e1, e2));
        }
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    }
    None
}

/// EXACT 2D Coset-Quotient Weight-23/24 Search for all moves with delta <= tau (tau in {-1, 0}).
/// Simultaneously checks:
///   1. Theorem 3a: Exact O(m) Empty-Coset Collapse (Cases (0,1), (0,2), (1,1), (0,3), (1,2)).
///   2. Theorem 3c: Exact Case (0,0) Balanced-Split MITM with O(1) Depth-3 Avoidance-Tree Buckets.
fn search_2d_rm24_exact(
    n: usize,
    cols: &[u64],
    basis: &Basis2,
    tau: i32,
    scratch: &mut Rm24Scratch,
) -> Option<Rm24Move> {
    assert!(tau == -1 || tau == 0);
    scratch.counter.ensure_capacity(cols.len() + 2);
    scratch.counter.clear();
    for &v in cols {
        scratch.counter.inc(proj2(v, basis));
    }

    // 1. O(m) bucket-sort active cosets by exact weight w in -4..=3
    for b in &mut scratch.buckets_by_w { b.clear(); }
    let mut saw_zero = false;
    for &slot in &scratch.counter.touched {
        let key = scratch.counter.keys[slot];
        let occ = scratch.counter.counts[slot] as i8;
        if key == 0 { saw_zero = true; }
        let w = if key == 0 { 3 - 2 * occ } else { 4 - 2 * occ };
        scratch.buckets_by_w[(w + 4) as usize].push(key);
    }
    if !saw_zero {
        scratch.buckets_by_w[(3 + 4) as usize].push(0u64);
    }

    scratch.sorted_c.clear();
    scratch.sorted_w.clear();
    for wi in 0..8 {
        let w = (wi as i8) - 4;
        for &c in &scratch.buckets_by_w[wi] {
            scratch.sorted_c.push(c);
            scratch.sorted_w.push(w);
        }
    }

    let k = scratch.sorted_c.len();
    if k < 3 { return None; } // Since 0 in A has w(0) >= -3, k <= 2 has delta >= -3 - 4 + 8 = +1 > 0 for all RM16/RM24!

    let sc = &scratch.sorted_c;
    let sw = &scratch.sorted_w;

    let mut best_delta = tau + 1;
    let mut best_cosets = [0u64; 6];
    let mut best_is_4cube = false;

    // 2. Theorem 3(1): Exact Expected-O(m) Dominance Reduction for Joint RM16/RM24 Search!
    if k >= 5 {
        let w5 = sw[0] as i32 + sw[1] as i32 + sw[2] as i32 + sw[3] as i32 + sw[4] as i32;
        if w5 + 4 <= tau {
            let x5 = sc[0] ^ sc[1] ^ sc[2] ^ sc[3] ^ sc[4];
            let mut hit_idx = None;
            for i in 0..5 {
                if x5 == sc[i] { hit_idx = Some(i); break; }
            }
            if let Some(skip) = hit_idx {
                // Case A: 4-subset forms an RM16 4-cube dominating ALL empty-coset RM24 moves
                let d4 = w5 - sw[skip] as i32;
                if d4 < best_delta {
                    let mut c4 = [0u64; 6];
                    let mut p = 0;
                    for i in 0..5 {
                        if i != skip { c4[p] = sc[i]; p += 1; }
                    }
                    best_delta = d4;
                    best_cosets = c4;
                    best_is_4cube = true;
                }
            } else {
                // Case B: RM24 completion (Case (0,1) if x5 empty, or strictly cheaper Case (0,0) if x5 active)
                let occ_x5 = scratch.counter.get(x5) as i32;
                let wx5 = if x5 == 0 { 3 - 2 * occ_x5 } else { 4 - 2 * occ_x5 };
                let d = w5 + wx5;
                if d < best_delta {
                    best_delta = d;
                    best_cosets = [sc[0], sc[1], sc[2], sc[3], sc[4], x5];
                    best_is_4cube = false;
                }
            }
        }
    } else {
        // Explicit O(1) handling of small-k boundary (k in {3, 4}):
        // Check all C(k, 3) <= 4 active triples + 4th completion coset e (catches e.g. k=3 RM16 delta=-7!)
        for a in 0..k {
            for b in (a + 1)..k {
                for c in (b + 1)..k {
                    let e = sc[a] ^ sc[b] ^ sc[c];
                    if e != sc[a] && e != sc[b] && e != sc[c] {
                        let occ_e = scratch.counter.get(e) as i32;
                        let we = if e == 0 { 3 - 2 * occ_e } else { 4 - 2 * occ_e };
                        let d4 = sw[a] as i32 + sw[b] as i32 + sw[c] as i32 + we;
                        if d4 < best_delta {
                            best_delta = d4;
                            best_cosets = [sc[a], sc[b], sc[c], e, 0, 0];
                            best_is_4cube = true;
                        }
                    }
                }
            }
        }
        // For k == 4, also check 4-active + 2-empty Case (0,2) RM24 move when x4 != 0
        if k == 4 {
            let w4 = sw[0] as i32 + sw[1] as i32 + sw[2] as i32 + sw[3] as i32;
            let x4 = sc[0] ^ sc[1] ^ sc[2] ^ sc[3];
            if x4 != 0 && w4 + 8 < best_delta {
                if let Some((e1, e2)) = find_empty_pair(n, basis, x4, &scratch.counter, &sc[..4]) {
                    best_delta = w4 + 8;
                    best_cosets = [sc[0], sc[1], sc[2], sc[3], e1, e2];
                    best_is_4cube = false;
                }
            }
        }
    }

    if k < 6 {
        return if best_delta <= tau {
            Some(Rm24Move {
                delta: best_delta,
                cosets: best_cosets,
                is_4cube: best_is_4cube,
                phase1_triples: 0,
                phase2_probes: 0,
            })
        } else {
            None
        };
    }

    // 3. Theorem 3c: Exact Case (0,0) Balanced-Split MITM + Depth-3 Avoidance-Tree Buckets!
    let m_half: i32 = if tau < 0 { -1 } else { 0 };
    let w_max_probe: i32 = if tau < 0 { 1 } else { 2 };

    // Quick feasibility check: can ANY 6-subset of active cosets beat best_delta - 1?
    let min6 = sw[0] as i32 + sw[1] as i32 + sw[2] as i32 + sw[3] as i32 + sw[4] as i32 + sw[5] as i32;
    if min6 >= best_delta {
        return if best_delta <= tau {
            Some(Rm24Move {
                delta: best_delta,
                cosets: best_cosets,
                is_4cube: best_is_4cube,
                phase1_triples: 0,
                phase2_probes: 0,
            })
        } else {
            None
        };
    }

    // Phase 1: Enumerate ALL triples A with w(A) <= m_half using sorted early breaks!
    for b in &mut scratch.phase1_by_w { b.clear(); }
    let mut phase1_count = 0usize;
    let mut min_p1_w = 100i32;

    for i in 0..(k - 2) {
        let wi = sw[i] as i32;
        if wi + sw[i + 1] as i32 + sw[i + 2] as i32 > m_half { break; }
        for j in (i + 1)..(k - 1) {
            let wij = wi + sw[j] as i32;
            if wij + sw[j + 1] as i32 > m_half { break; }
            for l in (j + 1)..k {
                let w = wij + sw[l] as i32;
                if w > m_half { break; }
                scratch.phase1_by_w[(w + 12) as usize].push([i as u16, j as u16, l as u16]);
                phase1_count += 1;
                if w < min_p1_w { min_p1_w = w; }
            }
        }
    }

    if phase1_count == 0 {
        return if best_delta <= tau {
            Some(Rm24Move {
                delta: best_delta,
                cosets: best_cosets,
                is_4cube: best_is_4cube,
                phase1_triples: 0,
                phase2_probes: 0,
            })
        } else {
            None
        };
    }

    // Insert Phase-1 triples in EXACT non-decreasing weight order into Depth-3 Avoidance Trees!
    scratch.xor_table.reset(phase1_count);
    for wi in 0..=((m_half + 12) as usize) {
        let w = (wi as i32) - 12;
        if min_p1_w + w >= best_delta && w > m_half { break; }
        for idx_in_bucket in 0..scratch.phase1_by_w[wi].len() {
            let t = scratch.phase1_by_w[wi][idx_in_bucket];
            let s = sc[t[0] as usize] ^ sc[t[1] as usize] ^ sc[t[2] as usize];
            let slot = scratch.xor_table.get_or_create_slot(s);
            let root = scratch.xor_table.roots[slot];
            if root != 0 {
                if let Some((r, rw)) = query_avoid(&scratch.xor_table.arena, root, t) {
                    let tot = (rw as i32) + w;
                    if tot < best_delta {
                        best_delta = tot;
                        best_cosets = [
                            sc[r[0] as usize], sc[r[1] as usize], sc[r[2] as usize],
                            sc[t[0] as usize], sc[t[1] as usize], sc[t[2] as usize],
                        ];
                        best_is_4cube = false;
                    }
                }
            }
            let mut r_mut = scratch.xor_table.roots[slot];
            insert_avoid(&mut scratch.xor_table.arena, &mut r_mut, t, w as i8, 0);
            scratch.xor_table.roots[slot] = r_mut;
        }
    }

    // Phase 2: Streaming Probe ONLY (zero memory, zero insertions!) for w(B) in (m_half ..= w_hi]
    let mut phase2_probes = 0usize;
    let mut w_hi = w_max_probe.min(best_delta - 1 - min_p1_w);
    if w_hi > m_half {
        'outer: for i in 0..(k - 2) {
            let wi = sw[i] as i32;
            if wi + sw[i + 1] as i32 + sw[i + 2] as i32 > w_hi { break; }
            for j in (i + 1)..(k - 1) {
                let wij = wi + sw[j] as i32;
                if wij + sw[j + 1] as i32 > w_hi { break; }
                let ci_cj = sc[i] ^ sc[j];
                for l in (j + 1)..k {
                    let w = wij + sw[l] as i32;
                    if w > w_hi { break; }
                    if w <= m_half { continue; }
                    phase2_probes += 1;
                    let s = ci_cj ^ sc[l];
                    let root = scratch.xor_table.find_root(s);
                    if root != 0 {
                        let q = [i as u16, j as u16, l as u16];
                        if let Some((r, rw)) = query_avoid(&scratch.xor_table.arena, root, q) {
                            let tot = (rw as i32) + w;
                            if tot < best_delta {
                                best_delta = tot;
                                best_cosets = [
                                    sc[r[0] as usize], sc[r[1] as usize], sc[r[2] as usize],
                                    sc[i], sc[j], sc[l],
                                ];
                                best_is_4cube = false;
                                w_hi = w_max_probe.min(best_delta - 1 - min_p1_w);
                                if w_hi <= m_half { break 'outer; }
                            }
                        }
                    }
                }
            }
        }
    }

    if best_delta <= tau {
        Some(Rm24Move {
            delta: best_delta,
            cosets: best_cosets,
            is_4cube: best_is_4cube,
            phase1_triples: phase1_count,
            phase2_probes,
        })
    } else {
        None
    }
}

/// Exhaustive oracle returning SEPARATE optima across ALL empty-coset completions:
///   (best_all_active_rm24, best_any_empty_rm24, best_rm16_4cube)
/// Covers:
///   - RM16: 4-active and 3-active+1-empty (and 2-active+2-empty when w_a + w_b + 8 <= tau)
///   - RM24 empty-coset: Case (0,1) 5-active+1-empty, Case (0,2) 4-active+2-empty, Case (0,3) 3-active+3-empty
///   - RM24 all-active: Case (0,0) 6-active
fn oracle_2d_separate(n: usize, cols: &[u64], basis: &Basis2, tau: i32) -> (Option<i32>, Option<i32>, Option<i32>) {
    let mut occ_map: HashMap<u64, i32> = HashMap::new();
    for &v in cols { *occ_map.entry(proj2(v, basis)).or_insert(0) += 1; }
    occ_map.entry(0).or_insert(0);
    let mut act: Vec<(u64, i32)> = occ_map
        .into_iter()
        .map(|(c, o)| (c, if c == 0 { 3 - 2 * o } else { 4 - 2 * o }))
        .collect();
    act.sort_by_key(|&(_, w)| w);
    let k = act.len();
    let act_set: HashSet<u64> = act.iter().map(|&(c, _)| c).collect();
    let total_v = 1usize << (n - 2);

    let mut best_rm16 = tau + 1;
    let mut best_empty_rm24 = tau + 1;
    let mut best_case00 = tau + 1;

    // RM16: 4-active and 3-active + 1-empty
    for a in 0..k {
        for b in (a + 1)..k {
            for c in (b + 1)..k {
                let x3 = act[a].0 ^ act[b].0 ^ act[c].0;
                if !act_set.contains(&x3) {
                    let w = act[a].1 + act[b].1 + act[c].1 + 4;
                    if w < best_rm16 { best_rm16 = w; }
                }
                for d in (c + 1)..k {
                    if (x3 ^ act[d].0) == 0 {
                        let w = act[a].1 + act[b].1 + act[c].1 + act[d].1;
                        if w < best_rm16 { best_rm16 = w; }
                    }
                }
            }
        }
    }
    // RM16: 2-active + 2-empty (only possible with delta <= 0 if w_a = w_b = -4 and an empty pair with XOR = a^b exists)
    if total_v > k + 1 {
        for a in 0..k {
            for b in (a + 1)..k {
                let w = act[a].1 + act[b].1 + 8;
                if w < best_rm16 && total_v >= 2 * k + 2 {
                    best_rm16 = w;
                }
            }
        }
    }
    // RM24 Case (0,3): 3-active + 3-empty (only possible with delta <= 0 if w_a=w_b=w_c=-4, total 0)
    for a in 0..k {
        for b in (a + 1)..k {
            for c in (b + 1)..k {
                let w = act[a].1 + act[b].1 + act[c].1 + 12;
                if w < best_empty_rm24 && total_v >= k + 3 {
                    best_empty_rm24 = w;
                }
            }
        }
    }
    // RM24 Case (0,2): 4-active + 2-empty (when x4 != 0 and an empty pair with XOR = x4 exists)
    for a in 0..k {
        for b in (a + 1)..k {
            for c in (b + 1)..k {
                for d in (c + 1)..k {
                    let x4 = act[a].0 ^ act[b].0 ^ act[c].0 ^ act[d].0;
                    let w = act[a].1 + act[b].1 + act[c].1 + act[d].1 + 8;
                    if x4 != 0 && w < best_empty_rm24 && total_v > 2 * k {
                        best_empty_rm24 = w;
                    }
                }
            }
        }
    }
    // RM24 Case (0,1): 5-active + 1-empty
    for a in 0..k {
        for b in (a + 1)..k {
            for c in (b + 1)..k {
                for d in (c + 1)..k {
                    for e in (d + 1)..k {
                        let x = act[a].0 ^ act[b].0 ^ act[c].0 ^ act[d].0 ^ act[e].0;
                        if !act_set.contains(&x) {
                            let w = act[a].1 + act[b].1 + act[c].1 + act[d].1 + act[e].1 + 4;
                            if w < best_empty_rm24 { best_empty_rm24 = w; }
                        }
                    }
                }
            }
        }
    }
    // RM24 Case (0,0): 6-active
    for a in 0..k {
        for b in (a + 1)..k {
            for c in (b + 1)..k {
                for d in (c + 1)..k {
                    let x4 = act[a].0 ^ act[b].0 ^ act[c].0 ^ act[d].0;
                    let w4 = act[a].1 + act[b].1 + act[c].1 + act[d].1;
                    if w4 + 2 * act[d].1 > best_case00 { continue; }
                    for e in (d + 1)..k {
                        let x5 = x4 ^ act[e].0;
                        let w5 = w4 + act[e].1;
                        for f in (e + 1)..k {
                            if (x5 ^ act[f].0) == 0 {
                                let w = w5 + act[f].1;
                                if w < best_case00 { best_case00 = w; }
                            }
                        }
                    }
                }
            }
        }
    }
    (
        if best_case00 <= tau { Some(best_case00) } else { None },
        if best_empty_rm24 <= tau { Some(best_empty_rm24) } else { None },
        if best_rm16 <= tau { Some(best_rm16) } else { None },
    )
}

// ============================================================================
// Verification & Benchmark Suite
// ============================================================================

fn run_exactness_tests() {
    println!("=== [TEST 1] 3-Way Separate Exhaustive Oracle & FullSignature Verification ===");
    let mut rng = Rng::new(20261213);
    let mut scratch = Rm24Scratch::new();
    let mut tested = 0usize;
    let mut checks_total = 0usize;
    let mut rm24_feasible = 0usize;
    let mut exact_all_active_matches = 0usize;
    let mut top5_rm16_dom_checks = 0usize;
    let mut verified_rm24_flips = 0usize;

    for trial in 0..200 {
        let n = 8 + (trial % 5);
        let mask = (1u64 << n) - 1;
        let u1 = (rng.next_u64() & mask).max(1);
        let mut u2 = (rng.next_u64() & mask).max(1);
        while u2 == u1 { u2 = (rng.next_u64() & mask).max(1); }
        let basis = match rref_2d(u1, u2) { Some(b) => b, None => continue };

        let mut cols = Vec::new();
        let num_cosets = 6 + rng.usize(9);
        let mut coset_reps = Vec::new();
        for _ in 0..num_cosets {
            coset_reps.push(proj2(rng.next_u64() & mask, &basis));
        }
        if trial % 2 == 0 && coset_reps.len() >= 6 {
            coset_reps[5] = coset_reps[0] ^ coset_reps[1] ^ coset_reps[2] ^ coset_reps[3] ^ coset_reps[4];
        }
        let us = [0u64, basis.b[0], basis.b[1], basis.b[0] ^ basis.b[1]];
        for &c in &coset_reps {
            let occ = 1 + rng.usize(4);
            for j in 0..occ {
                let pt = c ^ us[j];
                if pt != 0 { cols.push(pt); }
            }
        }
        simplify_cols(&mut cols);
        if cols.len() < 8 { continue; }
        let sig_orig = compute_full_signature(n, &cols);

        for &tau in &[-1, 0] {
            checks_total += 1;
            let fast = search_2d_rm24_exact(n, &cols, &basis, tau, &mut scratch);
            let (opt_00, opt_empty, _opt_16) = oracle_2d_separate(n, &cols, &basis, tau);
            let opt_rm24 = match (opt_00, opt_empty) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (Some(a), None) => Some(a),
                (None, Some(b)) => Some(b),
                (None, None) => None,
            };

            // (A) Verify exact delta & FullSignature on every returned move
            if let Some(ref mv) = fast {
                let applied = if mv.is_4cube {
                    apply_2d_codeword(&cols, &basis, &mv.cosets[..4])
                } else {
                    apply_2d_codeword(&cols, &basis, &mv.cosets[..6])
                };
                assert_eq!(applied.len() as i32 - cols.len() as i32, mv.delta);
                assert_eq!(compute_full_signature(n, &applied), sig_orig);
                if !mv.is_4cube { verified_rm24_flips += 1; }
            }

            // (B) Check 1: Theorem 3(3) Thresholded Return Guarantee:
            //     Whenever min_{RM24} <= tau, fast MUST return a valid move with fast.delta <= opt_rm24!
            if let Some(best24) = opt_rm24 {
                rm24_feasible += 1;
                let mv = fast.as_ref().expect("Thresholded guarantee violated: missed feasible RM24!");
                assert!(mv.delta <= best24, "Thresholded guarantee violated: {} > {}", mv.delta, best24);
            }

            // (C) Check 2: Pure all-active Case (0,0) exact optimality (when no RM16/empty beats Case00)
            if let Some(b00) = opt_00 {
                let mv = fast.as_ref().unwrap();
                if !mv.is_4cube && opt_empty.map_or(true, |be| b00 <= be) {
                    assert_eq!(mv.delta, b00, "Case (0,0) exact optimum mismatch!");
                    exact_all_active_matches += 1;
                }
            }

            // (D) Check 3: Top-5 RM16 Dominance Check (whenever fast returns an RM16 move, delta <= opt_empty)
            if let Some(ref mv) = fast {
                if mv.is_4cube {
                    if let Some(be) = opt_empty {
                        assert!(mv.delta <= be, "Top-5 RM16 dominance violated: {} > {}", mv.delta, be);
                    }
                    top5_rm16_dom_checks += 1;
                }
            }
        }
        tested += 1;
    }
    println!(
        "  PASSED {} trials ({} tau-checks): Thresholded Guarantee {}/{} (100%), Exact Case(0,0) Matches {}, Top-5 RM16 Dom {}, FullSig RM24 flips {}!",
        tested, checks_total, rm24_feasible, rm24_feasible, exact_all_active_matches, top5_rm16_dom_checks, verified_rm24_flips
    );

    // Explicit regression test 1: Referee's double-negative n=7, m=22 counterexample!
    // V = F_2^5 (bits 0..4), U = <e_5, e_6>. Cosets {1,2,3,4,8,12} have occ=3 (w=-2), coset 16 has occ=4 (w=-4), coset 0 has occ=0 (w=+3).
    // Every active triple has w in {-8,-6,-3,-1} (zero triples in {0,1}); Top-5 gives -8; true global RM24 optimum is -12 on {1,2,3,4,8,12}!
    {
        let n = 7usize;
        let b2 = rref_2d(1u64 << 5, 1u64 << 6).unwrap();
        let us = [0u64, b2.b[0], b2.b[1], b2.b[0] ^ b2.b[1]];
        let mut cols = Vec::new();
        for &c in &[1u64, 2, 3, 4, 8, 12] {
            for &u in &us[..3] { cols.push(c ^ u); } // occ = 3, w = -2
        }
        for &u in &us { cols.push(16u64 ^ u); } // occ = 4, w = -4
        simplify_cols(&mut cols);
        assert_eq!(cols.len(), 22);
        let sig0 = compute_full_signature(n, &cols);
        for &tau in &[-1, 0] {
            let mv = search_2d_rm24_exact(n, &cols, &b2, tau, &mut scratch)
                .expect("Must find double-negative RM24 optimum delta=-12!");
            assert!(!mv.is_4cube && mv.delta == -12, "Expected RM24 delta=-12, got {:?}", mv);
            assert_eq!(mv.phase2_probes, 0, "Expected 0 Phase-2 probes (all active triples have w <= -1)");
            let applied = apply_2d_codeword(&cols, &b2, &mv.cosets[..6]);
            assert_eq!(applied.len() as i32 - cols.len() as i32, -12);
            assert_eq!(compute_full_signature(n, &applied), sig0);
        }
        println!("  PASSED n=7, m=22 double-negative regression: returned RM24 delta=-12 (vs Top-5 -8, 0 Phase-2 probes, FullSignature exact)!");
    }

    // Explicit regression test 2: k = 3 joint-RM16 boundary S = {0, a, b, a^b} with delta = -7 (also dominates 2-active+2-empty neutral RM16)
    {
        let n = 6usize;
        let b2 = rref_2d(1u64 << 0, 1u64 << 1).unwrap();
        let a = 1u64 << 2;
        let b = 1u64 << 3;
        let us = [0u64, b2.b[0], b2.b[1], b2.b[0] ^ b2.b[1]];
        let mut cols = Vec::new();
        for &u in &us[1..] { cols.push(u); } // coset 0: 3 points (w = -3)
        for &u in &us { cols.push(a ^ u); }  // coset a: 4 points (w = -4)
        for &u in &us { cols.push(b ^ u); }  // coset b: 4 points (w = -4)
        simplify_cols(&mut cols);
        let sig0 = compute_full_signature(n, &cols);
        let mv = search_2d_rm24_exact(n, &cols, &b2, -1, &mut scratch).expect("Must find k=3 RM16 move!");
        assert!(mv.is_4cube && mv.delta == -7, "Expected RM16 delta=-7, got {:?}", mv);
        let applied = apply_2d_codeword(&cols, &b2, &mv.cosets[..4]);
        assert_eq!(applied.len() as i32 - cols.len() as i32, -7);
        assert_eq!(compute_full_signature(n, &applied), sig0);
        println!("  PASSED k=3 joint-RM16 boundary test: S={{0, a, b, a^b}} -> delta=-7 (FullSignature exact)!");
    }

    // Explicit regression test 3: k = 4 with three w=-4 cosets (0 empty, w(0)=+3) -> 3-active+3-empty neutral RM24 (0) dominated!
    {
        let n = 6usize;
        let b2 = rref_2d(1u64 << 0, 1u64 << 1).unwrap();
        let us = [0u64, b2.b[0], b2.b[1], b2.b[0] ^ b2.b[1]];
        // Case (a): {0, a, b, c} linearly independent (x4 != 0) -> RM16 {a,b,c,a^b^c} gives -8, Case(0,2) gives -1
        let mut cols = Vec::new();
        for &c in &[1u64 << 2, 1u64 << 3, 1u64 << 4] {
            for &u in &us { cols.push(c ^ u); } // three w=-4 cosets; coset 0 empty (w=+3)
        }
        simplify_cols(&mut cols);
        let mv = search_2d_rm24_exact(n, &cols, &b2, 0, &mut scratch).expect("Must dominate neutral 3-active+3-empty RM24!");
        assert!(mv.delta <= -1, "Expected strictly improving dominance <= -1, got {:?}", mv);
        println!("  PASSED k=4 neutral 3-active+3-empty RM24 dominance test: returned delta={} (dominates 0)!", mv.delta);
    }
}

fn run_3d_om_benchmark() {
    println!("\n=== [TEST 2] Priority 2 Micro-Benchmark: Expected-O(m) Hash+Scan vs O(m log m) Sort ===");
    let mut rng = Rng::new(42);
    let mut counter = CosetCounter::new(1024);
    println!("  {:>6} | {:>12} | {:>12} | {:>8} | {:>10}", "m", "O(m log m)ns", "O(m) ns", "Speedup", "ExactMatch");
    println!("  -------+--------------+--------------+----------+-----------");
    for &m in &[39usize, 59, 77, 119, 167, 250, 350] {
        let n = 20;
        let mask = (1u64 << n) - 1;
        let mut cols: Vec<u64> = (0..m).map(|_| (rng.next_u64() & mask).max(1)).collect();
        simplify_cols(&mut cols);
        let iters = 20_000usize;
        let mut subspaces = Vec::with_capacity(512);
        while subspaces.len() < 512 {
            let w0 = (rng.next_u64() & mask).max(1);
            let w1 = (rng.next_u64() & mask).max(1);
            let w2 = (rng.next_u64() & mask).max(1);
            if let Some(b) = rref_3d(w0, w1, w2) {
                subspaces.push(([w0, w1, w2], b));
            }
        }

        // Verify 100% exact equivalence on all 512 subspaces
        let mut exact_ok = true;
        for &(w, ref b) in &subspaces {
            let d_sort = project_3d_sort_baseline(&cols, w, true);
            let (d_om, _, _, _) = project_3d_om(&cols, b, true, &mut counter);
            if d_sort != d_om { exact_ok = false; }
        }

        let t0 = Instant::now();
        let mut acc1 = 0i64;
        for it in 0..iters {
            let (w, _) = subspaces[it & 511];
            acc1 += project_3d_sort_baseline(&cols, w, true) as i64;
        }
        let ns_sort = t0.elapsed().as_nanos() as f64 / iters as f64;

        let t1 = Instant::now();
        let mut acc2 = 0i64;
        for it in 0..iters {
            let (_, ref b) = subspaces[it & 511];
            let (d, _, _, _) = project_3d_om(&cols, b, true, &mut counter);
            acc2 += d as i64;
        }
        let ns_om = t1.elapsed().as_nanos() as f64 / iters as f64;
        assert_eq!(acc1, acc2);

        println!(
            "  {:>6} | {:>12.1} | {:>12.1} | {:>7.2}x | {:>10}",
            cols.len(), ns_sort, ns_om, ns_sort / ns_om, exact_ok
        );
    }
}

/// Extract top high-frequency differences {p_i ^ p_j} for data-driven 2D subspace U = <u, v> sampling!
fn top_differences(cols: &[u64], cap: usize) -> Vec<(u64, u32)> {
    let mut freq: HashMap<u64, u32> = HashMap::with_capacity(cols.len() * 4);
    let m = cols.len();
    for i in 0..m {
        for j in (i + 1)..m {
            *freq.entry(cols[i] ^ cols[j]).or_insert(0) += 1;
        }
    }
    let mut v: Vec<(u64, u32)> = freq.into_iter().filter(|&(_, c)| c >= 2).collect();
    v.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    v.truncate(cap);
    v
}

fn probe_real_circuits() {
    println!("\n=== [TEST 3] Exact 2D Weight-23/24 Complexity & Escape Probe on Real SOTA Stuck Circuits ===");
    let files = [
        ("gf2^4 (T=39)", "data/schoolbook_stuck/dual_gf24_mult_T39.txt"),
        ("gf2^5 (T=59)", "data/schoolbook_stuck/deep_gf25_mult_T59.txt"),
        ("gf2^6 (T=77)", "data/schoolbook_stuck/dualv2_gf26_mult_T77.txt"),
        ("gf2^7 (T=119)", "data/schoolbook_stuck/v5_gf27_mult_T119.txt"),
        ("gf2^8 (T=167)", "data/schoolbook_stuck/deep_gf28_mult_T167.txt"),
        ("gf2^9 (T=183)", "data/schoolbook_stuck/v5_gf29_mult_T183.txt"),
        ("matmul_3x3 (T=99)", "data/schoolbook_stuck/deep_matmul_3x3_T99.txt"),
    ];

    let mut scratch = Rm24Scratch::new();
    let mut counter3 = CosetCounter::new(1024);

    for (label, path) in &files {
        let (n, cols) = match load_parity_file(path) {
            Some(x) => x,
            None => { println!("  [SKIP] {}", path); continue; }
        };
        let m = cols.len();
        let diffs = top_differences(&cols, 80);
        // Build data-driven 2D subspaces U = <u, v> from top difference pairs
        let mut seen_u: HashSet<(u64, u64)> = HashSet::new();
        let mut bases2: Vec<Basis2> = Vec::new();
        for i in 0..diffs.len() {
            for j in (i + 1)..diffs.len() {
                if let Some(b) = rref_2d(diffs[i].0, diffs[j].0) {
                    let key = if b.b[0] < b.b[1] { (b.b[0], b.b[1]) } else { (b.b[1], b.b[0]) };
                    if seen_u.insert(key) {
                        bases2.push(b);
                        if bases2.len() >= 1500 { break; }
                    }
                }
            }
            if bases2.len() >= 1500 { break; }
        }

        // Also check 3D subspaces from top diffs for comparison (are any 3D 4-cubes improving?)
        let mut improv_3d = 0usize;
        let mut neutral_3d = 0usize;
        let top3 = diffs.len().min(30);
        for i in 0..top3 {
            for j in (i + 1)..top3 {
                for l in (j + 1)..top3 {
                    if let Some(b3) = rref_3d(diffs[i].0, diffs[j].0, diffs[l].0) {
                        let (d4, _, _, _) = project_3d_om(&cols, &b3, true, &mut counter3);
                        if d4 < 0 { improv_3d += 1; }
                        else if d4 == 0 { neutral_3d += 1; }
                    }
                }
            }
        }

        // Run Exact 2D Weight-23/24 Search for tau = -1 (strictly improving) and tau = 0 (neutral+improving)
        let t0 = Instant::now();
        let mut sum_k = 0usize;
        let mut sum_p1_m1 = 0usize;
        let mut sum_p2_m1 = 0usize;
        let mut sum_naive = 0u64;
        let mut improv_24 = 0usize;
        let mut best_d_24 = 0i32;
        for b2 in &bases2 {
            let mv = search_2d_rm24_exact(n, &cols, b2, -1, &mut scratch);
            let k = scratch.sorted_c.len();
            sum_k += k;
            sum_naive += (k as u64 * k.saturating_sub(1) as u64 * k.saturating_sub(2) as u64) / 6;
            if let Some(ref mv) = mv {
                sum_p1_m1 += mv.phase1_triples;
                sum_p2_m1 += mv.phase2_probes;
                if !mv.is_4cube {
                    improv_24 += 1;
                    if mv.delta < best_d_24 { best_d_24 = mv.delta; }
                }
            } else {
                // count phase1 triples generated during search
                let p1: usize = scratch.phase1_by_w[..=11].iter().map(|v| v.len()).sum();
                sum_p1_m1 += p1;
            }
        }
        let us_per_u_m1 = (t0.elapsed().as_micros() as f64) / (bases2.len().max(1) as f64);

        let t1 = Instant::now();
        let mut neutral_24 = 0usize;
        let mut sample_n = bases2.len().min(300);
        for b2 in &bases2[..sample_n] {
            if let Some(mv) = search_2d_rm24_exact(n, &cols, b2, 0, &mut scratch) {
                if !mv.is_4cube && mv.delta == 0 { neutral_24 += 1; }
            }
        }
        let us_per_u_0 = (t1.elapsed().as_micros() as f64) / (sample_n.max(1) as f64);

        let avg_k = sum_k as f64 / bases2.len().max(1) as f64;
        let avg_naive = sum_naive as f64 / bases2.len().max(1) as f64;
        let avg_p1 = sum_p1_m1 as f64 / bases2.len().max(1) as f64;
        println!(
            "  {:<18} | n={:>2} m={:>3} | 3D(imp={},neu={}) | U={:>4} avg_k={:>5.1} | naive C(k,3)={:>9.0} vs P1={:>6.1} ({:>6.1}x cut) | tau=-1: {:>5.1}us/U (RM24 imp={}, best={}) | tau=0: {:>6.1}us/U (RM24 neu={}/{})",
            label, n, m, improv_3d, neutral_3d, bases2.len(), avg_k, avg_naive, avg_p1,
            avg_naive / avg_p1.max(1.0), us_per_u_m1, improv_24, best_d_24, us_per_u_0, neutral_24, sample_n
        );
    }
}

fn main() {
    run_exactness_tests();
    run_3d_om_benchmark();
    probe_real_circuits();
}
