// Priority 3: Controlled Head-to-Head Operator Duel + RM24 Escape Attack
// Compares inside the EXACT SAME Rust engine & Dirty-Pair FastTODD backend (identical seeds & time budgets):
//   Op 1: Anchored-4Cube (tcount-rm-lns style)
//   Op 2: Expected-O(m) 3D Coset-Quotient (WITHOUT punctured zero-coset -1 bonus)
//   Op 3: Expected-O(m) 3D Coset-Quotient (WITH punctured zero-coset -1 bonus)
//   Op 4: Expected-O(m) 3D Coset-Quotient + Exact 2D Weight-23/24 RM Projection
//
// Also runs a targeted 3D-O(m) + 2D-RM24 escape attack on our already-converged SOTA records!

use std::collections::{HashMap, HashSet};
use std::fs::{self, File};
use std::io::Write;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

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
    #[inline]
    fn f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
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

fn add_ccz(cols: &mut Vec<u64>, a: u64, b: u64, c: u64) {
    for &t in &[a, b, c, a ^ b, a ^ c, b ^ c, a ^ b ^ c] {
        if t != 0 { cols.push(t); }
    }
}

fn build_gf2k_mult(k: usize, poly: u64) -> (usize, Vec<u64>) {
    let n = 3 * k;
    let mut cols = Vec::new();
    for i in 0..k {
        for j in 0..k {
            let mut rem = 1u64 << (i + j);
            for deg in (k..=(2 * k)).rev() {
                if ((rem >> deg) & 1) == 1 {
                    rem ^= poly << (deg - k);
                }
            }
            let mut z_mask = 0u64;
            for l in 0..k {
                if ((rem >> l) & 1) == 1 {
                    z_mask |= 1u64 << (2 * k + l);
                }
            }
            add_ccz(&mut cols, 1u64 << i, 1u64 << (k + j), z_mask);
        }
    }
    simplify_cols(&mut cols);
    (n, cols)
}

fn build_random_cubic(n: usize, seed: u64) -> Vec<u64> {
    let mut rng = Rng::new(seed);
    let mut cols = Vec::new();
    for i in 0..n {
        for j in (i + 1)..n {
            for k in (j + 1)..n {
                if (rng.next_u64() & 1) == 1 {
                    add_ccz(&mut cols, 1u64 << i, 1u64 << j, 1u64 << k);
                }
            }
        }
    }
    simplify_cols(&mut cols);
    cols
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
// Dirty-Pair FastTODD Backend (Identical across all 4 operators!)
// ============================================================================

const MAX_WORDS: usize = 6;
type Bits = [u64; MAX_WORDS];

#[inline]
fn bit_test(b: &Bits, idx: usize) -> bool { ((b[idx >> 6] >> (idx & 63)) & 1) == 1 }
#[inline]
fn bit_set(b: &mut Bits, idx: usize) { b[idx >> 6] |= 1u64 << (idx & 63); }
#[inline]
fn bits_xor(dst: &mut Bits, src: &Bits, words: usize) { for w in 0..words { dst[w] ^= src[w]; } }
#[inline]
fn bits_and_nonempty(a: &Bits, b: &Bits, words: usize, out: &mut Bits) -> bool {
    let mut any = 0u64;
    for w in 0..words { let v = a[w] & b[w]; out[w] = v; any |= v; }
    any != 0
}
#[inline]
fn bits_parity(b: &Bits, words: usize) -> u32 {
    let mut c = 0u32;
    for w in 0..words { c ^= b[w].count_ones(); }
    c & 1
}

fn compute_chi_nullspace(n: usize, cols: &[u64], z: u64) -> Vec<Bits> {
    let m = cols.len();
    let words = (m + 63) / 64;
    if words > MAX_WORDS || m == 0 { return Vec::new(); }
    let a = z.trailing_zeros() as usize;

    let mut plane = [[0u64; MAX_WORDS]; 32];
    for r in 0..m {
        let v = cols[r];
        let tv = if ((v >> a) & 1) == 1 { v ^ z } else { v };
        let w = r >> 6;
        let bit = 1u64 << (r & 63);
        let mut x = tv;
        while x != 0 {
            let i = x.trailing_zeros() as usize;
            plane[i][w] |= bit;
            x &= x - 1;
        }
    }

    let mut rows: Vec<Bits> = Vec::with_capacity(n * (n - 1) / 2);
    for i in 0..n {
        if i == a { continue; }
        let mut any = 0u64;
        for w in 0..words { any |= plane[i][w]; }
        if any != 0 { rows.push(plane[i]); }
    }
    for i in 0..n {
        if i == a { continue; }
        let mut any_i = 0u64;
        for w in 0..words { any_i |= plane[i][w]; }
        if any_i == 0 { continue; }
        for j in (i + 1)..n {
            if j == a { continue; }
            let mut rij = [0u64; MAX_WORDS];
            if bits_and_nonempty(&plane[i], &plane[j], words, &mut rij) {
                rows.push(rij);
            }
        }
    }

    let mut piv_col = [0usize; 384];
    let mut is_piv = [false; 384];
    let mut cur_row = 0usize;
    let num_rows = rows.len();

    for col in 0..m {
        let w = col >> 6;
        let mask = 1u64 << (col & 63);
        let mut found = None;
        for r in cur_row..num_rows {
            if (rows[r][w] & mask) != 0 { found = Some(r); break; }
        }
        if let Some(r) = found {
            rows.swap(cur_row, r);
            let prow = rows[cur_row];
            for other in (cur_row + 1)..num_rows {
                if (rows[other][w] & mask) != 0 {
                    bits_xor(&mut rows[other], &prow, words);
                }
            }
            piv_col[cur_row] = col;
            is_piv[col] = true;
            cur_row += 1;
        }
    }

    let nullity = m - cur_row;
    if nullity == 0 { return Vec::new(); }

    let mut basis = Vec::with_capacity(nullity);
    for free_col in 0..m {
        if is_piv[free_col] { continue; }
        let mut vec = [0u64; MAX_WORDS];
        bit_set(&mut vec, free_col);
        for r in (0..cur_row).rev() {
            let mut dot = 0u32;
            for w in 0..words { dot ^= (rows[r][w] & vec[w]).count_ones(); }
            if (dot & 1) == 1 { bit_set(&mut vec, piv_col[r]); }
        }
        basis.push(vec);
    }
    basis
}

fn apply_shift(cols: &[u64], z: u64, y: &Bits) -> Vec<u64> {
    let mut new_cols = Vec::with_capacity(cols.len() + 1);
    let mut parity = 0u32;
    for (r, &v) in cols.iter().enumerate() {
        if bit_test(y, r) {
            parity ^= 1;
            let nv = v ^ z;
            if nv != 0 { new_cols.push(nv); }
        } else {
            new_cols.push(v);
        }
    }
    if parity == 1 { new_cols.push(z); }
    simplify_cols(&mut new_cols);
    new_cols
}

fn try_z_reduce(n: usize, cols: &[u64], z: u64, pq: Option<(usize, usize)>) -> Option<Vec<u64>> {
    let m = cols.len();
    let words = (m + 63) / 64;
    let basis = compute_chi_nullspace(n, cols, z);
    if basis.is_empty() { return None; }
    for y in &basis {
        let res = apply_shift(cols, z, y);
        if res.len() < m { return Some(res); }
    }
    if let Some((p, q)) = pq {
        let mut even_diff: Option<Bits> = None;
        let mut odd_diff: Option<Bits> = None;
        let mut odd_same: Option<Bits> = None;
        for y in &basis {
            let diff = bit_test(y, p) ^ bit_test(y, q);
            let odd = bits_parity(y, words) == 1;
            if diff && !odd { even_diff = Some(*y); break; }
            else if diff && odd { odd_diff = Some(*y); }
            else if !diff && odd { odd_same = Some(*y); }
        }
        let cand = if let Some(y) = even_diff { Some(y) }
            else if let (Some(mut y1), Some(y2)) = (odd_diff, odd_same) { bits_xor(&mut y1, &y2, words); Some(y1) }
            else { odd_diff };
        if let Some(y) = cand {
            let res = apply_shift(cols, z, &y);
            if res.len() < m { return Some(res); }
        }
    }
    None
}

fn todd_descent_dirty(
    n: usize,
    cols: &mut Vec<u64>,
    dirty_vals: &[u64],
    extra_zs: &[u64],
    rng: &mut Rng,
    general_budget: usize,
    deadline: Instant,
) -> usize {
    let mut reductions = 0usize;
    let mut cur_dirty: HashSet<u64> = dirty_vals.iter().copied().collect();

    loop {
        if Instant::now() >= deadline { break; }
        let m = cols.len();
        if (m + 63) / 64 > MAX_WORDS || m < 2 { break; }
        let mut improved = false;
        let mut seen_z: HashSet<u64> = HashSet::with_capacity(512);

        if reductions == 0 {
            for &z in extra_zs {
                if z == 0 || !seen_z.insert(z) { continue; }
                if let Some(res) = try_z_reduce(n, cols, z, None) {
                    let old_set: HashSet<u64> = cols.iter().copied().collect();
                    cur_dirty.clear();
                    for &nv in &res { if !old_set.contains(&nv) { cur_dirty.insert(nv); } }
                    *cols = res;
                    improved = true;
                    reductions += 1;
                    break;
                }
            }
            if improved { continue; }
        }

        let mut dirty_idx: Vec<usize> = Vec::new();
        for (i, &v) in cols.iter().enumerate() {
            if cur_dirty.contains(&v) { dirty_idx.push(i); }
        }
        if !dirty_idx.is_empty() {
            let mut d_pairs: Vec<(usize, usize)> = Vec::with_capacity(dirty_idx.len() * m);
            for &p in &dirty_idx {
                for q in 0..m { if p != q { d_pairs.push((p, q)); } }
            }
            for i in (1..d_pairs.len()).rev() {
                let j = rng.usize(i + 1);
                d_pairs.swap(i, j);
            }
            let cap = d_pairs.len().min(320);
            for &(p, q) in &d_pairs[..cap] {
                if Instant::now() >= deadline { break; }
                let z = cols[p] ^ cols[q];
                if z == 0 || !seen_z.insert(z) { continue; }
                if let Some(res) = try_z_reduce(n, cols, z, Some((p, q))) {
                    let old_set: HashSet<u64> = cols.iter().copied().collect();
                    cur_dirty.clear();
                    for &nv in &res { if !old_set.contains(&nv) { cur_dirty.insert(nv); } }
                    *cols = res;
                    improved = true;
                    reductions += 1;
                    break;
                }
            }
            if improved { continue; }
        }

        let total_pairs = m * (m - 1) / 2;
        let mut pairs: Vec<(usize, usize)> = Vec::new();
        if general_budget == 0 || total_pairs <= general_budget {
            pairs.reserve(total_pairs);
            for p in 0..m { for q in (p + 1)..m { pairs.push((p, q)); } }
            for i in (1..pairs.len()).rev() {
                let j = rng.usize(i + 1);
                pairs.swap(i, j);
            }
        } else {
            pairs.reserve(general_budget);
            for _ in 0..general_budget {
                let p = rng.usize(m);
                let mut q = rng.usize(m - 1);
                if q >= p { q += 1; }
                pairs.push((p, q));
            }
        }
        for &(p, q) in &pairs {
            if Instant::now() >= deadline { break; }
            let z = cols[p] ^ cols[q];
            if z == 0 || !seen_z.insert(z) { continue; }
            if let Some(res) = try_z_reduce(n, cols, z, Some((p, q))) {
                let old_set: HashSet<u64> = cols.iter().copied().collect();
                cur_dirty.clear();
                for &nv in &res { if !old_set.contains(&nv) { cur_dirty.insert(nv); } }
                *cols = res;
                improved = true;
                reductions += 1;
                break;
            }
        }
        if !improved { break; }
    }
    reductions
}

// ============================================================================
// Expected-O(m) 3D Projection + Exact 2D RM24 Engine (Reusable Scratch)
// ============================================================================

#[inline(always)]
fn hash_u64(x: u64) -> usize { (x.wrapping_mul(0x9E3779B97F4A7C15) >> 32) as usize }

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
            keys: vec![0; cap], counts: vec![0; cap], gens: vec![0; cap],
            touched: Vec::with_capacity(cap / 2), mask: cap - 1, cur_gen: 1,
        }
    }
    #[inline]
    fn ensure_capacity(&mut self, needed: usize) {
        if needed * 2 + 8 > self.keys.len() {
            let cap = (needed * 2 + 8).next_power_of_two();
            self.keys.resize(cap, 0); self.counts.resize(cap, 0); self.gens.resize(cap, 0);
            self.mask = cap - 1; self.cur_gen = 1;
            for g in &mut self.gens { *g = 0; }
        }
    }
    #[inline]
    fn clear(&mut self) {
        self.touched.clear();
        self.cur_gen = self.cur_gen.wrapping_add(1);
        if self.cur_gen == 0 { for g in &mut self.gens { *g = 0; } self.cur_gen = 1; }
    }
    #[inline(always)]
    fn inc(&mut self, key: u64) {
        let g = self.cur_gen; let mask = self.mask;
        let mut idx = hash_u64(key) & mask;
        loop {
            if self.gens[idx] != g {
                self.gens[idx] = g; self.keys[idx] = key; self.counts[idx] = 1;
                self.touched.push(idx); return;
            }
            if self.keys[idx] == key { self.counts[idx] += 1; return; }
            idx = (idx + 1) & mask;
        }
    }
    #[inline(always)]
    fn get(&self, key: u64) -> u8 {
        let g = self.cur_gen; let mask = self.mask;
        let mut idx = hash_u64(key) & mask;
        loop {
            if self.gens[idx] != g { return 0; }
            if self.keys[idx] == key { return self.counts[idx]; }
            idx = (idx + 1) & mask;
        }
    }
}

#[derive(Clone, Copy)]
struct Basis3 { b: [u64; 3], p: [u32; 3] }
#[derive(Clone, Copy)]
struct Basis2 { b: [u64; 2], p: [u32; 2] }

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

fn project_3d_om(
    cols: &[u64],
    basis: &Basis3,
    allow_zero_coset: bool,
    counter: &mut CosetCounter,
) -> (i32, u64, u64) {
    counter.ensure_capacity(cols.len() + 2);
    counter.clear();
    for &v in cols { counter.inc(proj3(v, basis)); }

    let mut best1_cost = 100i32; let mut best1_key = u64::MAX;
    let mut best2_cost = 100i32; let mut best2_key = u64::MAX;
    let mut saw_zero = false;

    for &slot in &counter.touched {
        let key = counter.keys[slot];
        let occ = counter.counts[slot] as i32;
        if key == 0 { saw_zero = true; }
        if key == 0 && !allow_zero_coset { continue; }
        let cost = if key == 0 { 7 - 2 * occ } else { 8 - 2 * occ };
        if cost < best1_cost {
            best2_cost = best1_cost; best2_key = best1_key;
            best1_cost = cost; best1_key = key;
        } else if cost < best2_cost {
            best2_cost = cost; best2_key = key;
        }
    }
    if allow_zero_coset && !saw_zero {
        let cost = 7;
        if cost < best1_cost {
            best2_cost = best1_cost; best2_key = best1_key;
            best1_cost = cost; best1_key = 0;
        } else if cost < best2_cost {
            best2_cost = cost; best2_key = 0;
        }
    }
    if best1_key == u64::MAX || best2_key == u64::MAX {
        return (100, 0, 0);
    }
    (best1_cost + best2_cost, best1_key, best2_key)
}

fn apply_3d_4cube(cols: &[u64], basis: &Basis3, c1: u64, c2: u64) -> (Vec<u64>, Vec<u64>, [u64; 7]) {
    let w = [
        0u64, basis.b[0], basis.b[1], basis.b[0] ^ basis.b[1],
        basis.b[2], basis.b[0] ^ basis.b[2], basis.b[1] ^ basis.b[2],
        basis.b[0] ^ basis.b[1] ^ basis.b[2],
    ];
    let old_set: HashSet<u64> = cols.iter().copied().collect();
    let mut out = Vec::with_capacity(cols.len() + 16);
    out.extend_from_slice(cols);
    let mut dirty = Vec::with_capacity(16);
    for &c in &[c1, c2] {
        for &u in &w {
            let pt = c ^ u;
            if pt != 0 {
                out.push(pt);
                if !old_set.contains(&pt) { dirty.push(pt); }
            }
        }
    }
    simplify_cols(&mut out);
    let extra = [w[1], w[2], w[3], w[4], w[5], w[6], c1 ^ c2];
    (out, dirty, extra)
}

fn apply_2d_rm24(cols: &[u64], basis: &Basis2, cosets: &[u64]) -> (Vec<u64>, Vec<u64>, [u64; 7]) {
    let u = [0u64, basis.b[0], basis.b[1], basis.b[0] ^ basis.b[1]];
    let old_set: HashSet<u64> = cols.iter().copied().collect();
    let mut out = Vec::with_capacity(cols.len() + 24);
    out.extend_from_slice(cols);
    let mut dirty = Vec::with_capacity(24);
    for &c in cosets {
        for &uv in &u {
            let pt = c ^ uv;
            if pt != 0 {
                out.push(pt);
                if !old_set.contains(&pt) { dirty.push(pt); }
            }
        }
    }
    simplify_cols(&mut out);
    let extra = [
        u[1], u[2], u[3],
        cosets[0] ^ cosets[1], cosets[0] ^ cosets[2],
        cosets[3] ^ cosets[4], cosets[0] ^ cosets[3],
    ];
    (out, dirty, extra)
}

// Depth-3 Avoidance Tree + XorBucketTable for Exact 2D Weight-23/24 Search
#[derive(Clone, Copy)]
struct AvoidNode { t: [u16; 3], w: i8, children: [u32; 3] }

#[inline]
fn query_avoid(arena: &[AvoidNode], mut cur: u32, q: [u16; 3]) -> Option<([u16; 3], i8)> {
    while cur != 0 {
        let node = &arena[cur as usize];
        let r0 = node.t[0];
        if r0 == q[0] || r0 == q[1] || r0 == q[2] { cur = node.children[0]; continue; }
        let r1 = node.t[1];
        if r1 == q[0] || r1 == q[1] || r1 == q[2] { cur = node.children[1]; continue; }
        let r2 = node.t[2];
        if r2 == q[0] || r2 == q[1] || r2 == q[2] { cur = node.children[2]; continue; }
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

struct XorBucketTable {
    keys: Vec<u64>, roots: Vec<u32>, gens: Vec<u32>,
    mask: usize, cur_gen: u32, used: usize, arena: Vec<AvoidNode>,
}

impl XorBucketTable {
    fn new(cap: usize) -> Self {
        let cap = cap.next_power_of_two().max(1024);
        let mut arena = Vec::with_capacity(cap);
        arena.push(AvoidNode { t: [0, 0, 0], w: 0, children: [0, 0, 0] });
        Self { keys: vec![0; cap], roots: vec![0; cap], gens: vec![0; cap], mask: cap - 1, cur_gen: 1, used: 0, arena }
    }
    fn reset(&mut self, expected: usize) {
        let need = (expected * 2 + 16).next_power_of_two();
        if need > self.keys.len() {
            self.keys.resize(need, 0); self.roots.resize(need, 0); self.gens.resize(need, 0);
            self.mask = need - 1; self.cur_gen = 1;
            for g in &mut self.gens { *g = 0; }
        } else {
            self.cur_gen = self.cur_gen.wrapping_add(1);
            if self.cur_gen == 0 { for g in &mut self.gens { *g = 0; } self.cur_gen = 1; }
        }
        self.used = 0;
        self.arena.truncate(1);
    }
    #[inline(always)]
    fn find_root(&self, key: u64) -> u32 {
        let g = self.cur_gen; let mask = self.mask;
        let mut idx = hash_u64(key) & mask;
        loop {
            if self.gens[idx] != g { return 0; }
            if self.keys[idx] == key { return self.roots[idx]; }
            idx = (idx + 1) & mask;
        }
    }
    #[inline(always)]
    fn get_or_create_slot(&mut self, key: u64) -> usize {
        if self.used * 2 + 8 >= self.keys.len() { self.grow(); }
        let g = self.cur_gen; let mask = self.mask;
        let mut idx = hash_u64(key) & mask;
        loop {
            if self.gens[idx] != g {
                self.gens[idx] = g; self.keys[idx] = key; self.roots[idx] = 0; self.used += 1; return idx;
            }
            if self.keys[idx] == key { return idx; }
            idx = (idx + 1) & mask;
        }
    }
    fn grow(&mut self) {
        let old_cap = self.keys.len(); let new_cap = old_cap * 2; let new_mask = new_cap - 1;
        let mut nk = vec![0u64; new_cap]; let mut nr = vec![0u32; new_cap]; let mut ng = vec![0u32; new_cap];
        let g = self.cur_gen;
        for i in 0..old_cap {
            if self.gens[i] == g {
                let k = self.keys[i];
                let mut idx = hash_u64(k) & new_mask;
                while ng[idx] == g { idx = (idx + 1) & new_mask; }
                ng[idx] = g; nk[idx] = k; nr[idx] = self.roots[i];
            }
        }
        self.keys = nk; self.roots = nr; self.gens = ng; self.mask = new_mask;
    }
}

struct Rm24Scratch {
    counter: CosetCounter,
    buckets_by_w: [Vec<u64>; 8],
    sorted_c: Vec<u64>,
    sorted_w: Vec<i8>,
    phase1_by_w: [Vec<[u16; 3]>; 13],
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

fn find_empty_pair(n: usize, basis: &Basis2, diff: u64, counter: &CosetCounter, forbidden: &[u64]) -> Option<(u64, u64)> {
    let mut seed = 1u64;
    let mask = (1u64 << n) - 1;
    for _ in 0..4096 {
        let e1 = proj2(seed, basis) & mask;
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

fn search_2d_rm24_exact(
    n: usize,
    cols: &[u64],
    basis: &Basis2,
    tau: i32,
    scratch: &mut Rm24Scratch,
) -> Option<(i32, [u64; 6], bool)> {
    scratch.counter.ensure_capacity(cols.len() + 2);
    scratch.counter.clear();
    for &v in cols { scratch.counter.inc(proj2(v, basis)); }

    for b in &mut scratch.buckets_by_w { b.clear(); }
    let mut saw_zero = false;
    for &slot in &scratch.counter.touched {
        let key = scratch.counter.keys[slot];
        let occ = scratch.counter.counts[slot] as i8;
        if key == 0 { saw_zero = true; }
        let w = if key == 0 { 3 - 2 * occ } else { 4 - 2 * occ };
        scratch.buckets_by_w[(w + 4) as usize].push(key);
    }
    if !saw_zero { scratch.buckets_by_w[(3 + 4) as usize].push(0u64); }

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
    if k < 3 { return None; }
    let sc = &scratch.sorted_c;
    let sw = &scratch.sorted_w;

    let mut best_delta = tau + 1;
    let mut best_cosets = [0u64; 6];
    let mut best_is_4cube = false;

    // Theorem 3(1): Exact Top-5 Dominance (k >= 5) + Small-Support Branch (k in {3, 4})
    if k >= 5 {
        let w5 = sw[0] as i32 + sw[1] as i32 + sw[2] as i32 + sw[3] as i32 + sw[4] as i32;
        if w5 + 4 <= tau {
            let x5 = sc[0] ^ sc[1] ^ sc[2] ^ sc[3] ^ sc[4];
            let mut hit = None;
            for i in 0..5 { if x5 == sc[i] { hit = Some(i); break; } }
            if let Some(skip) = hit {
                let d4 = w5 - sw[skip] as i32;
                if d4 < best_delta {
                    let mut c4 = [0u64; 6]; let mut p = 0;
                    for i in 0..5 { if i != skip { c4[p] = sc[i]; p += 1; } }
                    best_delta = d4; best_cosets = c4; best_is_4cube = true;
                }
            } else {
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
        return if best_delta <= tau { Some((best_delta, best_cosets, best_is_4cube)) } else { None };
    }

    let min6 = sw[0] as i32 + sw[1] as i32 + sw[2] as i32 + sw[3] as i32 + sw[4] as i32 + sw[5] as i32;
    if min6 >= best_delta {
        return if best_delta <= tau { Some((best_delta, best_cosets, best_is_4cube)) } else { None };
    }

    let m_half: i32 = if tau < 0 { -1 } else { 0 };
    let w_max_probe: i32 = if tau < 0 { 1 } else { 2 };

    for b in &mut scratch.phase1_by_w { b.clear(); }
    let mut p1_cnt = 0usize;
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
                p1_cnt += 1;
                if w < min_p1_w { min_p1_w = w; }
            }
        }
    }
    if p1_cnt == 0 {
        return if best_delta <= tau { Some((best_delta, best_cosets, best_is_4cube)) } else { None };
    }

    scratch.xor_table.reset(p1_cnt);
    for wi in 0..=((m_half + 12) as usize) {
        let w = (wi as i32) - 12;
        for idx_b in 0..scratch.phase1_by_w[wi].len() {
            let t = scratch.phase1_by_w[wi][idx_b];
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
            let mut rm = scratch.xor_table.roots[slot];
            insert_avoid(&mut scratch.xor_table.arena, &mut rm, t, w as i8, 0);
            scratch.xor_table.roots[slot] = rm;
        }
    }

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
                    let root = scratch.xor_table.find_root(ci_cj ^ sc[l]);
                    if root != 0 {
                        if let Some((r, rw)) = query_avoid(&scratch.xor_table.arena, root, [i as u16, j as u16, l as u16]) {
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

    if best_delta <= tau { Some((best_delta, best_cosets, best_is_4cube)) } else { None }
}

// ============================================================================
// Four Controlled Operators (Identical Engine & Time Budget!)
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum OpMode {
    Anchored4Cube,   // Op 1: tcount-rm-lns style single anchored 4-cube sampling
    Quotient3DNoZ,   // Op 2: Expected-O(m) 3D quotient WITHOUT zero-coset -1 bonus
    Quotient3DFull,  // Op 3: Expected-O(m) 3D quotient WITH zero-coset -1 bonus
    Quotient3DPlus24,// Op 4: Expected-O(m) 3D quotient + Exact 2D Weight-23/24 projection
}

#[derive(Default, Clone)]
struct RunStats {
    best_t: usize,
    best_cols: Vec<u64>,
    moves_total: usize,
    moves_improv: usize,
    moves_zero_coset: usize,
    moves_rm24: usize,
    moves_rm24_improv: usize,
    todd_reductions: usize,
    samples_tested: usize,
}

fn build_diff_pool(cols: &[u64]) -> Vec<u64> {
    let mut freq: HashMap<u64, u32> = HashMap::with_capacity(cols.len() * 4);
    let m = cols.len();
    for i in 0..m {
        for j in (i + 1)..m {
            *freq.entry(cols[i] ^ cols[j]).or_insert(0) += 1;
        }
    }
    let mut v: Vec<(u64, u32)> = freq.into_iter().collect();
    v.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    v.truncate(64);
    v.into_iter().map(|(d, _)| d).collect()
}

fn find_zero_triangles(cols: &[u64]) -> Vec<(u64, u64)> {
    let set: HashSet<u64> = cols.iter().copied().collect();
    let mut out = Vec::new();
    let m = cols.len();
    for i in 0..m {
        for j in (i + 1)..m {
            let x = cols[i] ^ cols[j];
            if x > cols[j] && set.contains(&x) {
                out.push((cols[i], cols[j]));
                if out.len() >= 128 { return out; }
            }
        }
    }
    out
}

fn run_single_seed(
    n: usize,
    init_cols: &[u64],
    mode: OpMode,
    seed: u64,
    budget_ms: u64,
) -> RunStats {
    let mut rng = Rng::new(seed);
    let deadline = Instant::now() + Duration::from_millis(budget_ms);
    let mut cols = init_cols.to_vec();
    let mut stats = RunStats::default();

    // Initial TODD descent to exact same local-minimum starting floor!
    stats.todd_reductions += todd_descent_dirty(n, &mut cols, &[], &[], &mut rng, 0, deadline);
    stats.best_t = cols.len();
    stats.best_cols = cols.clone();

    let mut counter3 = CosetCounter::new(512);
    let mut scratch24 = Rm24Scratch::new();
    let mut stale_steps = 0usize;

    while Instant::now() < deadline {
        let m = cols.len();
        if m < 8 { break; }
        let diffs = build_diff_pool(&cols);
        if diffs.len() < 4 { break; }
        let col_set: HashSet<u64> = cols.iter().copied().collect();

        // Try up to 400 samples per macro-step to find best move (prioritizing delta < 0, else delta == 0)
        let mut chosen: Option<(i32, Vec<u64>, Vec<u64>, [u64; 7], bool, bool)> = None;
        // tuple: (delta, new_cols, dirty, extra_zs, is_zero_coset, is_rm24)

        match mode {
            OpMode::Anchored4Cube => {
                // Anchored 4-cube sampling (tcount-rm-lns style):
                // Anchor at p0 in P, pick 4 linearly independent directions d0..d3 (preferring diffs from P),
                // evaluate the single 16-point 4-cube p0 + <d0, d1, d2, d3>!
                let mut best_d = 1i32;
                let mut best_cube: Option<(u64, [u64; 4])> = None;
                let dlen = diffs.len().min(32);
                for _ in 0..800 {
                    stats.samples_tested += 1;
                    let p0 = cols[rng.usize(m)];
                    let d0 = if rng.usize(4) == 0 { cols[rng.usize(m)] ^ p0 } else { diffs[rng.usize(dlen)] };
                    let d1 = if rng.usize(4) == 0 { cols[rng.usize(m)] ^ p0 } else { diffs[rng.usize(dlen)] };
                    let d2 = if rng.usize(4) == 0 { cols[rng.usize(m)] ^ p0 } else { diffs[rng.usize(dlen)] };
                    let d3 = if rng.usize(4) == 0 { cols[rng.usize(m)] ^ p0 } else { diffs[rng.usize(dlen)] };
                    if d0 == 0 || d1 == 0 || d2 == 0 || d3 == 0 { continue; }
                    // Check 4D linear independence via 3D + 4th check
                    let b3 = match rref_3d(d0, d1, d2) { Some(b) => b, None => continue };
                    if proj3(d3, &b3) == 0 { continue; }
                    // Evaluate exact weight change of the 16-point affine 4-cube p0 + <d0,d1,d2,d3>
                    let mut hits = 0i32;
                    let mut has_zero = false;
                    let ds = [d0, d1, d2, d3];
                    for mask in 0..16usize {
                        let mut pt = p0;
                        if (mask & 1) != 0 { pt ^= ds[0]; }
                        if (mask & 2) != 0 { pt ^= ds[1]; }
                        if (mask & 4) != 0 { pt ^= ds[2]; }
                        if (mask & 8) != 0 { pt ^= ds[3]; }
                        if pt == 0 { has_zero = true; }
                        else if col_set.contains(&pt) { hits += 1; }
                    }
                    let delta = (if has_zero { 15 } else { 16 }) - 2 * hits;
                    if delta < best_d || (delta == best_d && rng.usize(4) == 0) {
                        best_d = delta;
                        best_cube = Some((p0, ds));
                        if best_d <= -2 { break; }
                    }
                }
                if let Some((p0, ds)) = best_cube {
                    let mut out = cols.clone();
                    let mut dirty = Vec::with_capacity(16);
                    let mut has_zero = false;
                    for mask in 0..16usize {
                        let mut pt = p0;
                        if (mask & 1) != 0 { pt ^= ds[0]; }
                        if (mask & 2) != 0 { pt ^= ds[1]; }
                        if (mask & 4) != 0 { pt ^= ds[2]; }
                        if (mask & 8) != 0 { pt ^= ds[3]; }
                        if pt == 0 { has_zero = true; }
                        else {
                            out.push(pt);
                            if !col_set.contains(&pt) { dirty.push(pt); }
                        }
                    }
                    simplify_cols(&mut out);
                    let extra = [ds[0], ds[1], ds[2], ds[3], ds[0] ^ ds[1], ds[2] ^ ds[3], ds[0] ^ ds[2]];
                    chosen = Some((best_d, out, dirty, extra, has_zero, false));
                }
            }
            OpMode::Quotient3DNoZ | OpMode::Quotient3DFull | OpMode::Quotient3DPlus24 => {
                let allow_z = mode != OpMode::Quotient3DNoZ;
                let mut best_d = 1i32;
                let mut best_3d: Option<(Basis3, u64, u64)> = None;
                let dlen = diffs.len().min(36);
                let num_3d = if mode == OpMode::Quotient3DPlus24 { 260 } else { 360 };
                for _ in 0..num_3d {
                    stats.samples_tested += 1;
                    let w0 = diffs[rng.usize(dlen)];
                    let w1 = diffs[rng.usize(dlen)];
                    let w2 = if rng.usize(3) == 0 {
                        let a = cols[rng.usize(m)];
                        let b = cols[rng.usize(m)];
                        a ^ b
                    } else {
                        diffs[rng.usize(dlen)]
                    };
                    let b3 = match rref_3d(w0, w1, w2) { Some(b) => b, None => continue };
                    let (d, c1, c2) = project_3d_om(&cols, &b3, allow_z, &mut counter3);
                    if d < best_d || (d == best_d && rng.usize(4) == 0) {
                        best_d = d;
                        best_3d = Some((b3, c1, c2));
                        if best_d <= -2 { break; }
                    }
                }

                // For Op 4: ALSO run Exact 2D Weight-23/24 Projection!
                // Especially powerful when 3D found no strictly improving move (best_d >= 0)!
                let mut best_24: Option<(i32, Basis2, [u64; 6], bool)> = None;
                if mode == OpMode::Quotient3DPlus24 && best_d >= 0 {
                    let tau = if best_d > 0 { 0 } else { if stale_steps >= 2 { 0 } else { -1 } };
                    let tris = find_zero_triangles(&cols);
                    let num_2d = if tau == -1 { 180 } else { 60 };
                    for step in 0..num_2d {
                        if Instant::now() >= deadline { break; }
                        stats.samples_tested += 1;
                        let b2_opt = if step < tris.len() && step < 25 {
                            // Zero-triangle anchored U: guarantees w(0) = -3!
                            rref_2d(tris[step].0, tris[step].1)
                        } else if step % 3 == 0 {
                            // Difference-pair U
                            rref_2d(diffs[rng.usize(dlen)], diffs[rng.usize(dlen)])
                        } else if step % 3 == 1 {
                            // Triple-anchored U: guarantees occ >= 3!
                            let p0 = cols[rng.usize(m)];
                            let p1 = cols[rng.usize(m)];
                            let p2 = cols[rng.usize(m)];
                            rref_2d(p0 ^ p1, p0 ^ p2)
                        } else {
                            // Zero-anchored pair U: guarantees w(0) <= -1!
                            rref_2d(cols[rng.usize(m)], cols[rng.usize(m)])
                        };
                        let b2 = match b2_opt { Some(b) => b, None => continue };
                        if let Some((d, cs, is4)) = search_2d_rm24_exact(n, &cols, &b2, tau, &mut scratch24) {
                            if d < best_d || (d == 0 && !is4 && (best_24.is_none() || rng.usize(3) == 0)) {
                                best_24 = Some((d, b2, cs, is4));
                                if d < best_d {
                                    best_d = d;
                                    if d <= -2 { break; }
                                }
                            }
                        }
                    }
                }

                // Prefer RM24 if strictly better OR if stale and RM24 found a neutral escape tunnel!
                if let Some((d24, b2, cs, is4)) = best_24 {
                    if d24 < 0 || best_3d.is_none() || (stale_steps >= 2 && rng.usize(2) == 0) {
                        let slice = if is4 { &cs[..4] } else { &cs[..6] };
                        let (out, dirty, extra) = apply_2d_rm24(&cols, &b2, slice);
                        let has_z = slice.contains(&0);
                        chosen = Some((d24, out, dirty, extra, has_z, !is4));
                    }
                }
                if chosen.is_none() {
                    if let Some((b3, c1, c2)) = best_3d {
                        let (out, dirty, extra) = apply_3d_4cube(&cols, &b3, c1, c2);
                        let has_z = c1 == 0 || c2 == 0;
                        chosen = Some((best_d, out, dirty, extra, has_z, false));
                    }
                }
            }
        }

        if let Some((delta, mut next_cols, dirty, extra, has_z, is_rm24)) = chosen {
            stats.moves_total += 1;
            if delta < 0 { stats.moves_improv += 1; }
            if has_z { stats.moves_zero_coset += 1; }
            if is_rm24 {
                stats.moves_rm24 += 1;
                if delta < 0 { stats.moves_rm24_improv += 1; }
            }

            let reds = todd_descent_dirty(n, &mut next_cols, &dirty, &extra, &mut rng, 400, deadline);
            stats.todd_reductions += reds;

            if next_cols.len() < stats.best_t {
                stats.best_t = next_cols.len();
                stats.best_cols = next_cols.clone();
                cols = next_cols;
                stale_steps = 0;
            } else if next_cols.len() <= cols.len() {
                cols = next_cols;
                stale_steps += 1;
            } else {
                stale_steps += 1;
            }

            // Periodic restart to best_cols if drifting long without progress
            if stale_steps >= 18 {
                cols = stats.best_cols.clone();
                stale_steps = 0;
            }
        } else {
            // Completely stuck: restart from best_cols with fresh RNG
            cols = stats.best_cols.clone();
            stale_steps += 1;
            if stale_steps > 30 { break; }
        }
    }

    stats
}

fn duel_benchmark(name: &str, n: usize, init_cols: &[u64], seeds: usize, budget_ms: u64) {
    println!("\n--- Duel Benchmark: {} (n={}, init T={}) | {} seeds x {}ms ---", name, n, init_cols.len(), seeds, budget_ms);
    let sig_orig = compute_full_signature(n, init_cols);
    let modes = [
        ("Op1: Anchored-4Cube  ", OpMode::Anchored4Cube),
        ("Op2: 3D-Quot (NoZero)", OpMode::Quotient3DNoZ),
        ("Op3: 3D-Quot O(m)    ", OpMode::Quotient3DFull),
        ("Op4: 3D-O(m)+2D-RM24 ", OpMode::Quotient3DPlus24),
    ];

    for &(label, mode) in &modes {
        let results: Arc<Mutex<Vec<RunStats>>> = Arc::new(Mutex::new(Vec::new()));
        let mut handles = Vec::new();
        for s in 0..seeds {
            let init_c = init_cols.to_vec();
            let res_arc = Arc::clone(&results);
            let h = thread::spawn(move || {
                let st = run_single_seed(n, &init_c, mode, 10007 + (s as u64) * 997, budget_ms);
                res_arc.lock().unwrap().push(st);
            });
            handles.push(h);
        }
        for h in handles { h.join().unwrap(); }
        let res = results.lock().unwrap();
        let mut ts: Vec<usize> = res.iter().map(|r| r.best_t).collect();
        ts.sort();
        let best_r = res.iter().min_by_key(|r| r.best_t).unwrap();
        assert_eq!(compute_full_signature(n, &best_r.best_cols), sig_orig, "SIGNATURE MISMATCH in {}!", label);
        let mean = ts.iter().sum::<usize>() as f64 / ts.len() as f64;
        let var = ts.iter().map(|&x| (x as f64 - mean).powi(2)).sum::<f64>() / ts.len() as f64;
        let std = var.sqrt();
        let sum_moves: usize = res.iter().map(|r| r.moves_total).sum();
        let sum_imp: usize = res.iter().map(|r| r.moves_improv).sum();
        let sum_z: usize = res.iter().map(|r| r.moves_zero_coset).sum();
        let sum_24: usize = res.iter().map(|r| r.moves_rm24).sum();
        let sum_24i: usize = res.iter().map(|r| r.moves_rm24_improv).sum();
        let sum_todd: usize = res.iter().map(|r| r.todd_reductions).sum();
        let sum_samp: usize = res.iter().map(|r| r.samples_tested).sum();
        let rate_pct = 100.0 * (sum_moves as f64) / (sum_samp.max(1) as f64);
        println!(
            "  {} | best={:>3}, mean={:>5.2} +- {:>4.2} | moves={:>4}/samp={:>8} ({:>6.3}%) [imp={:>3}, z0={:>3}, rm24={:>3}({}i)] | todd={:>4}",
            label, ts[0], mean, std, sum_moves, sum_samp, rate_pct, sum_imp, sum_z, sum_24, sum_24i, sum_todd
        );
    }
}

fn duel_random_cubic_suite(n: usize, num_instances: usize, budget_ms: u64) {
    println!("\n--- Random 50%-Dense Cubic Tensors Suite: n={} ({} instances x {}ms) ---", n, num_instances, budget_ms);
    let instances: Vec<Vec<u64>> = (0..num_instances)
        .map(|i| build_random_cubic(n, 77700 + (n as u64) * 1000 + i as u64))
        .collect();
    let modes = [
        ("Op1: Anchored-4Cube  ", OpMode::Anchored4Cube),
        ("Op2: 3D-Quot (NoZero)", OpMode::Quotient3DNoZ),
        ("Op3: 3D-Quot O(m)    ", OpMode::Quotient3DFull),
        ("Op4: 3D-O(m)+2D-RM24 ", OpMode::Quotient3DPlus24),
    ];

    for &(label, mode) in &modes {
        let results: Arc<Mutex<Vec<(usize, RunStats)>>> = Arc::new(Mutex::new(Vec::new()));
        let mut handles = Vec::new();
        for (idx, inst) in instances.iter().enumerate() {
            let init_c = inst.clone();
            let res_arc = Arc::clone(&results);
            let h = thread::spawn(move || {
                let st = run_single_seed(n, &init_c, mode, 50001 + (idx as u64) * 313, budget_ms);
                res_arc.lock().unwrap().push((idx, st));
            });
            handles.push(h);
        }
        for h in handles { h.join().unwrap(); }
        let res = results.lock().unwrap();
        let ts: Vec<usize> = res.iter().map(|(_, r)| r.best_t).collect();
        let mean = ts.iter().sum::<usize>() as f64 / ts.len() as f64;
        let std = (ts.iter().map(|&x| (x as f64 - mean).powi(2)).sum::<f64>() / ts.len() as f64).sqrt();
        let sum_moves: usize = res.iter().map(|(_, r)| r.moves_total).sum();
        let sum_imp: usize = res.iter().map(|(_, r)| r.moves_improv).sum();
        let sum_z: usize = res.iter().map(|(_, r)| r.moves_zero_coset).sum();
        let sum_24: usize = res.iter().map(|(_, r)| r.moves_rm24).sum();
        let sum_24i: usize = res.iter().map(|(_, r)| r.moves_rm24_improv).sum();
        let sum_samp: usize = res.iter().map(|(_, r)| r.samples_tested).sum();
        let rate_pct = 100.0 * (sum_moves as f64) / (sum_samp.max(1) as f64);
        println!(
            "  {} | mean={:>5.2} +- {:>4.2} (min={:>2}, max={:>2}) | moves={:>4}/samp={:>8} ({:>6.3}%) [imp={:>3}, z0={:>3}, rm24={:>3}({}i)]",
            label, mean, std, *ts.iter().min().unwrap(), *ts.iter().max().unwrap(),
            sum_moves, sum_samp, rate_pct, sum_imp, sum_z, sum_24, sum_24i
        );
    }
}

fn attack_converged_sota_records() {
    println!("\n=== [EXPERIMENT B] 3D-O(m) + Exact 2D-RM24 Escape Attack on Our Own SOTA Records ===");
    let targets = [
        ("gf2^6_mult", "data/schoolbook_stuck/dualv2_gf26_mult_T77.txt", "data/results/rm24_gf26_best.txt"),
        ("gf2^7_mult", "data/schoolbook_stuck/v5_gf27_mult_T119.txt", "data/results/rm24_gf27_best.txt"),
        ("gf2^8_mult", "data/schoolbook_stuck/deep_gf28_mult_T167.txt", "data/results/rm24_gf28_best.txt"),
        ("gf2^9_mult", "data/schoolbook_stuck/v5_gf29_mult_T183.txt", "data/results/rm24_gf29_best.txt"),
        ("matmul_3x3", "data/schoolbook_stuck/deep_matmul_3x3_T99.txt", "data/results/rm24_matmul3x3_best.txt"),
    ];

    for &(name, path, out_path) in &targets {
        let (n, init_cols) = match load_parity_file(path) { Some(x) => x, None => continue };
        let start_t = init_cols.len();
        let sig_orig = compute_full_signature(n, &init_cols);
        let best_overall: Arc<Mutex<(usize, Vec<u64>, usize, usize)>> = Arc::new(Mutex::new((start_t, init_cols.clone(), 0, 0)));
        let mut handles = Vec::new();
        for w in 0..16usize {
            let ic = init_cols.clone();
            let bo = Arc::clone(&best_overall);
            let h = thread::spawn(move || {
                let st = run_single_seed(n, &ic, OpMode::Quotient3DPlus24, 999001 + (w as u64) * 1009, 6000);
                let mut g = bo.lock().unwrap();
                g.2 += st.moves_rm24;
                g.3 += st.moves_rm24_improv;
                if st.best_t < g.0 {
                    g.0 = st.best_t;
                    g.1 = st.best_cols;
                }
            });
            handles.push(h);
        }
        for h in handles { h.join().unwrap(); }
        let g = best_overall.lock().unwrap();
        assert_eq!(compute_full_signature(n, &g.1), sig_orig, "SIGNATURE MISMATCH on {}!", name);
        let status = if g.0 < start_t {
            save_parity_file(out_path, &format!("Certified 3D-O(m)+2D-RM24 improved {}", name), n, &g.1);
            format!("NEW RECORD! {} -> {} (-{}) [SAVED]", start_t, g.0, start_t - g.0)
        } else {
            format!("held at {}", start_t)
        };
        println!("  {:<12} (n={:>2}): {} | total RM24 moves={}, RM24_imp={}", name, n, status, g.2, g.3);
    }
}

fn run_entrypoint_self_test() {
    let mut scratch = Rm24Scratch::new();
    // 1. k=4 neutral-dominance boundary -> delta = -8 RM16
    let b2_4 = rref_2d(1u64 << 0, 1u64 << 1).unwrap();
    let us4 = [0u64, b2_4.b[0], b2_4.b[1], b2_4.b[0] ^ b2_4.b[1]];
    let mut c_k4 = Vec::new();
    for &c in &[1u64 << 2, 1u64 << 3, 1u64 << 4] { for &u in &us4 { c_k4.push(c ^ u); } }
    simplify_cols(&mut c_k4);
    let (d4, _, is4) = search_2d_rm24_exact(6, &c_k4, &b2_4, 0, &mut scratch).expect("k=4 missed!");
    assert!(is4 && d4 == -8, "Expected k=4 RM16 delta=-8, got ({}, {})", d4, is4);
    // 2. n=7, m=22 double-negative regression -> delta = -12 RM24
    let b2_7 = rref_2d(1u64 << 5, 1u64 << 6).unwrap();
    let us7 = [0u64, b2_7.b[0], b2_7.b[1], b2_7.b[0] ^ b2_7.b[1]];
    let mut c_m22 = Vec::new();
    for &c in &[1u64, 2, 3, 4, 8, 12] { for &u in &us7[..3] { c_m22.push(c ^ u); } }
    for &u in &us7 { c_m22.push(16u64 ^ u); }
    simplify_cols(&mut c_m22);
    let (d12, _, is4_12) = search_2d_rm24_exact(7, &c_m22, &b2_7, -1, &mut scratch).expect("m=22 missed!");
    assert!(!is4_12 && d12 == -12, "Expected m=22 RM24 delta=-12, got ({}, {})", d12, is4_12);
    // 3. Deterministic build_diff_pool tie-breaking check
    let (_, gf4) = build_gf2k_mult(4, 0b10011);
    let ref_pool = build_diff_pool(&gf4);
    for _ in 0..8 { assert_eq!(build_diff_pool(&gf4), ref_pool); }
    println!("[SELF-TEST PASS] operator_duel: k=4 (delta=-8), m=22 (delta=-12), deterministic diff pool!");
}

fn main() {
    run_entrypoint_self_test();
    if std::env::args().any(|a| a == "--self-test") { return; }
    println!("=========================================================================");
    println!(" PRIORITY 3: Controlled 4-Way Operator Duel + 2D-RM24 Escape Experiments");
    println!("=========================================================================");

    // 1. Standard GF(2^k) benchmarks from raw schoolbook (identical to tcount-rm-lns starting point!)
    let (n4, c4) = build_gf2k_mult(4, 0b10011);
    duel_benchmark("gf2^4_mult (raw schoolbook)", n4, &c4, 16, 1500);

    let (n5, c5) = build_gf2k_mult(5, 0b100101);
    duel_benchmark("gf2^5_mult (raw schoolbook)", n5, &c5, 16, 3000);

    let (n6, c6) = build_gf2k_mult(6, 0b1000011);
    duel_benchmark("gf2^6_mult (raw schoolbook)", n6, &c6, 16, 4000);

    // 2. Unbiased Random 50%-Dense Cubic Tensor Suite (n=10, 11, 12; 16 instances each!)
    duel_random_cubic_suite(10, 16, 1500);
    duel_random_cubic_suite(11, 16, 2500);
    duel_random_cubic_suite(12, 16, 3500);

    // 3. Skip Experiment B here (already verified separately) to log exact duel samples/hit-rates
    let _ = attack_converged_sota_records;
}
