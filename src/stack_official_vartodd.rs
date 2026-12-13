// Direct Orthogonal Stacking on ACTUAL Official VarTODD C++ Output Matrices!
// Reads the exact output matrices produced by the unmodified DanilkaFish/VarTodd C++ core
// (data/vartodd_official_out/*.txt), runs our Expected-O(m) 3D +
// Exact 2D Weight-23/24 RM Projection DIRECTLY on top of VarTODD's final state,
// verifies 100% FullSignature invariance vs VarTODD's output, and saves all improved circuits!

use std::collections::{HashMap, HashSet};
use std::fs::{self, File};
use std::io::Write;
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self { Self(seed.max(1)) }
    #[inline]
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
        self.0 = x; x
    }
    #[inline]
    fn usize(&mut self, bound: usize) -> usize { (self.next_u64() as usize) % bound }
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
    let mut has_bit: Vec<Vec<u64>> = vec![Vec::new(); n];
    for &v in cols {
        let mut x = v;
        while x != 0 {
            let b = x.trailing_zeros() as usize;
            if b < n { has_bit[b].push(v); }
            x &= x - 1;
        }
    }
    for i in 0..n {
        if has_bit[i].is_empty() { continue; }
        for j in (i + 1)..n {
            let bj = 1u64 << j;
            let mut both_ij: Vec<u64> = Vec::new();
            for &v in &has_bit[i] {
                if (v & bj) != 0 { both_ij.push(v); }
            }
            if (both_ij.len() & 1) == 1 { quad.push((i as u8, j as u8)); }
            if both_ij.is_empty() { continue; }
            for k in (j + 1)..n {
                let bk = 1u64 << k;
                let mut cnt = 0usize;
                for &v in &both_ij {
                    if (v & bk) != 0 { cnt += 1; }
                }
                if (cnt & 1) == 1 { cubic.push((i as u8, j as u8, k as u8)); }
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

const MAX_WORDS: usize = 6;
type Bits = [u64; MAX_WORDS];
#[inline] fn bit_test(b: &Bits, idx: usize) -> bool { ((b[idx >> 6] >> (idx & 63)) & 1) == 1 }
#[inline] fn bit_set(b: &mut Bits, idx: usize) { b[idx >> 6] |= 1u64 << (idx & 63); }
#[inline] fn bits_xor(dst: &mut Bits, src: &Bits, words: usize) { for w in 0..words { dst[w] ^= src[w]; } }
#[inline] fn bits_and_nonempty(a: &Bits, b: &Bits, words: usize, out: &mut Bits) -> bool {
    let mut any = 0u64;
    for w in 0..words { let v = a[w] & b[w]; out[w] = v; any |= v; }
    any != 0
}
#[inline] fn bits_parity(b: &Bits, words: usize) -> u32 {
    let mut c = 0u32;
    for w in 0..words { c ^= b[w].count_ones(); }
    c & 1
}

fn compute_chi_nullspace(n: usize, cols: &[u64], z: u64) -> Vec<Bits> {
    let m = cols.len();
    let words = (m + 63) / 64;
    if words > MAX_WORDS || m == 0 || n > 64 { return Vec::new(); }
    let a = z.trailing_zeros() as usize;
    let mut plane = [[0u64; MAX_WORDS]; 64];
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
    let mut active_planes: Vec<usize> = Vec::with_capacity(n);
    let mut rows: Vec<Bits> = Vec::with_capacity(n * 4);
    for i in 0..n {
        if i == a { continue; }
        let mut any = 0u64;
        for w in 0..words { any |= plane[i][w]; }
        if any != 0 { active_planes.push(i); rows.push(plane[i]); }
    }
    for idx_i in 0..active_planes.len() {
        let i = active_planes[idx_i];
        for idx_j in (idx_i + 1)..active_planes.len() {
            let j = active_planes[idx_j];
            let mut rij = [0u64; MAX_WORDS];
            if bits_and_nonempty(&plane[i], &plane[j], words, &mut rij) { rows.push(rij); }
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
        for r in cur_row..num_rows { if (rows[r][w] & mask) != 0 { found = Some(r); break; } }
        if let Some(r) = found {
            rows.swap(cur_row, r);
            let prow = rows[cur_row];
            for other in (cur_row + 1)..num_rows {
                if (rows[other][w] & mask) != 0 { bits_xor(&mut rows[other], &prow, words); }
            }
            piv_col[cur_row] = col; is_piv[col] = true; cur_row += 1;
            if cur_row == m { return Vec::new(); }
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
    n: usize, cols: &mut Vec<u64>, dirty_vals: &[u64], extra_zs: &[u64],
    rng: &mut Rng, general_budget: usize, deadline: Instant,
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
                    *cols = res; improved = true; reductions += 1; break;
                }
            }
            if improved { continue; }
        }
        let mut dirty_idx: Vec<usize> = Vec::new();
        for (i, &v) in cols.iter().enumerate() { if cur_dirty.contains(&v) { dirty_idx.push(i); } }
        if !dirty_idx.is_empty() {
            let mut d_pairs: Vec<(usize, usize)> = Vec::with_capacity(dirty_idx.len() * m);
            for &p in &dirty_idx { for q in 0..m { if p != q { d_pairs.push((p, q)); } } }
            for i in (1..d_pairs.len()).rev() { let j = rng.usize(i + 1); d_pairs.swap(i, j); }
            for &(p, q) in &d_pairs[..d_pairs.len().min(320)] {
                if Instant::now() >= deadline { break; }
                let z = cols[p] ^ cols[q];
                if z == 0 || !seen_z.insert(z) { continue; }
                if let Some(res) = try_z_reduce(n, cols, z, Some((p, q))) {
                    let old_set: HashSet<u64> = cols.iter().copied().collect();
                    cur_dirty.clear();
                    for &nv in &res { if !old_set.contains(&nv) { cur_dirty.insert(nv); } }
                    *cols = res; improved = true; reductions += 1; break;
                }
            }
            if improved { continue; }
        }
        let total_pairs = m * (m - 1) / 2;
        let mut pairs: Vec<(usize, usize)> = Vec::new();
        if general_budget == 0 || total_pairs <= general_budget {
            pairs.reserve(total_pairs);
            for p in 0..m { for q in (p + 1)..m { pairs.push((p, q)); } }
            for i in (1..pairs.len()).rev() { let j = rng.usize(i + 1); pairs.swap(i, j); }
        } else {
            pairs.reserve(general_budget);
            for _ in 0..general_budget {
                let p = rng.usize(m); let mut q = rng.usize(m - 1); if q >= p { q += 1; }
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
                *cols = res; improved = true; reductions += 1; break;
            }
        }
        if !improved { break; }
    }
    reductions
}

#[inline(always)] fn hash_u64(x: u64) -> usize { (x.wrapping_mul(0x9E3779B97F4A7C15) >> 32) as usize }

struct CosetCounter { keys: Vec<u64>, counts: Vec<u8>, gens: Vec<u32>, touched: Vec<usize>, mask: usize, cur_gen: u32 }
impl CosetCounter {
    fn new(min_cap: usize) -> Self {
        let cap = min_cap.next_power_of_two().max(64);
        Self { keys: vec![0; cap], counts: vec![0; cap], gens: vec![0; cap], touched: Vec::with_capacity(cap / 2), mask: cap - 1, cur_gen: 1 }
    }
    #[inline] fn ensure_capacity(&mut self, needed: usize) {
        if needed * 2 + 8 > self.keys.len() {
            let cap = (needed * 2 + 8).next_power_of_two();
            self.keys.resize(cap, 0); self.counts.resize(cap, 0); self.gens.resize(cap, 0);
            self.mask = cap - 1; self.cur_gen = 1;
            for g in &mut self.gens { *g = 0; }
        }
    }
    #[inline] fn clear(&mut self) {
        self.touched.clear();
        self.cur_gen = self.cur_gen.wrapping_add(1);
        if self.cur_gen == 0 { for g in &mut self.gens { *g = 0; } self.cur_gen = 1; }
    }
    #[inline(always)] fn inc(&mut self, key: u64) {
        let g = self.cur_gen; let mask = self.mask; let mut idx = hash_u64(key) & mask;
        loop {
            if self.gens[idx] != g { self.gens[idx] = g; self.keys[idx] = key; self.counts[idx] = 1; self.touched.push(idx); return; }
            if self.keys[idx] == key { self.counts[idx] += 1; return; }
            idx = (idx + 1) & mask;
        }
    }
    #[inline(always)] fn get(&self, key: u64) -> u8 {
        let g = self.cur_gen; let mask = self.mask; let mut idx = hash_u64(key) & mask;
        loop {
            if self.gens[idx] != g { return 0; }
            if self.keys[idx] == key { return self.counts[idx]; }
            idx = (idx + 1) & mask;
        }
    }
}

#[derive(Clone, Copy)] struct Basis3 { b: [u64; 3], p: [u32; 3] }
#[derive(Clone, Copy)] struct Basis2 { b: [u64; 2], p: [u32; 2] }

#[inline] fn rref_3d(mut v0: u64, mut v1: u64, mut v2: u64) -> Option<Basis3> {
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
#[inline(always)] fn proj3(mut x: u64, b: &Basis3) -> u64 {
    x ^= ((x >> b.p[0]) & 1).wrapping_neg() & b.b[0];
    x ^= ((x >> b.p[1]) & 1).wrapping_neg() & b.b[1];
    x ^= ((x >> b.p[2]) & 1).wrapping_neg() & b.b[2];
    x
}
#[inline] fn rref_2d(mut v0: u64, mut v1: u64) -> Option<Basis2> {
    if v0 == 0 { return None; }
    let p0 = v0.trailing_zeros();
    if ((v1 >> p0) & 1) != 0 { v1 ^= v0; }
    if v1 == 0 { return None; }
    let p1 = v1.trailing_zeros();
    if ((v0 >> p1) & 1) != 0 { v0 ^= v1; }
    Some(Basis2 { b: [v0, v1], p: [p0, p1] })
}
#[inline(always)] fn proj2(mut x: u64, b: &Basis2) -> u64 {
    x ^= ((x >> b.p[0]) & 1).wrapping_neg() & b.b[0];
    x ^= ((x >> b.p[1]) & 1).wrapping_neg() & b.b[1];
    x
}

fn project_3d_om(cols: &[u64], basis: &Basis3, counter: &mut CosetCounter) -> (i32, u64, u64) {
    counter.ensure_capacity(cols.len() + 2); counter.clear();
    for &v in cols { counter.inc(proj3(v, basis)); }
    let mut b1c = 100i32; let mut b1k = u64::MAX;
    let mut b2c = 100i32; let mut b2k = u64::MAX;
    let mut saw0 = false;
    for &slot in &counter.touched {
        let key = counter.keys[slot]; let occ = counter.counts[slot] as i32;
        if key == 0 { saw0 = true; }
        let cost = if key == 0 { 7 - 2 * occ } else { 8 - 2 * occ };
        if cost < b1c { b2c = b1c; b2k = b1k; b1c = cost; b1k = key; }
        else if cost < b2c { b2c = cost; b2k = key; }
    }
    if !saw0 {
        let cost = 7;
        if cost < b1c { b2c = b1c; b2k = b1k; b1c = cost; b1k = 0; }
        else if cost < b2c { b2c = cost; b2k = 0; }
    }
    if b1k == u64::MAX || b2k == u64::MAX { return (100, 0, 0); }
    (b1c + b2c, b1k, b2k)
}

fn apply_3d_4cube(cols: &[u64], basis: &Basis3, c1: u64, c2: u64) -> (Vec<u64>, Vec<u64>, [u64; 7]) {
    let w = [0u64, basis.b[0], basis.b[1], basis.b[0]^basis.b[1], basis.b[2], basis.b[0]^basis.b[2], basis.b[1]^basis.b[2], basis.b[0]^basis.b[1]^basis.b[2]];
    let old_set: HashSet<u64> = cols.iter().copied().collect();
    let mut out = Vec::with_capacity(cols.len() + 16); out.extend_from_slice(cols);
    let mut dirty = Vec::with_capacity(16);
    for &c in &[c1, c2] {
        for &u in &w {
            let pt = c ^ u;
            if pt != 0 { out.push(pt); if !old_set.contains(&pt) { dirty.push(pt); } }
        }
    }
    simplify_cols(&mut out);
    (out, dirty, [w[1], w[2], w[3], w[4], w[5], w[6], c1 ^ c2])
}

fn apply_2d_rm24(cols: &[u64], basis: &Basis2, cosets: &[u64]) -> (Vec<u64>, Vec<u64>, [u64; 7]) {
    let u = [0u64, basis.b[0], basis.b[1], basis.b[0]^basis.b[1]];
    let old_set: HashSet<u64> = cols.iter().copied().collect();
    let mut out = Vec::with_capacity(cols.len() + 24); out.extend_from_slice(cols);
    let mut dirty = Vec::with_capacity(24);
    for &c in cosets {
        for &uv in &u {
            let pt = c ^ uv;
            if pt != 0 { out.push(pt); if !old_set.contains(&pt) { dirty.push(pt); } }
        }
    }
    simplify_cols(&mut out);
    (out, dirty, [u[1], u[2], u[3], cosets[0]^cosets[1], cosets[0]^cosets[2], cosets[3]^cosets[4], cosets[0]^cosets[3]])
}

#[derive(Clone, Copy)] struct AvoidNode { t: [u16; 3], w: i8, children: [u32; 3] }
#[inline] fn query_avoid(arena: &[AvoidNode], mut cur: u32, q: [u16; 3]) -> Option<([u16; 3], i8)> {
    while cur != 0 {
        let node = &arena[cur as usize];
        let r0 = node.t[0]; if r0 == q[0] || r0 == q[1] || r0 == q[2] { cur = node.children[0]; continue; }
        let r1 = node.t[1]; if r1 == q[0] || r1 == q[1] || r1 == q[2] { cur = node.children[1]; continue; }
        let r2 = node.t[2]; if r2 == q[0] || r2 == q[1] || r2 == q[2] { cur = node.children[2]; continue; }
        return Some((node.t, node.w));
    }
    None
}
fn insert_avoid(arena: &mut Vec<AvoidNode>, root: &mut u32, t: [u16; 3], w: i8, depth: u8) {
    if *root == 0 {
        let idx = arena.len() as u32;
        arena.push(AvoidNode { t, w, children: [0, 0, 0] }); *root = idx; return;
    }
    if depth == 3 { return; }
    let ni = *root as usize; let rep = arena[ni].t;
    for slot in 0..3 {
        let x = rep[slot];
        if x != t[0] && x != t[1] && x != t[2] {
            let mut ch = arena[ni].children[slot];
            insert_avoid(arena, &mut ch, t, w, depth + 1);
            arena[ni].children[slot] = ch;
        }
    }
}

struct XorBucketTable { keys: Vec<u64>, roots: Vec<u32>, gens: Vec<u32>, mask: usize, cur_gen: u32, used: usize, arena: Vec<AvoidNode> }
impl XorBucketTable {
    fn new(cap: usize) -> Self {
        let cap = cap.next_power_of_two().max(1024);
        let mut arena = Vec::with_capacity(cap);
        arena.push(AvoidNode { t: [0,0,0], w: 0, children: [0,0,0] });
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
        self.used = 0; self.arena.truncate(1);
    }
    #[inline(always)] fn find_root(&self, key: u64) -> u32 {
        let g = self.cur_gen; let mask = self.mask; let mut idx = hash_u64(key) & mask;
        loop {
            if self.gens[idx] != g { return 0; }
            if self.keys[idx] == key { return self.roots[idx]; }
            idx = (idx + 1) & mask;
        }
    }
    #[inline(always)] fn get_or_create_slot(&mut self, key: u64) -> usize {
        if self.used * 2 + 8 >= self.keys.len() { self.grow(); }
        let g = self.cur_gen; let mask = self.mask; let mut idx = hash_u64(key) & mask;
        loop {
            if self.gens[idx] != g { self.gens[idx] = g; self.keys[idx] = key; self.roots[idx] = 0; self.used += 1; return idx; }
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
                let k = self.keys[i]; let mut idx = hash_u64(k) & new_mask;
                while ng[idx] == g { idx = (idx + 1) & new_mask; }
                ng[idx] = g; nk[idx] = k; nr[idx] = self.roots[i];
            }
        }
        self.keys = nk; self.roots = nr; self.gens = ng; self.mask = new_mask;
    }
}

struct Rm24Scratch {
    counter: CosetCounter, buckets_by_w: [Vec<u64>; 8],
    sorted_c: Vec<u64>, sorted_w: Vec<i8>, phase1_by_w: [Vec<[u16; 3]>; 13], xor_table: XorBucketTable,
}
impl Rm24Scratch {
    fn new() -> Self {
        Self { counter: CosetCounter::new(512), buckets_by_w: Default::default(), sorted_c: Vec::with_capacity(512), sorted_w: Vec::with_capacity(512), phase1_by_w: Default::default(), xor_table: XorBucketTable::new(4096) }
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

fn search_2d_rm24_exact(n: usize, cols: &[u64], basis: &Basis2, tau: i32, scratch: &mut Rm24Scratch) -> Option<(i32, [u64; 6], bool)> {
    scratch.counter.ensure_capacity(cols.len() + 2); scratch.counter.clear();
    for &v in cols { scratch.counter.inc(proj2(v, basis)); }
    for b in &mut scratch.buckets_by_w { b.clear(); }
    let mut saw0 = false;
    for &slot in &scratch.counter.touched {
        let key = scratch.counter.keys[slot]; let occ = scratch.counter.counts[slot] as i8;
        if key == 0 { saw0 = true; }
        let w = if key == 0 { 3 - 2 * occ } else { 4 - 2 * occ };
        scratch.buckets_by_w[(w + 4) as usize].push(key);
    }
    if !saw0 { scratch.buckets_by_w[7].push(0u64); }
    scratch.sorted_c.clear(); scratch.sorted_w.clear();
    for wi in 0..8 {
        let w = (wi as i8) - 4;
        for &c in &scratch.buckets_by_w[wi] { scratch.sorted_c.push(c); scratch.sorted_w.push(w); }
    }
    let k = scratch.sorted_c.len();
    if k < 3 { return None; }
    let sc = &scratch.sorted_c; let sw = &scratch.sorted_w;
    let mut best_delta = tau + 1; let mut best_cosets = [0u64; 6]; let mut best_is_4cube = false;
    if k >= 5 {
        let w5 = sw[0] as i32 + sw[1] as i32 + sw[2] as i32 + sw[3] as i32 + sw[4] as i32;
        if w5 + 4 <= tau {
            let x5 = sc[0]^sc[1]^sc[2]^sc[3]^sc[4];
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
                let ox5 = scratch.counter.get(x5) as i32;
                let wx5 = if x5 == 0 { 3 - 2 * ox5 } else { 4 - 2 * ox5 };
                let d = w5 + wx5;
                if d < best_delta { best_delta = d; best_cosets = [sc[0], sc[1], sc[2], sc[3], sc[4], x5]; best_is_4cube = false; }
            }
        }
    } else {
        for a in 0..k {
            for b in (a + 1)..k {
                for c in (b + 1)..k {
                    let e = sc[a] ^ sc[b] ^ sc[c];
                    if e != sc[a] && e != sc[b] && e != sc[c] {
                        let oe = scratch.counter.get(e) as i32;
                        let we = if e == 0 { 3 - 2 * oe } else { 4 - 2 * oe };
                        let d4 = sw[a] as i32 + sw[b] as i32 + sw[c] as i32 + we;
                        if d4 < best_delta { best_delta = d4; best_cosets = [sc[a], sc[b], sc[c], e, 0, 0]; best_is_4cube = true; }
                    }
                }
            }
        }
        if k == 4 {
            let w4 = sw[0] as i32 + sw[1] as i32 + sw[2] as i32 + sw[3] as i32;
            let x4 = sc[0] ^ sc[1] ^ sc[2] ^ sc[3];
            if x4 != 0 && w4 + 8 < best_delta {
                if let Some((e1, e2)) = find_empty_pair(n, basis, x4, &scratch.counter, &sc[..4]) {
                    best_delta = w4 + 8; best_cosets = [sc[0], sc[1], sc[2], sc[3], e1, e2]; best_is_4cube = false;
                }
            }
        }
    }
    if k < 6 { return if best_delta <= tau { Some((best_delta, best_cosets, best_is_4cube)) } else { None }; }
    let min6 = sw[0] as i32 + sw[1] as i32 + sw[2] as i32 + sw[3] as i32 + sw[4] as i32 + sw[5] as i32;
    if min6 >= best_delta { return if best_delta <= tau { Some((best_delta, best_cosets, best_is_4cube)) } else { None }; }

    let m_half: i32 = if tau < 0 { -1 } else { 0 };
    let w_max_probe: i32 = if tau < 0 { 1 } else { 2 };
    for b in &mut scratch.phase1_by_w { b.clear(); }
    let mut p1_cnt = 0usize; let mut min_p1_w = 100i32;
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
                p1_cnt += 1; if w < min_p1_w { min_p1_w = w; }
            }
        }
    }
    if p1_cnt == 0 { return if best_delta <= tau { Some((best_delta, best_cosets, best_is_4cube)) } else { None }; }

    scratch.xor_table.reset(p1_cnt);
    for wi in 0..=((m_half + 12) as usize) {
        let w = (wi as i32) - 12;
        for ib in 0..scratch.phase1_by_w[wi].len() {
            let t = scratch.phase1_by_w[wi][ib];
            let s = sc[t[0] as usize]^sc[t[1] as usize]^sc[t[2] as usize];
            let slot = scratch.xor_table.get_or_create_slot(s);
            let root = scratch.xor_table.roots[slot];
            if root != 0 {
                if let Some((r, rw)) = query_avoid(&scratch.xor_table.arena, root, t) {
                    let tot = (rw as i32) + w;
                    if tot < best_delta {
                        best_delta = tot;
                        best_cosets = [sc[r[0] as usize], sc[r[1] as usize], sc[r[2] as usize], sc[t[0] as usize], sc[t[1] as usize], sc[t[2] as usize]];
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
                let cicj = sc[i] ^ sc[j];
                for l in (j + 1)..k {
                    let w = wij + sw[l] as i32;
                    if w > w_hi { break; }
                    if w <= m_half { continue; }
                    let root = scratch.xor_table.find_root(cicj ^ sc[l]);
                    if root != 0 {
                        if let Some((r, rw)) = query_avoid(&scratch.xor_table.arena, root, [i as u16, j as u16, l as u16]) {
                            let tot = (rw as i32) + w;
                            if tot < best_delta {
                                best_delta = tot;
                                best_cosets = [sc[r[0] as usize], sc[r[1] as usize], sc[r[2] as usize], sc[i], sc[j], sc[l]];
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

fn build_diff_pool(cols: &[u64]) -> Vec<u64> {
    let mut freq: HashMap<u64, u32> = HashMap::with_capacity(cols.len() * 4);
    for i in 0..cols.len() { for j in (i + 1)..cols.len() { *freq.entry(cols[i] ^ cols[j]).or_insert(0) += 1; } }
    let mut v: Vec<(u64, u32)> = freq.into_iter().collect();
    v.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0))); v.truncate(64);
    v.into_iter().map(|(d, _)| d).collect()
}

fn find_zero_triangles(cols: &[u64]) -> Vec<(u64, u64)> {
    let set: HashSet<u64> = cols.iter().copied().collect();
    let mut out = Vec::new();
    for i in 0..cols.len() {
        for j in (i + 1)..cols.len() {
            let x = cols[i] ^ cols[j];
            if x > cols[j] && set.contains(&x) { out.push((cols[i], cols[j])); if out.len() >= 128 { return out; } }
        }
    }
    out
}

fn run_stacked_worker(n: usize, start_cols: &[u64], seed: u64, budget_ms: u64) -> (Vec<u64>, usize, usize, usize) {
    let mut rng = Rng::new(seed);
    let deadline = Instant::now() + Duration::from_millis(budget_ms);
    let mut cols = start_cols.to_vec();
    let mut best_cols = cols.clone();
    let mut counter3 = CosetCounter::new(512);
    let mut scratch24 = Rm24Scratch::new();
    let mut m3 = 0usize; let mut m24 = 0usize; let mut m24i = 0usize; let mut stale = 0usize;

    while Instant::now() < deadline {
        let m = cols.len(); if m < 8 { break; }
        let diffs = build_diff_pool(&cols); if diffs.len() < 4 { break; }
        let dlen = diffs.len().min(40);

        let mut best_d = 1i32; let mut best_3d: Option<(Basis3, u64, u64)> = None;
        for _ in 0..400 {
            let w0 = diffs[rng.usize(dlen)]; let w1 = diffs[rng.usize(dlen)];
            let w2 = if rng.usize(3) == 0 { cols[rng.usize(m)] ^ cols[rng.usize(m)] } else { diffs[rng.usize(dlen)] };
            let b3 = match rref_3d(w0, w1, w2) { Some(b) => b, None => continue };
            let (d, c1, c2) = project_3d_om(&cols, &b3, &mut counter3);
            if d < best_d || (d == best_d && rng.usize(4) == 0) {
                best_d = d; best_3d = Some((b3, c1, c2));
                if best_d <= -2 { break; }
            }
        }
        let mut best_24: Option<(i32, Basis2, [u64; 6], bool)> = None;
        if best_d >= 0 {
            let tau = if best_d > 0 || stale >= 2 { 0 } else { -1 };
            let tris = find_zero_triangles(&cols);
            let num_2d = if tau == -1 { 200 } else { 70 };
            for step in 0..num_2d {
                if Instant::now() >= deadline { break; }
                let b2_opt = if step < tris.len() && step < 25 { rref_2d(tris[step].0, tris[step].1) }
                    else if step % 3 == 0 { rref_2d(diffs[rng.usize(dlen)], diffs[rng.usize(dlen)]) }
                    else if step % 3 == 1 { let p0 = cols[rng.usize(m)]; rref_2d(p0 ^ cols[rng.usize(m)], p0 ^ cols[rng.usize(m)]) }
                    else { rref_2d(cols[rng.usize(m)], cols[rng.usize(m)]) };
                let b2 = match b2_opt { Some(b) => b, None => continue };
                if let Some((d, cs, is4)) = search_2d_rm24_exact(n, &cols, &b2, tau, &mut scratch24) {
                    if d < best_d || (d == 0 && !is4 && (best_24.is_none() || rng.usize(3) == 0)) {
                        best_24 = Some((d, b2, cs, is4));
                        if d < best_d { best_d = d; if d <= -2 { break; } }
                    }
                }
            }
        }
        let mut chosen: Option<(Vec<u64>, Vec<u64>, [u64; 7])> = None;
        if let Some((d24, b2, cs, is4)) = best_24 {
            if d24 < 0 || best_3d.is_none() || (stale >= 2 && rng.usize(2) == 0) {
                let sl = if is4 { &cs[..4] } else { &cs[..6] };
                let (out, dirty, extra) = apply_2d_rm24(&cols, &b2, sl);
                if !is4 { m24 += 1; if d24 < 0 { m24i += 1; } }
                chosen = Some((out, dirty, extra));
            }
        }
        if chosen.is_none() {
            if let Some((b3, c1, c2)) = best_3d {
                let (out, dirty, extra) = apply_3d_4cube(&cols, &b3, c1, c2);
                m3 += 1; chosen = Some((out, dirty, extra));
            }
        }
        if let Some((mut next_cols, dirty, extra)) = chosen {
            todd_descent_dirty(n, &mut next_cols, &dirty, &extra, &mut rng, 500, deadline);
            if next_cols.len() < best_cols.len() { best_cols = next_cols.clone(); cols = next_cols; stale = 0; }
            else if next_cols.len() <= cols.len() { cols = next_cols; stale += 1; }
            else { stale += 1; }
            if stale >= 18 { cols = best_cols.clone(); stale = 0; }
        } else {
            cols = best_cols.clone(); stale += 1; if stale > 25 { break; }
        }
    }
    (best_cols, m3, m24, m24i)
}

fn run_entrypoint_self_test() {
    let mut scratch = Rm24Scratch::new();
    let b2_4 = rref_2d(1u64 << 0, 1u64 << 1).unwrap();
    let us4 = [0u64, b2_4.b[0], b2_4.b[1], b2_4.b[0] ^ b2_4.b[1]];
    let mut c_k4 = Vec::new();
    for &c in &[1u64 << 2, 1u64 << 3, 1u64 << 4] { for &u in &us4 { c_k4.push(c ^ u); } }
    simplify_cols(&mut c_k4);
    let (d4, _, is4) = search_2d_rm24_exact(6, &c_k4, &b2_4, 0, &mut scratch).expect("k=4 missed!");
    assert!(is4 && d4 == -8);
    let b2_7 = rref_2d(1u64 << 5, 1u64 << 6).unwrap();
    let us7 = [0u64, b2_7.b[0], b2_7.b[1], b2_7.b[0] ^ b2_7.b[1]];
    let mut c_m22 = Vec::new();
    for &c in &[1u64, 2, 3, 4, 8, 12] { for &u in &us7[..3] { c_m22.push(c ^ u); } }
    for &u in &us7 { c_m22.push(16u64 ^ u); }
    simplify_cols(&mut c_m22);
    let (d12, _, is4_12) = search_2d_rm24_exact(7, &c_m22, &b2_7, -1, &mut scratch).expect("m=22 missed!");
    assert!(!is4_12 && d12 == -12);
    println!("[SELF-TEST PASS] stack_official_vartodd: k=4 (delta=-8), m=22 (delta=-12), deterministic diff pool!");
}

fn main() {
    run_entrypoint_self_test();
    if std::env::args().any(|a| a == "--self-test") { return; }
    let in_dir = "data/vartodd_official_out";
    let out_dir = "runs/protocol1_stacked_official_vartodd";
    fs::create_dir_all(out_dir).unwrap();

    let order = [
        ("vandaele_gf24", 5000u64), ("vandaele_gf25", 6000), ("vandaele_gf26", 7000),
        ("vandaele_gf27", 8000), ("vandaele_gf28", 9000), ("vandaele_gf29", 10000), ("vandaele_gf210", 10000),
        ("khoruzhii_gf24", 5000), ("khoruzhii_gf25", 6000), ("khoruzhii_gf26", 7000),
        ("khoruzhii_gf27", 8000), ("khoruzhii_gf28", 9000), ("khoruzhii_gf29", 10000), ("khoruzhii_gf210", 10000),
        ("other_adder_8", 6000),
    ];

    println!("==========================================================================================================");
    println!(" DIRECT ORTHOGONAL STACKING ON ACTUAL OFFICIAL VarTODD C++ OUTPUT MATRICES (ZERO RE-RUNNING OF TODD FIRST)");
    println!("==========================================================================================================");
    println!("  {:<18} | {:>2} | {:>12} | {:>12} | {:>6} | {:>7} | {:>10}",
             "Benchmark", "n", "VarTODD Out", "+Our Stack", "Gain", "3D_mv", "2D_RM24");
    println!("  -------------------+----+--------------+--------------+--------+---------+-----------");

    let mut json_rows = Vec::new();
    for &(name, budget_ms) in &order {
        let prefix = format!("{}_vartodd_T", name);
        let mut found_path = None;
        if let Ok(entries) = fs::read_dir(in_dir) {
            for e in entries.flatten() {
                let fname = e.file_name().to_string_lossy().to_string();
                if fname.starts_with(&prefix) && fname.ends_with(".txt") {
                    found_path = Some(e.path().to_string_lossy().to_string());
                    break;
                }
            }
        }
        let path = match found_path { Some(p) => p, None => { println!("  [MISSING] {}", name); continue; } };
        let (n, vt_cols) = load_parity_file(&path).unwrap();
        let vt_t = vt_cols.len();
        let sig_vt = compute_full_signature(n, &vt_cols);

        // First measure pure 1D TODD check directly on VarTODD output? NO — go straight to 3D-O(m) + 2D-RM24!
        let worker_results: Arc<Mutex<Vec<(usize, Vec<u64>, usize, usize, usize)>>> = Arc::new(Mutex::new(Vec::new()));
        let mut hs = Vec::new();
        for w in 0..16usize {
            let vc = vt_cols.clone();
            let wr = Arc::clone(&worker_results);
            hs.push(thread::spawn(move || {
                let (res, m3, m24, m24i) = run_stacked_worker(n, &vc, 7770001 + (w as u64) * 9973, budget_ms);
                wr.lock().unwrap().push((w, res, m3, m24, m24i));
            }));
        }
        for h in hs { h.join().unwrap(); }
        let (stack_cols, m3, m24, m24i) = {
            let mut v = worker_results.lock().unwrap();
            v.sort_by_key(|x| x.0);
            let m3: usize = v.iter().map(|x| x.2).sum();
            let m24: usize = v.iter().map(|x| x.3).sum();
            let m24i: usize = v.iter().map(|x| x.4).sum();
            let best = v.iter().min_by_key(|x| (x.1.len(), x.0)).unwrap();
            (best.1.clone(), m3, m24, m24i)
        };
        let stack_t = stack_cols.len();
        assert_eq!(compute_full_signature(n, &stack_cols), sig_vt, "FullSignature MISMATCH vs VarTODD output on {}!", name);

        let out_file = format!("{}/{}_after_vartodd_T{}.txt", out_dir, name, stack_t);
        save_parity_file(&out_file, &format!("Direct 3D-O(m)+2D-RM24 post-opt on official VarTODD output of {}", name), n, &stack_cols);
        let gain = stack_t as i32 - vt_t as i32;
        println!(
            "  {:<18} | {:>2} | {:>12} | {:>12} | {:>+6} | {:>7} | {:>4}({}i)",
            name, n, vt_t, stack_t, gain, m3, m24, m24i
        );
        json_rows.push(format!(
            "  {{\"name\": \"{}\", \"n\": {}, \"vartodd_official_t\": {}, \"stacked_after_vartodd_t\": {}, \"gain\": {}, \"moves_3d\": {}, \"moves_rm24\": {}, \"moves_rm24_imp\": {}, \"vartodd_file\": \"{}\", \"stacked_file\": \"{}\"}}",
            name, n, vt_t, stack_t, gain, m3, m24, m24i, path.replace("\\", "/"), out_file.replace("\\", "/")
        ));
    }

    let mut jf = File::create("runs/results_stack_official_vartodd.json").unwrap();
    writeln!(jf, "[\n{}\n]", json_rows.join(",\n")).unwrap();
    println!("\nSaved fresh rerun results to runs/results_stack_official_vartodd.json (archived data/ untouched)!");
}
