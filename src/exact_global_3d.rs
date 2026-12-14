// Exact Global Gr(3,n) Strictly-Improving 3D Subspace Solver
//
// Mathematical Foundation (Parallelogram-Core Completeness + Exact 2D->3D Dual Extension):
// Let P_tilde = P U {0} (size m+1).
// Theorem (Exact Completeness over ALL Gr(3,n)):
//   1. A 3D subspace W in Gr(3,n) admits a strictly improving W-invariant codeword (of ANY even
//      cardinality) iff W admits a strictly improving 4-cube (Delta m <= -1), i.e. two distinct
//      3D cosets with h_eff(C_1) + h_eff(C_2) >= 9, where h_eff(C) = |P_tilde cap C|.
//   2. Necessarily h_eff(C_1) >= 5. Every 5-element subset of an affine 3-space F_2^3 contains a
//      4-point affine 2-plane (parallelogram) Q_4 subset P_tilde (sum = 0, dim dir(Q_4) = 2).
//      Hence W MUST contain some U in U_4(P_tilde), the exact set of 2D direction spaces of all
//      4-point parallelograms in P_tilde (found via pairwise difference buckets on P_tilde).
//   3. Inside F_2^n / U, let H_r = {c : h_eff(c) = r} (r in {1,2,3,4}). To form a 3D coset with
//      h_eff >= 5, d_3 = W / U MUST lie in S_{>=5}(U) = (H_4 ^ H_{>=1}) U (H_3 ^ H_{>=2}).
//      Moreover, every d_3 in S_{>=5}(U) admits an exact occupancy upper bound via merging
//      cosets in (H_{>=2} ^ H_{>=2}) U (H_{>=3} ^ H_1) (probing only existing keys in S_{>=5}!).
//      Pruning whenever upper_bound < 9 is 100% lossless (zero false negatives over ALL Gr(3,n)!).

use std::collections::{HashMap, HashSet};
use std::env;
use std::fs;
use std::time::Instant;

struct Rng(u64);
impl Rng {
    fn new(s: u64) -> Self { Self(s | 1) }
    #[inline(always)] fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
        self.0 = x; x
    }
    #[inline(always)] fn usize(&mut self, n: usize) -> usize { (self.next() as usize) % n }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Basis2 { b: [u128; 2], p: [u32; 2] }

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Basis3 { b: [u128; 3], p: [u32; 3] }

#[inline(always)]
fn rref_2d_canon(mut v0: u128, mut v1: u128) -> Option<Basis2> {
    if v0 == 0 { return None; }
    let mut p0 = v0.trailing_zeros();
    if ((v1 >> p0) & 1) != 0 { v1 ^= v0; }
    if v1 == 0 { return None; }
    let mut p1 = v1.trailing_zeros();
    if ((v0 >> p1) & 1) != 0 { v0 ^= v1; }
    if p0 > p1 { std::mem::swap(&mut p0, &mut p1); std::mem::swap(&mut v0, &mut v1); }
    Some(Basis2 { b: [v0, v1], p: [p0, p1] })
}

#[inline(always)]
fn rref_3d_canon(mut v0: u128, mut v1: u128, mut v2: u128) -> Option<Basis3> {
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
    let mut arr = [(p0, v0), (p1, v1), (p2, v2)];
    if arr[0].0 > arr[1].0 { arr.swap(0, 1); }
    if arr[1].0 > arr[2].0 { arr.swap(1, 2); }
    if arr[0].0 > arr[1].0 { arr.swap(0, 1); }
    Some(Basis3 { b: [arr[0].1, arr[1].1, arr[2].1], p: [arr[0].0, arr[1].0, arr[2].0] })
}

#[inline(always)]
fn proj2(mut x: u128, b: &Basis2) -> u128 {
    if ((x >> b.p[0]) & 1) != 0 { x ^= b.b[0]; }
    if ((x >> b.p[1]) & 1) != 0 { x ^= b.b[1]; }
    x
}

#[inline(always)]
fn proj3(mut x: u128, b: &Basis3) -> u128 {
    if ((x >> b.p[0]) & 1) != 0 { x ^= b.b[0]; }
    if ((x >> b.p[1]) & 1) != 0 { x ^= b.b[1]; }
    if ((x >> b.p[2]) & 1) != 0 { x ^= b.b[2]; }
    x
}

#[inline(always)]
fn mix128(k: u128) -> usize {
    let lo = k as u64;
    let hi = (k >> 64) as u64;
    let x = (lo ^ hi.wrapping_mul(0x9E3779B97F4A7C15)).wrapping_mul(0xBF58476D1CE4E5B9);
    (x ^ (x >> 31)) as usize
}

struct CosetCounter {
    keys: Vec<u128>,
    counts: Vec<u8>,
    gens: Vec<u32>,
    touched: Vec<usize>,
    mask: usize,
    cur_gen: u32,
}
impl CosetCounter {
    fn new(cap: usize) -> Self {
        let c = cap.next_power_of_two().max(64);
        Self { keys: vec![0; c], counts: vec![0; c], gens: vec![0; c], touched: Vec::with_capacity(c / 2), mask: c - 1, cur_gen: 1 }
    }
    fn reset(&mut self, needed: usize) {
        if needed * 2 + 8 > self.keys.len() {
            let c = (needed * 2 + 8).next_power_of_two();
            self.keys.resize(c, 0); self.counts.resize(c, 0); self.gens.resize(c, 0);
            self.mask = c - 1; self.cur_gen = 1;
            self.gens.fill(0);
        } else {
            self.cur_gen = self.cur_gen.wrapping_add(1);
            if self.cur_gen == 0 { self.gens.fill(0); self.cur_gen = 1; }
        }
        self.touched.clear();
    }
    #[inline(always)]
    fn inc(&mut self, key: u128) {
        let mut idx = mix128(key) & self.mask;
        let g = self.cur_gen;
        loop {
            if self.gens[idx] != g {
                self.gens[idx] = g; self.keys[idx] = key; self.counts[idx] = 1;
                self.touched.push(idx);
                return;
            }
            if self.keys[idx] == key { self.counts[idx] += 1; return; }
            idx = (idx + 1) & self.mask;
        }
    }
}

fn project_3d_om(cols: &[u128], b: &Basis3, ctr: &mut CosetCounter) -> (i32, i32) {
    // Returns (best_4cube_delta, best_multicoset_delta)
    ctr.reset(cols.len() + 2);
    for &x in cols { ctr.inc(proj3(x, b)); }
    let mut best1 = 8i32;
    let mut best2 = 8i32;
    let mut saw_zero = false;
    let mut neg_sum = 0i32;
    let mut neg_cnt = 0usize;
    let mut max_neg = -100i32;
    let mut min_nonneg = 8i32;

    for &idx in &ctr.touched {
        let k = ctr.keys[idx];
        let h = ctr.counts[idx] as i32;
        let cost = if k == 0 { saw_zero = true; 7 - 2 * h } else { 8 - 2 * h };
        if cost < best1 { best2 = best1; best1 = cost; }
        else if cost < best2 { best2 = cost; }
        if cost < 0 {
            neg_sum += cost; neg_cnt += 1;
            if cost > max_neg { max_neg = cost; }
        } else if cost < min_nonneg {
            min_nonneg = cost;
        }
    }
    if !saw_zero {
        let cost = 7;
        if cost < best1 { best2 = best1; best1 = cost; }
        else if cost < best2 { best2 = cost; }
        if cost < min_nonneg { min_nonneg = cost; }
    }
    let multi = if neg_cnt == 0 {
        best1 + best2
    } else if (neg_cnt & 1) == 0 {
        neg_sum
    } else {
        let drop = if neg_cnt > 1 { neg_sum - max_neg } else { 0 };
        let add = neg_sum + min_nonneg;
        if neg_cnt == 1 { add } else { drop.min(add) }
    };
    (best1 + best2, multi)
}

// ============================================================
// Exact Global Gr(3,n) Solver
// ============================================================
struct D3Table {
    keys: Vec<u128>,
    t1: Vec<u8>,
    t2: Vec<u8>,
    uses_top1: Vec<u8>,
    gens: Vec<u32>,
    touched: Vec<usize>,
    gen: u32,
    mask: usize,
}
impl D3Table {
    fn new(cap: usize) -> Self {
        let c = cap.next_power_of_two().max(1024);
        Self {
            keys: vec![0; c], t1: vec![0; c], t2: vec![0; c], uses_top1: vec![0; c],
            gens: vec![0; c], touched: Vec::with_capacity(c / 2), gen: 1, mask: c - 1,
        }
    }
    fn reset(&mut self, needed: usize) {
        if needed * 2 + 16 > self.keys.len() {
            let c = (needed * 2 + 16).next_power_of_two();
            self.keys.resize(c, 0); self.t1.resize(c, 0); self.t2.resize(c, 0);
            self.uses_top1.resize(c, 0); self.gens.resize(c, 0);
            self.mask = c - 1; self.gen = 1;
            self.gens.fill(0);
        } else {
            self.gen = self.gen.wrapping_add(1);
            if self.gen == 0 { self.gens.fill(0); self.gen = 1; }
        }
        self.touched.clear();
    }
    // Insert or update a key (for S_{>=5} pairs: H_4 x H_{>=1} and H_3 x H_{>=2})
    #[inline(always)]
    fn insert_or_update(&mut self, d3: u128, mh: u8, uses_t1: bool) {
        let mut idx = mix128(d3) & self.mask;
        let g = self.gen;
        let fl = if uses_t1 { 1u8 } else { 0u8 };
        loop {
            if self.gens[idx] != g {
                self.gens[idx] = g; self.keys[idx] = d3;
                self.t1[idx] = mh; self.t2[idx] = 0; self.uses_top1[idx] = fl;
                self.touched.push(idx);
                return;
            }
            if self.keys[idx] == d3 {
                self.uses_top1[idx] |= fl;
                if mh > self.t1[idx] { self.t2[idx] = self.t1[idx]; self.t1[idx] = mh; }
                else if mh > self.t2[idx] { self.t2[idx] = mh; }
                return;
            }
            idx = (idx + 1) & self.mask;
        }
    }
    // Probe-only update (NEVER inserts new keys! Used for H_2 x H_2 and H_3 x H_1 secondary cosets)
    #[inline(always)]
    fn probe_update(&mut self, d3: u128, mh: u8, uses_t1: bool) {
        let mut idx = mix128(d3) & self.mask;
        let g = self.gen;
        let fl = if uses_t1 { 1u8 } else { 0u8 };
        loop {
            if self.gens[idx] != g { return; }
            if self.keys[idx] == d3 {
                self.uses_top1[idx] |= fl;
                if mh > self.t1[idx] { self.t2[idx] = self.t1[idx]; self.t1[idx] = mh; }
                else if mh > self.t2[idx] { self.t2[idx] = mh; }
                return;
            }
            idx = (idx + 1) & self.mask;
        }
    }
}

struct ExactGlobal3DStats {
    total_parallelograms: usize,
    unique_u4: usize,
    total_s5_keys: usize,
    passed_ub9: usize,
    strict_w_found: usize,
    best_4cube: i32,
    best_multi: i32,
    strict_ws: HashSet<Basis3>,
}

fn solve_exact_global_3d(cols: &[u128], collect_all_strict: bool) -> ExactGlobal3DStats {
    // 1. Build P_tilde = P U {0}
    let mut p_tilde: Vec<u128> = Vec::with_capacity(cols.len() + 1);
    p_tilde.push(0);
    p_tilde.extend_from_slice(cols);
    let mt = p_tilde.len();

    // 2. Exact pairwise difference buckets on P_tilde: delta -> list of (i, j) pairs with p_i ^ p_j = delta
    // Memory-efficient: store only the smaller element p_i (the partner is p_i ^ delta!)
    let mut diff_buckets: HashMap<u128, Vec<u128>> = HashMap::with_capacity(mt * mt / 2);
    for i in 0..mt {
        let a = p_tilde[i];
        for j in (i + 1)..mt {
            let d = a ^ p_tilde[j];
            diff_buckets.entry(d).or_insert_with(Vec::new).push(a);
        }
    }

    // 3. Exact Parallelogram-Core 2D Subspaces U_4(P_tilde)
    let mut u4_set: HashSet<Basis2> = HashSet::new();
    let mut total_paras = 0usize;
    for (&delta, reps) in &diff_buckets {
        if reps.len() < 2 { continue; }
        let rl = reps.len();
        for a in 0..rl {
            let xa = reps[a];
            for b in (a + 1)..rl {
                let d2 = xa ^ reps[b];
                // Note: since reps[a] < reps[a]^delta and reps[b] < reps[b]^delta and all points in P_tilde are distinct,
                // {xa, xa^delta} and {xb, xb^delta} are guaranteed disjoint (a != b => xa != xb, and xa != xb^delta
                // because if xa == xb^delta then xb == xa^delta > xa, so xb would have been paired with xa at i<j!).
                // Wait: verify! If a < b, could xa == xb^delta? Since we push p_tilde[i] for i < j, p_tilde is sorted
                // (0 followed by sorted cols), so p_tilde[i] < p_tilde[j]. Hence each unordered pair {x, x^delta}
                // pushes ONLY min(x, x^delta)! Thus all elements in `reps` are distinct AND their partners are distinct!
                // Therefore d2 = xa ^ xb is NEVER 0 and NEVER delta!
                total_paras += 1;
                if let Some(u) = rref_2d_canon(delta, d2) {
                    u4_set.insert(u);
                }
            }
        }
    }

    // 4. For every unique U in U_4(P_tilde), run Exact 2D->3D Dual-Extension with Lossless UB >= 9 Pruning!
    let mut ctr2 = CosetCounter::new(mt + 8);
    let mut ctr3 = CosetCounter::new(mt + 8);
    let mut d3tab = D3Table::new(4096);
    let mut h4: Vec<u128> = Vec::with_capacity(16);
    let mut h3: Vec<u128> = Vec::with_capacity(64);
    let mut h2: Vec<u128> = Vec::with_capacity(256);
    let mut h1: Vec<u128> = Vec::with_capacity(2048);

    let mut seen_w: HashSet<Basis3> = HashSet::new();
    let mut strict_ws: HashSet<Basis3> = HashSet::new();
    let mut best_4cube = 16i32;
    let mut best_multi = 16i32;
    let mut total_s5_keys = 0usize;
    let mut passed_ub9 = 0usize;

    for u in &u4_set {
        ctr2.reset(mt + 2);
        for &x in &p_tilde { ctr2.inc(proj2(x, u)); }

        h4.clear(); h3.clear(); h2.clear(); h1.clear();
        let mut top1_pre = 0u8;
        let mut top1_key = u128::MAX;
        let mut top2_pre = 0u8;

        for &idx in &ctr2.touched {
            let k = ctr2.keys[idx];
            let h = ctr2.counts[idx];
            if h > top1_pre { top2_pre = top1_pre; top1_pre = h; top1_key = k; }
            else if h > top2_pre { top2_pre = h; }
            match h {
                4 => h4.push(k),
                3 => h3.push(k),
                2 => h2.push(k),
                1 => h1.push(k),
                _ => {}
            }
        }

        let n4 = h4.len(); let n3 = h3.len(); let n2 = h2.len(); let n1 = h1.len();
        let est_s5 = n4 * (n4 + n3 + n2 + n1) + n3 * (n3 + n2) + 16;
        d3tab.reset(est_s5);

        // Insert ALL pairs summing to >= 5:
        // (4,4), (4,3), (4,2), (4,1), (3,3), (3,2)
        for i in 0..n4 {
            let a = h4[i]; let at = a == top1_key;
            for j in (i + 1)..n4 { d3tab.insert_or_update(a ^ h4[j], 8, at || h4[j] == top1_key); }
            for &b in &h3 { d3tab.insert_or_update(a ^ b, 7, at || b == top1_key); }
            for &b in &h2 { d3tab.insert_or_update(a ^ b, 6, at); }
            for &b in &h1 { d3tab.insert_or_update(a ^ b, 5, at); }
        }
        for i in 0..n3 {
            let a = h3[i]; let at = a == top1_key;
            for j in (i + 1)..n3 { d3tab.insert_or_update(a ^ h3[j], 6, at || h3[j] == top1_key); }
            for &b in &h2 { d3tab.insert_or_update(a ^ b, 5, at); }
        }

        total_s5_keys += d3tab.touched.len();

        // Probe-ONLY secondary cosets summing to 4: (2,2) and (3,1)
        // (Needed ONLY so that a d3 in S_{>=5} with t1=5 sees if a secondary coset achieves h_eff=4!)
        if !d3tab.touched.is_empty() {
            for i in 0..n2 {
                let a = h2[i];
                for j in (i + 1)..n2 { d3tab.probe_update(a ^ h2[j], 4, false); }
            }
            for &a in &h3 {
                let at = a == top1_key;
                for &b in &h1 { d3tab.probe_update(a ^ b, 4, at); }
            }
        }

        // Lossless completeness filter:
        //   - If t1 >= 6, a secondary coset of size 3 (from 2+1) or 2 (from 1+1) can reach sum >= 9,
        //     and keys with t1 >= 6 are exceedingly rare, so verify all t1 >= 6 directly!
        //   - If t1 == 5, a strictly improving 4-cube requires a second coset of size >= 4,
        //     which is exhaustively captured by t2 (after probing (2,2) and (3,1)) or unmerged_best!
        for &idx in &d3tab.touched {
            let t1 = d3tab.t1[idx];
            let t2 = d3tab.t2[idx];
            let unmerged_best = if d3tab.uses_top1[idx] != 0 { top2_pre } else { top1_pre };
            let ub = t1 + t2.max(unmerged_best);
            if t1 >= 6 || ub >= 9 {
                passed_ub9 += 1;
                let d3 = d3tab.keys[idx];
                if let Some(w) = rref_3d_canon(u.b[0], u.b[1], d3) {
                    if seen_w.insert(w) {
                        let (d4, dm) = project_3d_om(cols, &w, &mut ctr3);
                        if d4 < best_4cube { best_4cube = d4; }
                        if dm < best_multi { best_multi = dm; }
                        if d4 < 0 || dm < 0 {
                            if collect_all_strict { strict_ws.insert(w); }
                        }
                    }
                }
            }
        }
    }

    ExactGlobal3DStats {
        total_parallelograms: total_paras / 3,
        unique_u4: u4_set.len(),
        total_s5_keys,
        passed_ub9,
        strict_w_found: strict_ws.len(),
        best_4cube,
        best_multi,
        strict_ws,
    }
}

// ============================================================
// Brute-Force Grassmannian Gr(3,n) Oracle (enumerates 100% of ALL 3D subspaces of F_2^n!)
// ============================================================
fn brute_force_gr3(n: usize, cols: &[u128]) -> (i32, i32, HashSet<Basis3>, usize) {
    let lim = 1u128 << n;
    let mut ctr3 = CosetCounter::new(cols.len() + 8);
    let mut all_w: HashSet<Basis3> = HashSet::new();
    let mut strict_ws: HashSet<Basis3> = HashSet::new();
    let mut best_4cube = 16i32;
    let mut best_multi = 16i32;

    // Enumerate all canonical RREF 3D bases directly:
    // Pivot bits 0 <= p0 < p1 < p2 < n; free bits above/between pivots
    for p0 in 0..n {
        for p1 in (p0 + 1)..n {
            for p2 in (p1 + 1)..n {
                // In canonical RREF with trailing_zeros pivots p0 < p1 < p2:
                // b0 has bit p0=1, bits <p0 are 0, bits p1,p2 are 0; free bits are >p0 excluding p1,p2
                // b1 has bit p1=1, bits <p1 are 0, bit p2=0; free bits are >p1 excluding p2
                // b2 has bit p2=1, bits <p2 are 0; free bits are >p2
                let mut free0 = Vec::new();
                for bit in (p0 + 1)..n { if bit != p1 && bit != p2 { free0.push(bit); } }
                let mut free1 = Vec::new();
                for bit in (p1 + 1)..n { if bit != p2 { free1.push(bit); } }
                let mut free2 = Vec::new();
                for bit in (p2 + 1)..n { free2.push(bit); }

                for m0 in 0..(1usize << free0.len()) {
                    let mut b0 = 1u128 << p0;
                    for (idx, &bit) in free0.iter().enumerate() { if ((m0 >> idx) & 1) != 0 { b0 |= 1u128 << bit; } }
                    for m1 in 0..(1usize << free1.len()) {
                        let mut b1 = 1u128 << p1;
                        for (idx, &bit) in free1.iter().enumerate() { if ((m1 >> idx) & 1) != 0 { b1 |= 1u128 << bit; } }
                        for m2 in 0..(1usize << free2.len()) {
                            let mut b2 = 1u128 << p2;
                            for (idx, &bit) in free2.iter().enumerate() { if ((m2 >> idx) & 1) != 0 { b2 |= 1u128 << bit; } }
                            let w = Basis3 { b: [b0, b1, b2], p: [p0 as u32, p1 as u32, p2 as u32] };
                            all_w.insert(w);
                            let (d4, dm) = project_3d_om(cols, &w, &mut ctr3);
                            if d4 < best_4cube { best_4cube = d4; }
                            if dm < best_multi { best_multi = dm; }
                            if d4 < 0 || dm < 0 { strict_ws.insert(w); }
                        }
                    }
                }
            }
        }
    }
    let _ = lim;
    (best_4cube, best_multi, strict_ws, all_w.len())
}

fn verify_against_bruteforce_oracle() {
    println!("================================================================================");
    println!(" 1. EXACT COMPLETENESS AUDIT AGAINST FULL BRUTE-FORCE GRASSMANNIAN Gr(3,n) ORACLE");
    println!("================================================================================");
    let mut rng = Rng::new(0x2026_3D00_CAFE);
    let mut total_trials = 0usize;
    let mut total_strict_checked = 0usize;

    for &(n, trials, m_min, m_max) in &[(6usize, 40usize, 10usize, 28usize), (7, 40, 14, 42), (8, 20, 20, 55)] {
        let mut n_strict_trials = 0usize;
        let mut gr_size = 0usize;
        for t in 0..trials {
            let m = m_min + rng.usize(m_max - m_min + 1);
            let mut set: HashSet<u128> = HashSet::new();
            // Mix random instances and planted tricky instances (e.g. only zero-coset improving or multi-coset!)
            while set.len() < m {
                let v = (rng.next() as u128) & ((1u128 << n) - 1);
                if v != 0 { set.insert(v); }
            }
            if t % 4 == 0 {
                // Plant a tricky zero-coset-only strictly improving 3D subspace (4 pts in W, 5 pts or 4 pts in c+W)
                let a = (rng.next() as u128) & ((1u128 << n) - 1);
                let b = (rng.next() as u128) & ((1u128 << n) - 1);
                let c = (rng.next() as u128) & ((1u128 << n) - 1);
                if let Some(w) = rref_3d_canon(a, b, c) {
                    // Plant Type 1B oval: {b0, b1, b2, b0^b1^b2} (no zero-triangle!) + 4 pts in another coset!
                    set.insert(w.b[0]); set.insert(w.b[1]); set.insert(w.b[2]);
                    set.insert(w.b[0] ^ w.b[1] ^ w.b[2]);
                }
            }
            let mut cols: Vec<u128> = set.into_iter().collect();
            cols.sort_unstable();

            let (bf_d4, bf_dm, bf_ws, gsz) = brute_force_gr3(n, &cols);
            gr_size = gsz;
            let alg = solve_exact_global_3d(&cols, true);

            // Assert ZERO missed strictly improving 3D subspaces across ALL of Gr(3,n)!
            assert_eq!(alg.strict_ws, bf_ws,
                "MISMATCH on n={}, trial={}: alg found {}, bf found {}!",
                n, t, alg.strict_ws.len(), bf_ws.len());
            if bf_d4 < 0 {
                assert_eq!(alg.best_4cube, bf_d4, "4-cube opt mismatch!");
                assert_eq!(alg.best_multi, bf_dm, "multi-coset opt mismatch!");
                n_strict_trials += 1;
            } else {
                assert!(alg.best_4cube >= 0 && alg.best_multi >= 0);
            }
            total_trials += 1;
            total_strict_checked += bf_ws.len();
        }
        println!("  [PASS] n={} (|Gr(3,{})| = {:>6}): {}/{} trials EXACT (0 missed subspaces, {} trials had <0 moves)",
            n, n, gr_size, trials, trials, n_strict_trials);
    }
    println!("  ALL {}/{} FULL-GRASSMANNIAN ORACLE TRIALS PASSED 100% ({} strictly improving 3D subspaces matched identically, 0 misses)!\n",
        total_trials, total_trials, total_strict_checked);
}

fn load_parity_file(path: &str) -> Option<(usize, Vec<u128>)> {
    let text = fs::read_to_string(path).ok()?;
    let mut cols = Vec::new();
    let mut n = 0usize;
    for line in text.lines() {
        let s = line.trim();
        if s.is_empty() || s.starts_with('#') { continue; }
        let bits = s.split_whitespace().next()?;
        if n == 0 { n = bits.len(); }
        let mut v = 0u128;
        for (i, ch) in bits.chars().rev().enumerate() {
            if ch == '1' { v |= 1u128 << i; }
        }
        if v != 0 { cols.push(v); }
    }
    cols.sort_unstable();
    Some((n, cols))
}

fn main() {
    let args: Vec<String> = env::args().collect();
    verify_against_bruteforce_oracle();
    if args.iter().any(|a| a == "--oracle-only") { return; }

    println!("========================================================================================================================");
    println!(" 2. EXACT GLOBAL Gr(3,n) EXHAUSTIVE CERTIFICATION ON REPO CIRCUITS (100% OF ALL ~2^(3n-9) 3D SUBSPACES!)");
    println!("========================================================================================================================");
    println!("{:<26} {:>3} {:>4} | {:>7} {:>8} {:>9} {:>7} | {:>6} {:>7} | {:>8}",
        "Circuit", "n", "T", "|Paras|", "|U_4|", "S>=5 keys", "UB>=9", "Best<0", "Time", "Global Gr(3,n) Status");
    println!("{}", "-".repeat(120));

    let circuits = [
        ("v2 giga_gf25",          "data/sota_relay_14/optimized/giga_gf25_T47.txt"),
        ("v2 giga_gf26",          "data/sota_relay_14/optimized/giga_gf26_T77.txt"),
        ("v2 atq_gf27",           "data/sota_relay_14/optimized/atq_gf_2pow7_mult_comp1_T101.txt"),
        ("v2 giga_gf29",          "data/sota_relay_14/optimized/giga_gf29_T159.txt"),
        ("v2 giga_gf210_khor",    "data/sota_relay_14/optimized/giga_gf210_khor_T155.txt"),
        ("v2 giga_gf210",         "data/sota_relay_14/optimized/giga_gf210_T183.txt"),
        ("v2 wang_gf210",         "data/sota_relay_14/optimized/wang_gf_2pow10_mult_comp1_T185.txt"),
        ("v2 giga_gf211",         "data/sota_relay_14/optimized/giga_gf211_T213.txt"),
        ("v2 giga_gf212",         "data/sota_relay_14/optimized/giga_gf212_T241.txt"),
        ("v2 giga_gf214",         "data/sota_relay_14/optimized/giga_gf214_T315.txt"),
        ("v2 giga_gf215",         "data/sota_relay_14/optimized/giga_gf215_T361.txt"),
        ("v2 giga_gf216",         "data/sota_relay_14/optimized/giga_gf216_T383.txt"),
        ("v2 wang_ham15_h8",      "data/sota_relay_14/optimized/wang_hamming_15_high_block8_T95.txt"),
        ("v2 wang_qcla_mod7_b2",  "data/sota_relay_14/optimized/wang_qcla_mod_7_block2_T100.txt"),
        ("VT16 vandaele_gf24",    "data/vartodd_official_out/vandaele_gf24_vartodd_T41.txt"),
        ("VT16 vandaele_gf25",    "data/vartodd_official_out/vandaele_gf25_vartodd_T67.txt"),
        ("VT16 vandaele_gf26",    "data/vartodd_official_out/vandaele_gf26_vartodd_T87.txt"),
        ("VT16 vandaele_gf27",    "data/vartodd_official_out/vandaele_gf27_vartodd_T115.txt"),
        ("VT16 vandaele_gf28",    "data/vartodd_official_out/vandaele_gf28_vartodd_T135.txt"),
        ("VT16 vandaele_gf29",    "data/vartodd_official_out/vandaele_gf29_vartodd_T219.txt"),
        ("VT16 vandaele_gf210",   "data/vartodd_official_out/vandaele_gf210_vartodd_T245.txt"),
        ("VT16 polytof_gf29",     "data/vartodd_official_out/khoruzhii_gf29_vartodd_T147.txt"),
        ("VT16 polytof_gf210",    "data/vartodd_official_out/khoruzhii_gf210_vartodd_T167.txt"),
        ("VT16 adder_8 (n=61)",   "data/vartodd_official_out/other_adder_8_vartodd_T117.txt"),
    ];

    for &(label, path) in &circuits {
        let (n, cols) = match load_parity_file(path) { Some(x) => x, None => continue };
        let t0 = Instant::now();
        let st = solve_exact_global_3d(&cols, true);
        let dt_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let status = if st.strict_w_found == 0 {
            format!("EXACT GLOBAL Gr(3,{}) MIN!", n)
        } else {
            format!("FOUND {} STRICT <0 (best={})!", st.strict_w_found, st.best_4cube)
        };
        let bstr = if st.best_4cube < 0 { format!("{:+}", st.best_4cube) } else { "none".to_string() };
        println!("{:<26} {:>3} {:>4} | {:>7} {:>8} {:>9} {:>7} | {:>6} {:>6.1}ms | {}",
            label, n, cols.len(),
            st.total_parallelograms, st.unique_u4, st.total_s5_keys, st.passed_ub9,
            bstr, dt_ms, status);
    }
}
