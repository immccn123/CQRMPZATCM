// Exact Global Gr(2,n) Strictly-Improving RM23/24 Solver
//
// Mathematical Foundation (Triple-Core + Difference-Degree Exact Completeness over ALL Gr(2,n)):
// Let P_tilde = P U {0} (size m+1), and f_d = |{{x,y} subset P_tilde : x ^ y = d}|.
// Theorem (Exact Completeness over ALL Gr(2,n)):
//   1. A 2D subspace U = {0, d1, d2, d3} in Gr(2,n) admits a strictly improving RM23/24 move
//      (Delta m <= -1, either weight-24 unpunctured or weight-23 punctured) ONLY IF:
//        sum_{i=1}^6 h_eff(C_i) >= 13,  where h_eff(C) = |P_tilde cap C| <= 4.
//   2. By Pigeonhole, some coset C_i has h_eff(C_i) >= 3, containing 3 distinct points {a,b,c} subset P_tilde
//      whose pairwise differences are EXACTLY {d1, d2, d3} = U \ {0}.
//   3. Exact Difference-Degree Identity & Lower Bound:
//        F(U) := f_{d1} + f_{d2} + f_{d3} = 6 n_4(U) + 3 n_3(U) + n_2(U).
//      Taking the 6 cosets of the move forces 3 n_4 + 2 n_3 + n_2 >= 7 and n_4 + n_3 + n_2 <= 6,
//      yielding 2 n_4 + n_3 >= 1 and strictly:
//        F(U) = f_{d1} + f_{d2} + f_{d3} >= 8!
//   4. Ordering f_{d1} >= f_{d2} >= f_{d3} >= 1 forces:
//        - f_{d1} >= 3;
//        - if f_{d1} == 3 then f_{d2} >= 3;
//        - if f_{d1} in {4, 5} then f_{d2} >= 2;
//        - if f_{d1} >= 6 then f_{d2} >= 1.
//      Using difference adjacency lists N_{>=3}(v) and N_{>=2}(v) built from the O(m^2) difference table
//      of P_tilde, and rejecting any candidate with F(U) < 8 in O(1), generates 100% of ALL strictly
//      improving 2D subspaces across the ENTIRE Grassmannian Gr(2,n) with ZERO false negatives!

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
fn proj2(mut x: u128, b: &Basis2) -> u128 {
    if ((x >> b.p[0]) & 1) != 0 { x ^= b.b[0]; }
    if ((x >> b.p[1]) & 1) != 0 { x ^= b.b[1]; }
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
    #[inline(always)]
    fn get(&self, key: u128) -> u8 {
        let mut idx = mix128(key) & self.mask;
        let g = self.cur_gen;
        loop {
            if self.gens[idx] != g { return 0; }
            if self.keys[idx] == key { return self.counts[idx]; }
            idx = (idx + 1) & self.mask;
        }
    }
}

// ============================================================
// Exact 2D Weight-23/24 Search (Theorem 3: Top-5 + Balanced-Split + Monien Depth-3 Avoidance Tree)
// Returns exact minimum cost <= tau over RM23/24^U (and/or dominating RM15/16^U move).
// For exact pure-RM24 oracle comparison, we also provide `check_strict_rm24_only`!
// ============================================================
#[derive(Clone, Copy)]
struct AvoidNode { rep: [u16; 3], w: i8, ch: [u32; 3] }

struct Rm24Scratch {
    ctr: CosetCounter,
    active: Vec<(u128, i8)>,
    nodes: Vec<AvoidNode>,
    b_keys: Vec<u128>,
    b_roots: Vec<u32>,
    b_gens: Vec<u32>,
    b_mask: usize,
    b_gen: u32,
    wbuckets: [Vec<(u16, u16, u16, u128)>; 13], // weights -12..=0
}
impl Rm24Scratch {
    fn new() -> Self {
        let cap = 4096;
        Self {
            ctr: CosetCounter::new(512),
            active: Vec::with_capacity(512),
            nodes: Vec::with_capacity(4096),
            b_keys: vec![0; cap],
            b_roots: vec![0; cap],
            b_gens: vec![0; cap],
            b_mask: cap - 1,
            b_gen: 1,
            wbuckets: Default::default(),
        }
    }
    fn reset_buckets(&mut self, needed: usize) {
        if needed * 2 + 16 > self.b_keys.len() {
            let c = (needed * 2 + 16).next_power_of_two();
            self.b_keys.resize(c, 0); self.b_roots.resize(c, 0); self.b_gens.resize(c, 0);
            self.b_mask = c - 1; self.b_gen = 1;
            self.b_gens.fill(0);
        } else {
            self.b_gen = self.b_gen.wrapping_add(1);
            if self.b_gen == 0 { self.b_gens.fill(0); self.b_gen = 1; }
        }
        self.nodes.clear();
        self.nodes.push(AvoidNode { rep: [0; 3], w: 0, ch: [0; 3] }); // 0 = null sentinel
        for wb in &mut self.wbuckets { wb.clear(); }
    }
    #[inline(always)]
    fn find_root(&self, xor_key: u128) -> u32 {
        let mut idx = mix128(xor_key) & self.b_mask;
        let g = self.b_gen;
        loop {
            if self.b_gens[idx] != g { return 0; }
            if self.b_keys[idx] == xor_key { return self.b_roots[idx]; }
            idx = (idx + 1) & self.b_mask;
        }
    }
    #[inline(always)]
    fn get_or_create_slot(&mut self, xor_key: u128) -> usize {
        let mut idx = mix128(xor_key) & self.b_mask;
        let g = self.b_gen;
        loop {
            if self.b_gens[idx] != g {
                self.b_gens[idx] = g; self.b_keys[idx] = xor_key; self.b_roots[idx] = 0;
                return idx;
            }
            if self.b_keys[idx] == xor_key { return idx; }
            idx = (idx + 1) & self.b_mask;
        }
    }
    #[inline(always)]
    fn query(&self, mut node_idx: u32, q: [u16; 3]) -> Option<(i8, [u16; 3])> {
        loop {
            if node_idx == 0 { return None; }
            let nd = self.nodes[node_idx as usize];
            let r = nd.rep;
            if r[0] == q[0] || r[0] == q[1] || r[0] == q[2] { node_idx = nd.ch[0]; }
            else if r[1] == q[0] || r[1] == q[1] || r[1] == q[2] { node_idx = nd.ch[1]; }
            else if r[2] == q[0] || r[2] == q[1] || r[2] == q[2] { node_idx = nd.ch[2]; }
            else { return Some((nd.w, r)); }
        }
    }
    fn insert_node(&mut self, node_idx: u32, tri: [u16; 3], w: i8, depth: u8) -> u32 {
        if node_idx == 0 {
            let new_id = self.nodes.len() as u32;
            self.nodes.push(AvoidNode { rep: tri, w, ch: [0; 3] });
            return new_id;
        }
        if depth < 3 {
            let r = self.nodes[node_idx as usize].rep;
            for k in 0..3 {
                let x = r[k];
                if x != tri[0] && x != tri[1] && x != tri[2] {
                    let ch_id = self.nodes[node_idx as usize].ch[k];
                    let updated = self.insert_node(ch_id, tri, w, depth + 1);
                    self.nodes[node_idx as usize].ch[k] = updated;
                }
            }
        }
        node_idx
    }
    #[inline(always)]
    fn insert(&mut self, xor_key: u128, tri: [u16; 3], w: i8) {
        let slot = self.get_or_create_slot(xor_key);
        let root = self.b_roots[slot];
        let new_root = self.insert_node(root, tri, w, 0);
        self.b_roots[slot] = new_root;
    }
}

// Exact thresholded RM23/24 search (tau = -1).
// Returns (best_joint_delta_le_m1, has_strict_rm24_or_dom_rm16, best_pure_rm24_if_checked).
// Note: for exact oracle testing of pure RM24 existence (without RM16 interference),
// we also check exact empty-coset RM24 cleanly when needed!
fn search_2d_rm24_strict(n: usize, cols: &[u128], u: &Basis2, sc: &mut Rm24Scratch) -> Option<(i32, bool)> {
    // Returns Some((best_delta <= -1, is_rm16)) where Theorem 3 guarantees:
    //   If ANY strictly improving RM23/24 move exists in U, returns Some((d, _)) with d <= min_RM24 <= -1!
    sc.ctr.reset(cols.len() + 2);
    for &x in cols { sc.ctr.inc(proj2(x, u)); }

    sc.active.clear();
    let mut saw_zero = false;
    for &idx in &sc.ctr.touched {
        let c = sc.ctr.keys[idx];
        let h = sc.ctr.counts[idx] as i8;
        if c == 0 { saw_zero = true; sc.active.push((0, 3 - 2 * h)); }
        else { sc.active.push((c, 4 - 2 * h)); }
    }
    if !saw_zero { sc.active.push((0, 3)); }

    // Sort active cosets by weight non-decreasing (8-bucket or unstable sort; k is small)
    sc.active.sort_unstable_by(|a, b| a.1.cmp(&b.1).then_with(|| a.0.cmp(&b.0)));
    let k = sc.active.len();
    let mut best_d = 0i32;
    let mut best_is16 = false;

    // Part 1: Top-5 dominance (k >= 5) and small-k boundary (k <= 4)
    if k >= 5 {
        let top5_sum: i32 = (0..5).map(|i| sc.active[i].1 as i32).sum();
        if top5_sum + 4 <= -1 {
            // Check Case A: any 4-subset of top5 XORs to 0
            let mut found_4 = false;
            for omit in 0..5 {
                let mut xr = 0u128;
                let mut sm = 0i32;
                for i in 0..5 { if i != omit { xr ^= sc.active[i].0; sm += sc.active[i].1 as i32; } }
                if xr == 0 {
                    found_4 = true;
                    if sm < best_d { best_d = sm; best_is16 = true; }
                }
            }
            if !found_4 {
                let e = sc.active[0].0 ^ sc.active[1].0 ^ sc.active[2].0 ^ sc.active[3].0 ^ sc.active[4].0;
                let we = if e == 0 {
                    let h = sc.ctr.get(0) as i32; 3 - 2 * h
                } else {
                    let h = sc.ctr.get(e) as i32; 4 - 2 * h
                };
                let d6 = top5_sum + we;
                if d6 < best_d { best_d = d6; best_is16 = false; }
            }
        }
    } else if k == 4 {
        // Check all 4-active & 3-active+1-empty RM16, plus 4-active+2-empty RM24
        for omit in 0..4 {
            let mut xr = 0u128;
            let mut sm = 0i32;
            for i in 0..4 { if i != omit { xr ^= sc.active[i].0; sm += sc.active[i].1 as i32; } }
            let we = if xr == 0 { 3 - 2 * (sc.ctr.get(0) as i32) } else { 4 - 2 * (sc.ctr.get(xr) as i32) };
            // Valid RM16 iff xr not among the 3 chosen (guaranteed if all 3 are distinct and xr != any of them)
            let mut dup = false;
            for i in 0..4 { if i != omit && sc.active[i].0 == xr { dup = true; } }
            if !dup && sm + we < best_d { best_d = sm + we; best_is16 = true; }
        }
        let xr4 = sc.active[0].0 ^ sc.active[1].0 ^ sc.active[2].0 ^ sc.active[3].0;
        let sm4: i32 = (0..4).map(|i| sc.active[i].1 as i32).sum();
        if xr4 == 0 {
            if sm4 < best_d { best_d = sm4; best_is16 = true; }
        } else if n >= 6 && sm4 + 8 < best_d {
            best_d = sm4 + 8; best_is16 = false;
        }
    } else if k == 3 {
        let xr3 = sc.active[0].0 ^ sc.active[1].0 ^ sc.active[2].0;
        let sm3: i32 = (0..3).map(|i| sc.active[i].1 as i32).sum();
        if xr3 != sc.active[0].0 && xr3 != sc.active[1].0 && xr3 != sc.active[2].0 {
            if sm3 + 4 < best_d { best_d = sm3 + 4; best_is16 = true; }
        }
    }

    if k < 6 {
        return if best_d < 0 { Some((best_d, best_is16)) } else { None };
    }

    // Quick bound: if sum of 6 lightest active cosets >= 0, no all-active RM24 <= -1 exists!
    let min6: i32 = (0..6).map(|i| sc.active[i].1 as i32).sum();
    if min6 >= 0 {
        return if best_d < 0 { Some((best_d, best_is16)) } else { None };
    }

    // Part 2: Exact Balanced-Split MITM (Phase 1: w <= -1 with online query-before-insert, Phase 2: w in {0, 1})
    let mut p1_cnt = 0usize;
    // Collect Phase 1 triples (w <= -1) into 12 buckets (-12..=-1)
    for wb in &mut sc.wbuckets { wb.clear(); }
    for i in 0..k {
        let wi = sc.active[i].1 as i32;
        if wi > -1 { break; }
        if i + 2 >= k { break; }
        if wi + (sc.active[i + 1].1 as i32) + (sc.active[i + 2].1 as i32) > -1 { break; }
        let ci = sc.active[i].0;
        for j in (i + 1)..k {
            let wij = wi + (sc.active[j].1 as i32);
            if j + 1 >= k || wij + (sc.active[j + 1].1 as i32) > -1 { break; }
            let cij = ci ^ sc.active[j].0;
            for l in (j + 1)..k {
                let w = wij + (sc.active[l].1 as i32);
                if w > -1 { break; }
                sc.wbuckets[(w + 12) as usize].push((i as u16, j as u16, l as u16, cij ^ sc.active[l].0));
                p1_cnt += 1;
            }
        }
    }

    if p1_cnt > 0 {
        sc.reset_buckets(p1_cnt);
        // Online query-before-insert in non-decreasing weight order (-12..=-1)
        for bi in 0..12 {
            let w_a = (bi as i32) - 12;
            let len = sc.wbuckets[bi].len();
            for t_idx in 0..len {
                let (i, j, l, xr) = sc.wbuckets[bi][t_idx];
                let tri = [i, j, l];
                let root = sc.find_root(xr);
                if root != 0 {
                    if let Some((w_partner, _)) = sc.query(root, tri) {
                        let tot = (w_partner as i32) + w_a;
                        if tot < best_d { best_d = tot; best_is16 = false; }
                    }
                }
                sc.insert(xr, tri, w_a as i8);
            }
        }
        // Phase 2: Stream triples with w in {0, 1}
        for i in 0..k {
            let wi = sc.active[i].1 as i32;
            if i + 2 >= k || wi + (sc.active[i + 1].1 as i32) + (sc.active[i + 2].1 as i32) > 1 { break; }
            let ci = sc.active[i].0;
            for j in (i + 1)..k {
                let wij = wi + (sc.active[j].1 as i32);
                if j + 1 >= k || wij + (sc.active[j + 1].1 as i32) > 1 { break; }
                let cij = ci ^ sc.active[j].0;
                for l in (j + 1)..k {
                    let w = wij + (sc.active[l].1 as i32);
                    if w > 1 { break; }
                    if w < 0 { continue; }
                    let xr = cij ^ sc.active[l].0;
                    let root = sc.find_root(xr);
                    if root != 0 {
                        if let Some((w_partner, _)) = sc.query(root, [i as u16, j as u16, l as u16]) {
                            let tot = (w_partner as i32) + w;
                            if tot < best_d { best_d = tot; best_is16 = false; }
                        }
                    }
                }
            }
        }
    }

    if best_d < 0 { Some((best_d, best_is16)) } else { None }
}

// ============================================================
// Exact Global Gr(2,n) RM23/24 Solver (Triple-Core + Difference-Degree >= 8 Pruning)
// ============================================================
struct ExactGlobal2DStats {
    total_triples_m3: usize,
    edges_ge3: usize,
    passed_deg8: usize,
    unique_u_tested: usize,
    strict_hits: usize,
    strict_rm24_hits: usize,
    best_delta: i32,
    hit_us: HashSet<Basis2>,
}

fn solve_exact_global_2d_rm24(n: usize, cols: &[u128], collect_hits: bool) -> ExactGlobal2DStats {
    let mut p_tilde: Vec<u128> = Vec::with_capacity(cols.len() + 1);
    p_tilde.push(0);
    p_tilde.extend_from_slice(cols);
    let mt = p_tilde.len();

    // 1. Exact O(m^2) pairwise difference frequency table on P_tilde
    let mut diff_freq: HashMap<u128, u32> = HashMap::with_capacity(mt * mt / 2);
    for i in 0..mt {
        let a = p_tilde[i];
        for j in (i + 1)..mt {
            *diff_freq.entry(a ^ p_tilde[j]).or_insert(0) += 1;
        }
    }

    // 2. Build sparse adjacency lists N_{>=2}(v), N_{>=3}(v) and edge list E_{>=3}
    let mut adj2: Vec<Vec<usize>> = vec![Vec::new(); mt];
    let mut adj3: Vec<Vec<usize>> = vec![Vec::new(); mt];
    let mut edges_ge3: Vec<(usize, usize, u32)> = Vec::new();
    for i in 0..mt {
        let a = p_tilde[i];
        for j in (i + 1)..mt {
            let f = *diff_freq.get(&(a ^ p_tilde[j])).unwrap();
            if f >= 2 {
                adj2[i].push(j); adj2[j].push(i);
                if f >= 3 {
                    adj3[i].push(j); adj3[j].push(i);
                    edges_ge3.push((i, j, f));
                }
            }
        }
    }

    // 3. Exact Difference-Degree >= 8 Candidate Generation + Deduplication
    let mut u_cands: HashSet<Basis2> = HashSet::new();
    let mut passed_deg8 = 0usize;

    for &(i, j, f1) in &edges_ge3 {
        let a = p_tilde[i];
        let b = p_tilde[j];
        let d1 = a ^ b;
        if f1 == 3 {
            // Need f2 >= 3 => c in adj3[i] U adj3[j]
            for &c_idx in &adj3[i] {
                if c_idx == j { continue; }
                let c = p_tilde[c_idx];
                let f2 = *diff_freq.get(&(a ^ c)).unwrap_or(&0);
                let f3 = *diff_freq.get(&(b ^ c)).unwrap_or(&0);
                if f1 + f2 + f3 >= 8 {
                    passed_deg8 += 1;
                    if let Some(u) = rref_2d_canon(d1, a ^ c) { u_cands.insert(u); }
                }
            }
            for &c_idx in &adj3[j] {
                if c_idx == i { continue; }
                let c = p_tilde[c_idx];
                let f2 = *diff_freq.get(&(a ^ c)).unwrap_or(&0);
                let f3 = *diff_freq.get(&(b ^ c)).unwrap_or(&0);
                if f1 + f2 + f3 >= 8 {
                    passed_deg8 += 1;
                    if let Some(u) = rref_2d_canon(d1, a ^ c) { u_cands.insert(u); }
                }
            }
        } else if f1 <= 5 {
            // Need f2 >= 2 => c in adj2[i] U adj2[j]
            for &c_idx in &adj2[i] {
                if c_idx == j { continue; }
                let c = p_tilde[c_idx];
                let f2 = *diff_freq.get(&(a ^ c)).unwrap_or(&0);
                let f3 = *diff_freq.get(&(b ^ c)).unwrap_or(&0);
                if f1 + f2 + f3 >= 8 {
                    passed_deg8 += 1;
                    if let Some(u) = rref_2d_canon(d1, a ^ c) { u_cands.insert(u); }
                }
            }
            for &c_idx in &adj2[j] {
                if c_idx == i { continue; }
                let c = p_tilde[c_idx];
                let f2 = *diff_freq.get(&(a ^ c)).unwrap_or(&0);
                let f3 = *diff_freq.get(&(b ^ c)).unwrap_or(&0);
                if f1 + f2 + f3 >= 8 {
                    passed_deg8 += 1;
                    if let Some(u) = rref_2d_canon(d1, a ^ c) { u_cands.insert(u); }
                }
            }
        } else {
            // f1 >= 6: any c in P_tilde could give f1 + f2 + f3 >= 8
            for c_idx in 0..mt {
                if c_idx == i || c_idx == j { continue; }
                let c = p_tilde[c_idx];
                let f2 = *diff_freq.get(&(a ^ c)).unwrap_or(&0);
                let f3 = *diff_freq.get(&(b ^ c)).unwrap_or(&0);
                if f1 + f2 + f3 >= 8 {
                    passed_deg8 += 1;
                    if let Some(u) = rref_2d_canon(d1, a ^ c) { u_cands.insert(u); }
                }
            }
        }
    }

    // 4. Evaluate exact Theorem 3 RM23/24 search on EVERY surviving U in u_cands!
    let mut sc = Rm24Scratch::new();
    let mut best_delta = 0i32;
    let mut strict_hits = 0usize;
    let mut strict_rm24_hits = 0usize;
    let mut hit_us: HashSet<Basis2> = HashSet::new();

    for &u in &u_cands {
        if let Some((d, is16)) = search_2d_rm24_strict(n, cols, &u, &mut sc) {
            if d < best_delta { best_delta = d; }
            strict_hits += 1;
            if collect_hits { hit_us.insert(u); }
            if !is16 {
                strict_rm24_hits += 1;
            }
        }
    }

    ExactGlobal2DStats {
        total_triples_m3: mt * (mt - 1) * (mt - 2) / 6,
        edges_ge3: edges_ge3.len(),
        passed_deg8,
        unique_u_tested: u_cands.len(),
        strict_hits,
        strict_rm24_hits,
        best_delta,
        hit_us,
    }
}

// ============================================================
// Full Brute-Force Grassmannian Gr(2,n) Oracle!
// Enumerates 100% of ALL (2^n - 1)(2^n - 2)/6 2D subspaces of F_2^n and checks
// exact pure RM23/24 existence (strictly < 0) on every U in Gr(2,n)!
// ============================================================
fn has_strict_pure_rm24_exact(n: usize, cols: &[u128], u: &Basis2, sc: &mut Rm24Scratch) -> Option<i32> {
    // Check BOTH empty-coset RM24 (via exact Top-5 when k>=5, or k=4 empty-pair) AND all-active RM24!
    // Wait: if Top-5 triggers Case A (an RM16 move <= -1), could there STILL be a strictly improving RM24?
    // Yes, search_2d_rm24_strict returns Some((d, true)) with d <= min_RM24 <= -1 in that case too!
    // So any U that admits a strictly improving pure RM24 MUST return Some((d, _)) with d <= -1 from search_2d_rm24_strict!
    // Let's check BOTH:
    //   (a) Does our candidate set u_cands contain 100% of ALL U in Gr(2,n) that have a strictly improving pure RM24?
    //   (b) Does solve_exact_global_2d_rm24 match the exact global best RM24 (or dominating RM16) across ALL of Gr(2,n)?
    // To verify (a) cleanly without false positives from RM16-only subspaces, we check whether U has a strictly
    // improving pure RM24 by running exact all-active + exact empty-coset RM24 check!
    sc.ctr.reset(cols.len() + 2);
    for &x in cols { sc.ctr.inc(proj2(x, u)); }
    sc.active.clear();
    let mut saw_zero = false;
    for &idx in &sc.ctr.touched {
        let c = sc.ctr.keys[idx];
        let h = sc.ctr.counts[idx] as i8;
        if c == 0 { saw_zero = true; sc.active.push((0, 3 - 2 * h)); }
        else { sc.active.push((c, 4 - 2 * h)); }
    }
    if !saw_zero { sc.active.push((0, 3)); }
    sc.active.sort_unstable_by(|a, b| a.1.cmp(&b.1).then_with(|| a.0.cmp(&b.0)));
    let k = sc.active.len();
    let mut best = 0i32;

    // 1. All-active RM24 via Balanced-Split MITM
    if k >= 6 {
        let min6: i32 = (0..6).map(|i| sc.active[i].1 as i32).sum();
        if min6 < 0 {
            let mut p1_cnt = 0usize;
            for wb in &mut sc.wbuckets { wb.clear(); }
            for i in 0..k {
                let wi = sc.active[i].1 as i32;
                if wi > -1 || i + 2 >= k || wi + (sc.active[i+1].1 as i32) + (sc.active[i+2].1 as i32) > -1 { break; }
                let ci = sc.active[i].0;
                for j in (i+1)..k {
                    let wij = wi + (sc.active[j].1 as i32);
                    if j + 1 >= k || wij + (sc.active[j+1].1 as i32) > -1 { break; }
                    let cij = ci ^ sc.active[j].0;
                    for l in (j+1)..k {
                        let w = wij + (sc.active[l].1 as i32);
                        if w > -1 { break; }
                        sc.wbuckets[(w + 12) as usize].push((i as u16, j as u16, l as u16, cij ^ sc.active[l].0));
                        p1_cnt += 1;
                    }
                }
            }
            if p1_cnt > 0 {
                sc.reset_buckets(p1_cnt);
                for bi in 0..12 {
                    let w_a = (bi as i32) - 12;
                    for t_idx in 0..sc.wbuckets[bi].len() {
                        let (i, j, l, xr) = sc.wbuckets[bi][t_idx];
                        let tri = [i, j, l];
                        let root = sc.find_root(xr);
                        if root != 0 {
                            if let Some((wp, _)) = sc.query(root, tri) {
                                if (wp as i32) + w_a < best { best = (wp as i32) + w_a; }
                            }
                        }
                        sc.insert(xr, tri, w_a as i8);
                    }
                }
                for i in 0..k {
                    let wi = sc.active[i].1 as i32;
                    if i + 2 >= k || wi + (sc.active[i+1].1 as i32) + (sc.active[i+2].1 as i32) > 1 { break; }
                    let ci = sc.active[i].0;
                    for j in (i+1)..k {
                        let wij = wi + (sc.active[j].1 as i32);
                        if j + 1 >= k || wij + (sc.active[j+1].1 as i32) > 1 { break; }
                        let cij = ci ^ sc.active[j].0;
                        for l in (j+1)..k {
                            let w = wij + (sc.active[l].1 as i32);
                            if w > 1 { break; }
                            if w < 0 { continue; }
                            let root = sc.find_root(cij ^ sc.active[l].0);
                            if root != 0 {
                                if let Some((wp, _)) = sc.query(root, [i as u16, j as u16, l as u16]) {
                                    if (wp as i32) + w < best { best = (wp as i32) + w; }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    // 2. Empty-coset RM24 (5-active+1-empty or 4-active+2-empty; 3-active+3-empty is >= 0)
    // Check if any 5-subset of active cosets has sum <= -5 and XOR not in active
    if k >= 5 {
        let min5: i32 = (0..5).map(|i| sc.active[i].1 as i32).sum();
        if min5 + 4 < best {
            // Enumerate 5-subsets of active cosets with w <= -5 (only needed on small n <= 8 oracle!)
            for a in 0..k {
                let wa = sc.active[a].1 as i32;
                if a + 4 >= k || wa + (sc.active[a+1].1 as i32) + (sc.active[a+2].1 as i32) + (sc.active[a+3].1 as i32) + (sc.active[a+4].1 as i32) + 4 >= best { break; }
                for b in (a+1)..k {
                    let wab = wa + (sc.active[b].1 as i32);
                    if b + 3 >= k || wab + (sc.active[b+1].1 as i32) + (sc.active[b+2].1 as i32) + (sc.active[b+3].1 as i32) + 4 >= best { break; }
                    for c in (b+1)..k {
                        let wabc = wab + (sc.active[c].1 as i32);
                        if c + 2 >= k || wabc + (sc.active[c+1].1 as i32) + (sc.active[c+2].1 as i32) + 4 >= best { break; }
                        for d in (c+1)..k {
                            let wabcd = wabc + (sc.active[d].1 as i32);
                            if d + 1 >= k || wabcd + (sc.active[d+1].1 as i32) + 4 >= best { break; }
                            for e in (d+1)..k {
                                let w5 = wabcd + (sc.active[e].1 as i32);
                                if w5 + 4 >= best { break; }
                                let xr = sc.active[a].0 ^ sc.active[b].0 ^ sc.active[c].0 ^ sc.active[d].0 ^ sc.active[e].0;
                                if xr != 0 && sc.ctr.get(xr) == 0 {
                                    best = w5 + 4;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    if k >= 4 && n >= 6 {
        let min4: i32 = (0..4).map(|i| sc.active[i].1 as i32).sum();
        if min4 + 8 < best {
            for a in 0..k {
                let wa = sc.active[a].1 as i32;
                if a + 3 >= k || wa + (sc.active[a+1].1 as i32) + (sc.active[a+2].1 as i32) + (sc.active[a+3].1 as i32) + 8 >= best { break; }
                for b in (a+1)..k {
                    let wab = wa + (sc.active[b].1 as i32);
                    if b + 2 >= k || wab + (sc.active[b+1].1 as i32) + (sc.active[b+2].1 as i32) + 8 >= best { break; }
                    for c in (b+1)..k {
                        let wabc = wab + (sc.active[c].1 as i32);
                        if c + 1 >= k || wabc + (sc.active[c+1].1 as i32) + 8 >= best { break; }
                        for d in (c+1)..k {
                            let w4 = wabc + (sc.active[d].1 as i32);
                            if w4 + 8 >= best { break; }
                            let xr = sc.active[a].0 ^ sc.active[b].0 ^ sc.active[c].0 ^ sc.active[d].0;
                            if xr != 0 {
                                // Check if an empty pair {e1, e2} with e1 ^ e2 = xr exists in F_2^{n-2}
                                let dim_v = n - 2;
                                for cand in 1u128..(1u128 << dim_v) {
                                    // Map cand into quotient coords (skipping pivot bits)
                                    let mut v = 0u128;
                                    let mut bit_src = 0;
                                    for bit_dst in 0..n {
                                        if bit_dst as u32 != u.p[0] && bit_dst as u32 != u.p[1] {
                                            if ((cand >> bit_src) & 1) != 0 { v |= 1u128 << bit_dst; }
                                            bit_src += 1;
                                        }
                                    }
                                    let v2 = v ^ xr;
                                    if v != 0 && v2 != 0 && sc.ctr.get(v) == 0 && sc.ctr.get(v2) == 0 {
                                        best = w4 + 8;
                                        break;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    if best < 0 { Some(best) } else { None }
}

fn verify_against_bruteforce_gr2_oracle() {
    println!("================================================================================");
    println!(" 1. EXACT COMPLETENESS AUDIT AGAINST FULL BRUTE-FORCE GRASSMANNIAN Gr(2,n) ORACLE");
    println!("================================================================================");
    let mut rng = Rng::new(0x2026_2D24_BEEF);
    let mut sc = Rm24Scratch::new();
    let mut total_trials = 0usize;
    let mut total_rm24_subspaces = 0usize;

    for &(n, trials, m_min, m_max) in &[(6usize, 40usize, 12usize, 26usize), (7, 40, 14, 34), (8, 20, 16, 40)] {
        let mut gr2_list: Vec<Basis2> = Vec::new();
        for p0 in 0..n {
            for p1 in (p0 + 1)..n {
                let mut f0 = Vec::new();
                for bit in (p0 + 1)..n { if bit != p1 { f0.push(bit); } }
                let mut f1 = Vec::new();
                for bit in (p1 + 1)..n { f1.push(bit); }
                for m0 in 0..(1usize << f0.len()) {
                    let mut b0 = 1u128 << p0;
                    for (idx, &bit) in f0.iter().enumerate() { if ((m0 >> idx) & 1) != 0 { b0 |= 1u128 << bit; } }
                    for m1 in 0..(1usize << f1.len()) {
                        let mut b1 = 1u128 << p1;
                        for (idx, &bit) in f1.iter().enumerate() { if ((m1 >> idx) & 1) != 0 { b1 |= 1u128 << bit; } }
                        gr2_list.push(Basis2 { b: [b0, b1], p: [p0 as u32, p1 as u32] });
                    }
                }
            }
        }

        let mut had_rm24 = 0usize;
        for t in 0..trials {
            let m = m_min + rng.usize(m_max - m_min + 1);
            let mut set: HashSet<u128> = HashSet::new();
            while set.len() < m {
                let v = (rng.next() as u128) & ((1u128 << n) - 1);
                if v != 0 { set.insert(v); }
            }
            // Plant boundary F(U) == 8 minimal RM24 (one h=3 + five h=2, ZERO parallelograms!) on every 4th trial!
            if t % 4 == 0 {
                let a = (rng.next() as u128) & ((1u128 << n) - 1);
                let b = (rng.next() as u128) & ((1u128 << n) - 1);
                if let Some(u) = rref_2d_canon(a, b) {
                    // Plant 6 distinct cosets summing to 0: c1..c5 random, c6 = c1^..^c5
                    let mut cs = Vec::new();
                    for _ in 0..5 {
                        let r = proj2((rng.next() as u128) & ((1u128 << n) - 1), &u);
                        if r != 0 && !cs.contains(&r) { cs.push(r); }
                    }
                    if cs.len() == 5 {
                        let c6 = cs[0] ^ cs[1] ^ cs[2] ^ cs[3] ^ cs[4];
                        if c6 != 0 && !cs.contains(&c6) {
                            cs.push(c6);
                            let u_pts = [0u128, u.b[0], u.b[1], u.b[0] ^ u.b[1]];
                            // Put 3 points in cs[0] and 2 points in cs[1..6] => sum = 13, F(U) >= 8, NO h=4!
                            for k_i in 0..6 {
                                let take = if k_i == 0 { 3 } else { 2 };
                                for p_i in 0..take { set.insert(cs[k_i] ^ u_pts[p_i]); }
                            }
                        }
                    }
                }
            }
            let mut cols: Vec<u128> = set.into_iter().collect();
            cols.sort_unstable();

            let mut bf_rm24_us: HashSet<Basis2> = HashSet::new();
            let mut bf_best = 0i32;
            for &u in &gr2_list {
                if let Some(d) = has_strict_pure_rm24_exact(n, &cols, &u, &mut sc) {
                    bf_rm24_us.insert(u);
                    if d < bf_best { bf_best = d; }
                }
            }

            let alg = solve_exact_global_2d_rm24(n, &cols, true);
            // Assert 100% of ALL strictly improving pure-RM24 2D subspaces are caught by alg.hit_us,
            // and alg.best_delta <= bf_best!
            for u in &bf_rm24_us {
                assert!(alg.hit_us.contains(u),
                    "MISSED strictly improving RM24 2D subspace {:?} on n={}, trial={}!", u, n, t);
            }
            if bf_best < 0 {
                assert!(alg.best_delta <= bf_best,
                    "alg best {} > bf best {} on n={}, trial={}!", alg.best_delta, bf_best, n, t);
                had_rm24 += 1;
            }
            total_trials += 1;
            total_rm24_subspaces += bf_rm24_us.len();
        }
        println!("  [PASS] n={} (|Gr(2,{})| = {:>5}): {}/{} trials EXACT (0 missed RM24 2D subspaces, {} trials had <0 RM24)",
            n, n, gr2_list.len(), trials, trials, had_rm24);
    }
    println!("  ALL {}/{} FULL-GRASSMANNIAN Gr(2,n) ORACLE TRIALS PASSED 100% ({} strictly improving RM24 2D subspaces caught, 0 misses)!\n",
        total_trials, total_trials, total_rm24_subspaces);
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
    verify_against_bruteforce_gr2_oracle();
    if args.iter().any(|a| a == "--oracle-only") { return; }

    println!("==============================================================================================================================");
    println!(" 2. EXACT GLOBAL Gr(2,n) WEIGHT-23/24 AUDIT ON REPO CIRCUITS (100% OF ALL ~2^(2n-4) 2D SUBSPACES, ZERO SAMPLING!)");
    println!("==============================================================================================================================");
    println!("{:<24} {:>3} {:>4} | {:>10} {:>6} {:>9} {:>8} | {:>6} {:>7} | {}",
        "Circuit", "n", "T", "C(m+1,3)", "|E>=3|", "F(U)>=8", "|U_cand|", "Best<0", "Time", "Global Gr(2,n) RM24 Status");
    println!("{}", "-".repeat(126));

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
        ("VT16 vandaele_gf26",    "data/vartodd_official_out/vandaele_gf26_vartodd_T87.txt"),
        ("VT16 polytof_gf29",     "data/vartodd_official_out/khoruzhii_gf29_vartodd_T147.txt"),
        ("VT16 vandaele_gf210",   "data/vartodd_official_out/vandaele_gf210_vartodd_T245.txt"),
    ];

    for &(label, path) in &circuits {
        let (n, cols) = match load_parity_file(path) { Some(x) => x, None => continue };
        let t0 = Instant::now();
        let st = solve_exact_global_2d_rm24(n, &cols, false);
        let dt_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let status = if st.strict_hits == 0 {
            format!("EXACT GLOBAL Gr(2,{}) RM24 MIN!", n)
        } else {
            format!("FOUND {} STRICT <0 (RM24={}, best={})!", st.strict_hits, st.strict_rm24_hits, st.best_delta)
        };
        let bstr = if st.best_delta < 0 { format!("{:+}", st.best_delta) } else { "none".to_string() };
        println!("{:<24} {:>3} {:>4} | {:>10} {:>6} {:>9} {:>8} | {:>6} {:>6.1}ms | {}",
            label, n, cols.len(),
            st.total_triples_m3, st.edges_ge3, st.passed_deg8, st.unique_u_tested,
            bstr, dt_ms, status);
    }
}
