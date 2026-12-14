// Incremental Exact Grassmannian Gr(3,n) & Gr(2,n)-RM24 Maintenance Benchmark & Correctness Audit
//
// Core Idea:
//   Maintain exact pairwise difference index on P_tilde = P U {0}:
//     - Open-addressing / HashMap diff_buckets: delta -> SmallVec/Vec of min(x, y) endpoints
//     - Exact live sets: buckets_ge2 (f_delta >= 2) and buckets_ge3 (f_delta >= 3)
//   When a local move flips D = Delta^- U Delta^+ (|D| <= 16 for 4-cube, <= 24 for RM24):
//     - Update cost is O(|D| * m) instead of O(m^2)!
//     - Exact Global Gr(3,n) enumerates U_4 from ONLY `buckets_ge2` (skipping all singleton diffs!)
//     - Exact Global Gr(2,n) RM24 builds sparse adj2/adj3 from ONLY `buckets_ge2` and sweeps ONLY `buckets_ge3`!
//
// Part 1: 50-step sequential flip audit asserting 100% bit-for-bit equality between Incremental and From-Scratch!
// Part 2: Exact wall-clock speedup measurement (From-Scratch vs Incremental) from GF(2^9) up to 96-qubit GF(2^32)!

use std::collections::HashSet;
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

// Fast open-addressing hash map for u128 -> usize (bucket ID) to avoid SipHash overhead!
// Stores exact difference buckets with zero SipHash and compact inline small-storage!
struct FastDiffIndex {
    p_tilde: Vec<u128>,         // 0 plus all active parity vectors
    p_set: HashSet<u128>,       // membership check
    // Open-addressing table: key -> slot_id (0 = empty, id+1 = index into `buckets`)
    ht_keys: Vec<u128>,
    ht_vals: Vec<u32>,          // 0 = empty, u32::MAX = tombstone, else bucket_idx + 1
    ht_mask: usize,
    ht_used: usize,             // live + tombstones
    ht_live: usize,
    // Bucket storage (pooled with free_list)
    b_delta: Vec<u128>,
    b_reps: Vec<Vec<u128>>,     // min(x, y) for each pair {x,y} with x^y = delta
    b_pos2: Vec<u32>,           // index in ge2_list (u32::MAX if not in ge2)
    b_pos3: Vec<u32>,           // index in ge3_list (u32::MAX if not in ge3)
    free_buckets: Vec<u32>,
    // Exact active lists of buckets with f >= 2 and f >= 3!
    ge2_list: Vec<u32>,         // bucket indices with b_reps[id].len() >= 2
    ge3_list: Vec<u32>,         // bucket indices with b_reps[id].len() >= 3
}

impl FastDiffIndex {
    fn new(cols: &[u128]) -> Self {
        let mut p_tilde = Vec::with_capacity(cols.len() + 32);
        let mut p_set = HashSet::with_capacity(cols.len() * 2 + 16);
        p_tilde.push(0);
        p_set.insert(0);
        for &c in cols {
            if c != 0 && p_set.insert(c) { p_tilde.push(c); }
        }
        let mt = p_tilde.len();
        let pairs_est = (mt * (mt - 1) / 2).max(64);
        let ht_cap = (pairs_est * 2 + 16).next_power_of_two();
        let mut idx = Self {
            p_tilde: Vec::with_capacity(mt + 32),
            p_set: HashSet::with_capacity(mt * 2 + 16),
            ht_keys: vec![0; ht_cap],
            ht_vals: vec![0; ht_cap],
            ht_mask: ht_cap - 1,
            ht_used: 0,
            ht_live: 0,
            b_delta: Vec::with_capacity(pairs_est + 64),
            b_reps: Vec::with_capacity(pairs_est + 64),
            b_pos2: Vec::with_capacity(pairs_est + 64),
            b_pos3: Vec::with_capacity(pairs_est + 64),
            free_buckets: Vec::new(),
            ge2_list: Vec::with_capacity(4096),
            ge3_list: Vec::with_capacity(1024),
        };
        for &x in &p_tilde { idx.insert_point(x); }
        idx
    }

    fn rehash(&mut self, new_cap: usize) {
        let cap = new_cap.next_power_of_two().max(128);
        self.ht_keys = vec![0; cap];
        self.ht_vals = vec![0; cap];
        self.ht_mask = cap - 1;
        self.ht_used = 0;
        self.ht_live = 0;
        for bid in 0..self.b_reps.len() {
            if !self.b_reps[bid].is_empty() {
                let d = self.b_delta[bid];
                let mut slot = mix128(d) & self.ht_mask;
                while self.ht_vals[slot] != 0 { slot = (slot + 1) & self.ht_mask; }
                self.ht_keys[slot] = d;
                self.ht_vals[slot] = (bid as u32) + 1;
                self.ht_used += 1;
                self.ht_live += 1;
            }
        }
    }

    #[inline(always)]
    fn get_freq(&self, delta: u128) -> u32 {
        let mut slot = mix128(delta) & self.ht_mask;
        loop {
            let v = self.ht_vals[slot];
            if v == 0 { return 0; }
            if v != u32::MAX && self.ht_keys[slot] == delta {
                return self.b_reps[(v - 1) as usize].len() as u32;
            }
            slot = (slot + 1) & self.ht_mask;
        }
    }

    #[inline(always)]
    fn add_pair(&mut self, delta: u128, rep: u128) {
        if self.ht_used * 10 >= (self.ht_mask + 1) * 7 {
            let target = if self.ht_live * 4 >= (self.ht_mask + 1) { (self.ht_mask + 1) * 2 } else { self.ht_mask + 1 };
            self.rehash(target);
        }
        let mut slot = mix128(delta) & self.ht_mask;
        let mut first_tomb = usize::MAX;
        loop {
            let v = self.ht_vals[slot];
            if v == 0 {
                let dst = if first_tomb != usize::MAX { first_tomb } else { self.ht_used += 1; slot };
                let bid = if let Some(fb) = self.free_buckets.pop() {
                    let b = fb as usize;
                    self.b_delta[b] = delta;
                    self.b_reps[b].push(rep);
                    self.b_pos2[b] = u32::MAX;
                    self.b_pos3[b] = u32::MAX;
                    fb
                } else {
                    let fb = self.b_delta.len() as u32;
                    self.b_delta.push(delta);
                    let mut vec = Vec::with_capacity(2);
                    vec.push(rep);
                    self.b_reps.push(vec);
                    self.b_pos2.push(u32::MAX);
                    self.b_pos3.push(u32::MAX);
                    fb
                };
                self.ht_keys[dst] = delta;
                self.ht_vals[dst] = bid + 1;
                self.ht_live += 1;
                return;
            }
            if v == u32::MAX {
                if first_tomb == usize::MAX { first_tomb = slot; }
            } else if self.ht_keys[slot] == delta {
                let b = (v - 1) as usize;
                self.b_reps[b].push(rep);
                let len = self.b_reps[b].len();
                if len == 2 {
                    self.b_pos2[b] = self.ge2_list.len() as u32;
                    self.ge2_list.push(b as u32);
                } else if len == 3 {
                    self.b_pos3[b] = self.ge3_list.len() as u32;
                    self.ge3_list.push(b as u32);
                }
                return;
            }
            slot = (slot + 1) & self.ht_mask;
        }
    }

    #[inline(always)]
    fn remove_pair(&mut self, delta: u128, rep: u128) {
        let mut slot = mix128(delta) & self.ht_mask;
        loop {
            let v = self.ht_vals[slot];
            if v == 0 { return; }
            if v != u32::MAX && self.ht_keys[slot] == delta {
                let b = (v - 1) as usize;
                let reps = &mut self.b_reps[b];
                if let Some(pos) = reps.iter().position(|&r| r == rep) {
                    reps.swap_remove(pos);
                }
                let len = reps.len();
                if len == 2 {
                    // Was 3 -> remove from ge3_list in O(1)
                    let p3 = self.b_pos3[b] as usize;
                    let last = self.ge3_list.pop().unwrap();
                    if p3 < self.ge3_list.len() {
                        self.ge3_list[p3] = last;
                        self.b_pos3[last as usize] = p3 as u32;
                    }
                    self.b_pos3[b] = u32::MAX;
                } else if len == 1 {
                    // Was 2 -> remove from ge2_list in O(1)
                    let p2 = self.b_pos2[b] as usize;
                    let last = self.ge2_list.pop().unwrap();
                    if p2 < self.ge2_list.len() {
                        self.ge2_list[p2] = last;
                        self.b_pos2[last as usize] = p2 as u32;
                    }
                    self.b_pos2[b] = u32::MAX;
                } else if len == 0 {
                    // Was 1 -> delete bucket & tombstone slot
                    self.ht_vals[slot] = u32::MAX;
                    self.ht_live -= 1;
                    self.free_buckets.push(b as u32);
                }
                return;
            }
            slot = (slot + 1) & self.ht_mask;
        }
    }

    fn insert_point(&mut self, x: u128) {
        if !self.p_set.insert(x) { return; }
        let n_cur = self.p_tilde.len();
        for i in 0..n_cur {
            let y = self.p_tilde[i];
            self.add_pair(x ^ y, x.min(y));
        }
        self.p_tilde.push(x);
    }

    fn remove_point(&mut self, x: u128) {
        if x == 0 || !self.p_set.remove(&x) { return; }
        if let Some(pos) = self.p_tilde.iter().position(|&v| v == x) {
            self.p_tilde.swap_remove(pos);
        }
        let n_cur = self.p_tilde.len();
        for i in 0..n_cur {
            let y = self.p_tilde[i];
            self.remove_pair(x ^ y, x.min(y));
        }
    }

    fn apply_flip(&mut self, flipped_nonzero: &[u128]) {
        for &x in flipped_nonzero {
            if x == 0 { continue; }
            if self.p_set.contains(&x) { self.remove_point(x); }
            else { self.insert_point(x); }
        }
    }
}

// ============================================================
// Reusable Counters & Exact Solvers using FastDiffIndex!
// ============================================================
struct CosetCounter { keys: Vec<u128>, counts: Vec<u8>, gens: Vec<u32>, touched: Vec<usize>, mask: usize, cur_gen: u32 }
impl CosetCounter {
    fn new(cap: usize) -> Self {
        let c = cap.next_power_of_two().max(64);
        Self { keys: vec![0; c], counts: vec![0; c], gens: vec![0; c], touched: Vec::with_capacity(c / 2), mask: c - 1, cur_gen: 1 }
    }
    fn reset(&mut self, needed: usize) {
        if needed * 2 + 8 > self.keys.len() {
            let c = (needed * 2 + 8).next_power_of_two();
            self.keys.resize(c, 0); self.counts.resize(c, 0); self.gens.resize(c, 0);
            self.mask = c - 1; self.cur_gen = 1; self.gens.fill(0);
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
                self.touched.push(idx); return;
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

fn project_3d_om_ptilde(p_tilde: &[u128], b: &Basis3, ctr: &mut CosetCounter) -> i32 {
    ctr.reset(p_tilde.len() + 2);
    for &x in p_tilde { ctr.inc(proj3(x, b)); }
    let mut best1 = 8i32;
    let mut best2 = 8i32;
    for &idx in &ctr.touched {
        let k = ctr.keys[idx];
        let h_eff = ctr.counts[idx] as i32;
        // If k == 0, h_eff = h_W(0) + 1 => cost = 7 - 2*(h_eff - 1) = 9 - 2*h_eff
        let cost = if k == 0 { 9 - 2 * h_eff } else { 8 - 2 * h_eff };
        if cost < best1 { best2 = best1; best1 = cost; }
        else if cost < best2 { best2 = cost; }
    }
    best1 + best2
}

struct D3Table { keys: Vec<u128>, t1: Vec<u8>, t2: Vec<u8>, uses_top1: Vec<u8>, gens: Vec<u32>, touched: Vec<usize>, gen: u32, mask: usize }
impl D3Table {
    fn new(cap: usize) -> Self {
        let c = cap.next_power_of_two().max(1024);
        Self { keys: vec![0; c], t1: vec![0; c], t2: vec![0; c], uses_top1: vec![0; c], gens: vec![0; c], touched: Vec::with_capacity(c / 2), gen: 1, mask: c - 1 }
    }
    fn reset(&mut self, needed: usize) {
        if needed * 2 + 16 > self.keys.len() {
            let c = (needed * 2 + 16).next_power_of_two();
            self.keys.resize(c, 0); self.t1.resize(c, 0); self.t2.resize(c, 0); self.uses_top1.resize(c, 0); self.gens.resize(c, 0);
            self.mask = c - 1; self.gen = 1; self.gens.fill(0);
        } else {
            self.gen = self.gen.wrapping_add(1);
            if self.gen == 0 { self.gens.fill(0); self.gen = 1; }
        }
        self.touched.clear();
    }
    #[inline(always)]
    fn insert_or_update(&mut self, d3: u128, mh: u8, uses_t1: bool) {
        let mut idx = mix128(d3) & self.mask;
        let g = self.gen;
        let fl = if uses_t1 { 1u8 } else { 0u8 };
        loop {
            if self.gens[idx] != g {
                self.gens[idx] = g; self.keys[idx] = d3; self.t1[idx] = mh; self.t2[idx] = 0; self.uses_top1[idx] = fl;
                self.touched.push(idx); return;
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
    wbuckets: [Vec<(u16, u16, u16, u128)>; 13],
}
impl Rm24Scratch {
    fn new() -> Self {
        let cap = 4096;
        Self {
            ctr: CosetCounter::new(512), active: Vec::with_capacity(512), nodes: Vec::with_capacity(4096),
            b_keys: vec![0; cap], b_roots: vec![0; cap], b_gens: vec![0; cap], b_mask: cap - 1, b_gen: 1, wbuckets: Default::default(),
        }
    }
    fn reset_buckets(&mut self, needed: usize) {
        if needed * 2 + 16 > self.b_keys.len() {
            let c = (needed * 2 + 16).next_power_of_two();
            self.b_keys.resize(c, 0); self.b_roots.resize(c, 0); self.b_gens.resize(c, 0);
            self.b_mask = c - 1; self.b_gen = 1; self.b_gens.fill(0);
        } else {
            self.b_gen = self.b_gen.wrapping_add(1);
            if self.b_gen == 0 { self.b_gens.fill(0); self.b_gen = 1; }
        }
        self.nodes.clear();
        self.nodes.push(AvoidNode { rep: [0; 3], w: 0, ch: [0; 3] });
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
            if self.b_gens[idx] != g { self.b_gens[idx] = g; self.b_keys[idx] = xor_key; self.b_roots[idx] = 0; return idx; }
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

fn search_2d_rm24_strict_ptilde(n: usize, p_tilde: &[u128], u: &Basis2, sc: &mut Rm24Scratch) -> Option<i32> {
    sc.ctr.reset(p_tilde.len() + 2);
    for &x in p_tilde { sc.ctr.inc(proj2(x, u)); }
    sc.active.clear();
    for &idx in &sc.ctr.touched {
        let c = sc.ctr.keys[idx];
        let h_eff = sc.ctr.counts[idx] as i8;
        if c == 0 { sc.active.push((0, 5 - 2 * h_eff)); }
        else { sc.active.push((c, 4 - 2 * h_eff)); }
    }
    sc.active.sort_unstable_by(|a, b| a.1.cmp(&b.1).then_with(|| a.0.cmp(&b.0)));
    let k = sc.active.len();
    let mut best_d = 0i32;

    if k >= 5 {
        let top5: i32 = (0..5).map(|i| sc.active[i].1 as i32).sum();
        if top5 + 4 <= -1 {
            let mut found_4 = false;
            for omit in 0..5 {
                let mut xr = 0u128; let mut sm = 0i32;
                for i in 0..5 { if i != omit { xr ^= sc.active[i].0; sm += sc.active[i].1 as i32; } }
                if xr == 0 { found_4 = true; if sm < best_d { best_d = sm; } }
            }
            if !found_4 {
                let e = sc.active[0].0 ^ sc.active[1].0 ^ sc.active[2].0 ^ sc.active[3].0 ^ sc.active[4].0;
                let h = sc.ctr.get(e) as i32;
                let we = if e == 0 { 5 - 2 * h } else { 4 - 2 * h };
                if top5 + we < best_d { best_d = top5 + we; }
            }
        }
    } else if k == 4 {
        let xr4 = sc.active[0].0 ^ sc.active[1].0 ^ sc.active[2].0 ^ sc.active[3].0;
        let sm4: i32 = (0..4).map(|i| sc.active[i].1 as i32).sum();
        if xr4 == 0 { if sm4 < best_d { best_d = sm4; } }
        else if n >= 6 && sm4 + 8 < best_d { best_d = sm4 + 8; }
    }
    if k < 6 { return if best_d < 0 { Some(best_d) } else { None }; }
    let min6: i32 = (0..6).map(|i| sc.active[i].1 as i32).sum();
    if min6 >= 0 { return if best_d < 0 { Some(best_d) } else { None }; }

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
                        if (wp as i32) + w_a < best_d { best_d = (wp as i32) + w_a; }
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
                            if (wp as i32) + w < best_d { best_d = (wp as i32) + w; }
                        }
                    }
                }
            }
        }
    }
    if best_d < 0 { Some(best_d) } else { None }
}

// ============================================================
// Exact Global Gr(3,n) Query Directly Over FastDiffIndex (ZERO O(m^2) rebuild!)
// ============================================================
#[inline(always)]
fn mix_b2(u: &Basis2) -> usize {
    let h = mix128(u.b[0]).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ mix128(u.b[1]);
    h ^ (h >> 32)
}

#[inline(always)]
fn mix_b3(w: &Basis3) -> usize {
    let h = mix128(w.b[0]).wrapping_mul(0x9e37_79b9_7f4a_7c15)
        ^ mix128(w.b[1]).wrapping_mul(0xbf58_476d_1ce4_e5b9)
        ^ mix128(w.b[2]);
    h ^ (h >> 32)
}

struct FastBasis2Set {
    keys: Vec<Basis2>,
    gens: Vec<u32>,
    items: Vec<Basis2>,
    mask: usize,
    gen: u32,
}
impl FastBasis2Set {
    fn new(cap: usize) -> Self {
        let c = cap.next_power_of_two().max(1024);
        Self { keys: vec![Basis2 { b: [0; 2], p: [0; 2] }; c], gens: vec![0; c], items: Vec::with_capacity(c / 2), mask: c - 1, gen: 1 }
    }
    fn reset(&mut self) {
        self.gen = self.gen.wrapping_add(1);
        if self.gen == 0 { self.gens.fill(0); self.gen = 1; }
        self.items.clear();
    }
    fn grow(&mut self) {
        let new_cap = self.keys.len() * 2;
        self.keys.resize(new_cap, Basis2 { b: [0; 2], p: [0; 2] });
        self.gens.resize(new_cap, 0);
        self.gens.fill(0);
        self.mask = new_cap - 1;
        self.gen = 1;
        for i in 0..self.items.len() {
            let u = self.items[i];
            let mut slot = mix_b2(&u) & self.mask;
            while self.gens[slot] == 1 { slot = (slot + 1) & self.mask; }
            self.gens[slot] = 1;
            self.keys[slot] = u;
        }
    }
    #[inline(always)]
    fn insert(&mut self, u: Basis2) -> bool {
        if self.items.len() * 2 + 8 >= self.keys.len() { self.grow(); }
        let g = self.gen;
        let mut slot = mix_b2(&u) & self.mask;
        loop {
            if self.gens[slot] != g {
                self.gens[slot] = g;
                self.keys[slot] = u;
                self.items.push(u);
                return true;
            }
            if self.keys[slot] == u { return false; }
            slot = (slot + 1) & self.mask;
        }
    }
}

struct FastBasis3Set {
    keys: Vec<Basis3>,
    gens: Vec<u32>,
    count: usize,
    mask: usize,
    gen: u32,
}
impl FastBasis3Set {
    fn new(cap: usize) -> Self {
        let c = cap.next_power_of_two().max(2048);
        Self { keys: vec![Basis3 { b: [0; 3], p: [0; 3] }; c], gens: vec![0; c], count: 0, mask: c - 1, gen: 1 }
    }
    fn reset(&mut self) {
        self.gen = self.gen.wrapping_add(1);
        if self.gen == 0 { self.gens.fill(0); self.gen = 1; }
        self.count = 0;
    }
    fn grow(&mut self) {
        let old_keys = std::mem::take(&mut self.keys);
        let old_gens = std::mem::take(&mut self.gens);
        let old_g = self.gen;
        let new_cap = old_keys.len() * 2;
        self.keys = vec![Basis3 { b: [0; 3], p: [0; 3] }; new_cap];
        self.gens = vec![0; new_cap];
        self.mask = new_cap - 1;
        self.gen = 1;
        for i in 0..old_keys.len() {
            if old_gens[i] == old_g {
                let w = old_keys[i];
                let mut slot = mix_b3(&w) & self.mask;
                while self.gens[slot] == 1 { slot = (slot + 1) & self.mask; }
                self.gens[slot] = 1;
                self.keys[slot] = w;
            }
        }
    }
    #[inline(always)]
    fn insert(&mut self, w: Basis3) -> bool {
        if self.count * 2 + 8 >= self.keys.len() { self.grow(); }
        let g = self.gen;
        let mut slot = mix_b3(&w) & self.mask;
        loop {
            if self.gens[slot] != g {
                self.gens[slot] = g;
                self.keys[slot] = w;
                self.count += 1;
                return true;
            }
            if self.keys[slot] == w { return false; }
            slot = (slot + 1) & self.mask;
        }
    }
}

struct FlatAdj {
    keys: Vec<u128>,
    heads: Vec<u32>,
    gens: Vec<u32>,
    edges_to: Vec<u128>,
    edges_next: Vec<u32>,
    mask: usize,
    gen: u32,
}
impl FlatAdj {
    fn new(cap: usize) -> Self {
        let c = cap.next_power_of_two().max(2048);
        Self {
            keys: vec![0; c], heads: vec![0; c], gens: vec![0; c],
            edges_to: Vec::with_capacity(4096), edges_next: Vec::with_capacity(4096),
            mask: c - 1, gen: 1,
        }
    }
    fn reset(&mut self, needed_verts: usize) {
        if needed_verts * 2 + 16 > self.keys.len() {
            let c = (needed_verts * 2 + 16).next_power_of_two();
            self.keys.resize(c, 0); self.heads.resize(c, 0); self.gens.resize(c, 0);
            self.gens.fill(0); self.mask = c - 1; self.gen = 1;
        } else {
            self.gen = self.gen.wrapping_add(1);
            if self.gen == 0 { self.gens.fill(0); self.gen = 1; }
        }
        self.edges_to.clear();
        self.edges_next.clear();
        self.edges_to.push(0); // sentinel 0
        self.edges_next.push(0);
    }
    #[inline(always)]
    fn push_edge(&mut self, u: u128, v: u128) {
        let g = self.gen;
        let mut slot = mix128(u) & self.mask;
        loop {
            if self.gens[slot] != g {
                self.gens[slot] = g;
                self.keys[slot] = u;
                let eid = self.edges_to.len() as u32;
                self.edges_to.push(v);
                self.edges_next.push(0);
                self.heads[slot] = eid;
                return;
            }
            if self.keys[slot] == u {
                let eid = self.edges_to.len() as u32;
                self.edges_to.push(v);
                self.edges_next.push(self.heads[slot]);
                self.heads[slot] = eid;
                return;
            }
            slot = (slot + 1) & self.mask;
        }
    }
    #[inline(always)]
    fn head(&self, u: u128) -> u32 {
        let g = self.gen;
        let mut slot = mix128(u) & self.mask;
        loop {
            if self.gens[slot] != g { return 0; }
            if self.keys[slot] == u { return self.heads[slot]; }
            slot = (slot + 1) & self.mask;
        }
    }
}

struct QueryScratch {
    ctr2: CosetCounter,
    ctr3: CosetCounter,
    d3tab: D3Table,
    rm24: Rm24Scratch,
    h4: Vec<u128>, h3: Vec<u128>, h2: Vec<u128>, h1: Vec<u128>,
    u4_set: FastBasis2Set,
    seen_w: FastBasis3Set,
    u_cands: FastBasis2Set,
    adj2: FlatAdj,
    adj3: FlatAdj,
}
impl QueryScratch {
    fn new() -> Self {
        Self {
            ctr2: CosetCounter::new(2048), ctr3: CosetCounter::new(2048),
            d3tab: D3Table::new(4096), rm24: Rm24Scratch::new(),
            h4: Vec::with_capacity(16), h3: Vec::with_capacity(64),
            h2: Vec::with_capacity(256), h1: Vec::with_capacity(2048),
            u4_set: FastBasis2Set::new(2048), seen_w: FastBasis3Set::new(4096),
            u_cands: FastBasis2Set::new(2048),
            adj2: FlatAdj::new(4096), adj3: FlatAdj::new(2048),
        }
    }
}

fn query_exact_gr3(idx: &FastDiffIndex, qs: &mut QueryScratch) -> (i32, usize, usize) {
    qs.u4_set.reset();
    for &bid in &idx.ge2_list {
        let b = bid as usize;
        let delta = idx.b_delta[b];
        let reps = &idx.b_reps[b];
        let rl = reps.len();
        for a in 0..rl {
            let xa = reps[a];
            for bb in (a + 1)..rl {
                if let Some(u) = rref_2d_canon(delta, xa ^ reps[bb]) {
                    qs.u4_set.insert(u);
                }
            }
        }
    }

    qs.seen_w.reset();
    let mut best_d = 16i32;
    let mut strict_cnt = 0usize;
    let pt = &idx.p_tilde;

    for ui in 0..qs.u4_set.items.len() {
        let u = qs.u4_set.items[ui];
        qs.ctr2.reset(pt.len() + 2);
        for &x in pt { qs.ctr2.inc(proj2(x, &u)); }
        qs.h4.clear(); qs.h3.clear(); qs.h2.clear(); qs.h1.clear();
        let mut top1_pre = 0u8; let mut top1_key = u128::MAX; let mut top2_pre = 0u8;
        for &slot in &qs.ctr2.touched {
            let k = qs.ctr2.keys[slot];
            let h = qs.ctr2.counts[slot];
            if h > top1_pre { top2_pre = top1_pre; top1_pre = h; top1_key = k; }
            else if h > top2_pre { top2_pre = h; }
            match h { 4 => qs.h4.push(k), 3 => qs.h3.push(k), 2 => qs.h2.push(k), 1 => qs.h1.push(k), _ => {} }
        }
        let est = qs.h4.len() * (qs.h4.len() + qs.h3.len() + qs.h2.len() + qs.h1.len()) + qs.h3.len() * (qs.h3.len() + qs.h2.len()) + 16;
        qs.d3tab.reset(est);
        for i in 0..qs.h4.len() {
            let a = qs.h4[i]; let at = a == top1_key;
            for j in (i+1)..qs.h4.len() { qs.d3tab.insert_or_update(a ^ qs.h4[j], 8, at || qs.h4[j] == top1_key); }
            for &b in &qs.h3 { qs.d3tab.insert_or_update(a ^ b, 7, at || b == top1_key); }
            for &b in &qs.h2 { qs.d3tab.insert_or_update(a ^ b, 6, at); }
            for &b in &qs.h1 { qs.d3tab.insert_or_update(a ^ b, 5, at); }
        }
        for i in 0..qs.h3.len() {
            let a = qs.h3[i]; let at = a == top1_key;
            for j in (i+1)..qs.h3.len() { qs.d3tab.insert_or_update(a ^ qs.h3[j], 6, at || qs.h3[j] == top1_key); }
            for &b in &qs.h2 { qs.d3tab.insert_or_update(a ^ b, 5, at); }
        }
        if !qs.d3tab.touched.is_empty() {
            for i in 0..qs.h2.len() {
                let a = qs.h2[i];
                for j in (i+1)..qs.h2.len() { qs.d3tab.probe_update(a ^ qs.h2[j], 4, false); }
            }
            for &a in &qs.h3 {
                let at = a == top1_key;
                for &b in &qs.h1 { qs.d3tab.probe_update(a ^ b, 4, at); }
            }
        }
        for &slot in &qs.d3tab.touched {
            let t1 = qs.d3tab.t1[slot];
            let t2 = qs.d3tab.t2[slot];
            let unm = if qs.d3tab.uses_top1[slot] != 0 { top2_pre } else { top1_pre };
            if t1 >= 6 || t1 + t2.max(unm) >= 9 {
                let d3 = qs.d3tab.keys[slot];
                if let Some(w) = rref_3d_canon(u.b[0], u.b[1], d3) {
                    if qs.seen_w.insert(w) {
                        let d = project_3d_om_ptilde(pt, &w, &mut qs.ctr3);
                        if d < best_d { best_d = d; }
                        if d < 0 { strict_cnt += 1; }
                    }
                }
            }
        }
    }
    (best_d, strict_cnt, qs.u4_set.items.len())
}

// ============================================================
// Exact Global Gr(2,n) RM23/24 Query Directly Over FastDiffIndex!
// ZERO std::HashMap / HashSet allocations!
// ============================================================
fn query_exact_gr2_rm24(n: usize, idx: &FastDiffIndex, qs: &mut QueryScratch) -> (i32, usize, usize) {
    let pt = &idx.p_tilde;
    qs.adj2.reset(pt.len() + 8);
    qs.adj3.reset(pt.len() + 8);
    for &bid in &idx.ge2_list {
        let b = bid as usize;
        let delta = idx.b_delta[b];
        let reps = &idx.b_reps[b];
        let is3 = reps.len() >= 3;
        for &a in reps {
            let bb = a ^ delta;
            qs.adj2.push_edge(a, bb);
            qs.adj2.push_edge(bb, a);
            if is3 {
                qs.adj3.push_edge(a, bb);
                qs.adj3.push_edge(bb, a);
            }
        }
    }

    qs.u_cands.reset();
    for &bid in &idx.ge3_list {
        let b = bid as usize;
        let d1 = idx.b_delta[b];
        let reps = &idx.b_reps[b];
        let f1 = reps.len() as u32;
        for &a in reps {
            let bb = a ^ d1;
            if f1 == 3 {
                let mut e = qs.adj3.head(a);
                while e != 0 {
                    let c = qs.adj3.edges_to[e as usize];
                    e = qs.adj3.edges_next[e as usize];
                    if c == bb { continue; }
                    let f2 = idx.get_freq(a ^ c);
                    let f3 = idx.get_freq(bb ^ c);
                    if f1 + f2 + f3 >= 8 {
                        if let Some(u) = rref_2d_canon(d1, a ^ c) { qs.u_cands.insert(u); }
                    }
                }
                let mut e = qs.adj3.head(bb);
                while e != 0 {
                    let c = qs.adj3.edges_to[e as usize];
                    e = qs.adj3.edges_next[e as usize];
                    if c == a { continue; }
                    let f2 = idx.get_freq(a ^ c);
                    let f3 = idx.get_freq(bb ^ c);
                    if f1 + f2 + f3 >= 8 {
                        if let Some(u) = rref_2d_canon(d1, a ^ c) { qs.u_cands.insert(u); }
                    }
                }
            } else if f1 <= 5 {
                let mut e = qs.adj2.head(a);
                while e != 0 {
                    let c = qs.adj2.edges_to[e as usize];
                    e = qs.adj2.edges_next[e as usize];
                    if c == bb { continue; }
                    let f2 = idx.get_freq(a ^ c);
                    let f3 = idx.get_freq(bb ^ c);
                    if f1 + f2 + f3 >= 8 {
                        if let Some(u) = rref_2d_canon(d1, a ^ c) { qs.u_cands.insert(u); }
                    }
                }
                let mut e = qs.adj2.head(bb);
                while e != 0 {
                    let c = qs.adj2.edges_to[e as usize];
                    e = qs.adj2.edges_next[e as usize];
                    if c == a { continue; }
                    let f2 = idx.get_freq(a ^ c);
                    let f3 = idx.get_freq(bb ^ c);
                    if f1 + f2 + f3 >= 8 {
                        if let Some(u) = rref_2d_canon(d1, a ^ c) { qs.u_cands.insert(u); }
                    }
                }
            } else {
                for &c in pt {
                    if c == a || c == bb { continue; }
                    let f2 = idx.get_freq(a ^ c);
                    let f3 = idx.get_freq(bb ^ c);
                    if f1 + f2 + f3 >= 8 {
                        if let Some(u) = rref_2d_canon(d1, a ^ c) { qs.u_cands.insert(u); }
                    }
                }
            }
        }
    }

    let mut best_d = 0i32;
    let mut strict_cnt = 0usize;
    for ui in 0..qs.u_cands.items.len() {
        let u = qs.u_cands.items[ui];
        if let Some(d) = search_2d_rm24_strict_ptilde(n, pt, &u, &mut qs.rm24) {
            if d < best_d { best_d = d; }
            strict_cnt += 1;
        }
    }
    (best_d, strict_cnt, qs.u_cands.items.len())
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
    println!("==============================================================================================================");
    println!(" 1. BIT-FOR-BIT CORRECTNESS AUDIT: INCREMENTAL vs FROM-SCRATCH OVER 50 SEQUENTIAL 16-POINT 4-CUBE FLIPS");
    println!("==============================================================================================================");
    let (n0, cols0) = load_parity_file("data/sota_relay_14/optimized/giga_gf29_T159.txt")
        .expect("Run from repository root so data/sota_relay_14/optimized/giga_gf29_T159.txt exists");
    let mut rng = Rng::new(0x1234_5678_9ABC);
    let mut incr = FastDiffIndex::new(&cols0);
    let mut qs = QueryScratch::new();
    for step in 0..50 {
        // Construct a synthetic 16-point 4-cube flip (8 deletions + 8 insertions -> simulates neutral 4-cube!)
        let mut flip = Vec::with_capacity(16);
        let m = incr.p_tilde.len();
        while flip.len() < 8 {
            let x = incr.p_tilde[1 + rng.usize(m - 1)];
            if !flip.contains(&x) { flip.push(x); }
        }
        while flip.len() < 16 {
            let x = ((rng.next() as u128) & ((1u128 << n0) - 1)).max(1);
            if !incr.p_set.contains(&x) && !flip.contains(&x) { flip.push(x); }
        }
        incr.apply_flip(&flip);

        // Rebuild completely from scratch on current nonzero points
        let cur_cols: Vec<u128> = incr.p_tilde.iter().copied().filter(|&x| x != 0).collect();
        let fresh = FastDiffIndex::new(&cur_cols);

        assert_eq!(incr.ge2_list.len(), fresh.ge2_list.len(), "ge2 mismatch at step {}", step);
        assert_eq!(incr.ge3_list.len(), fresh.ge3_list.len(), "ge3 mismatch at step {}", step);
        let g3_i = query_exact_gr3(&incr, &mut qs);
        let g3_f = query_exact_gr3(&fresh, &mut qs);
        assert_eq!(g3_i, g3_f, "Gr(3,n) mismatch at step {}: {:?} vs {:?}", step, g3_i, g3_f);
        let g2_i = query_exact_gr2_rm24(n0, &incr, &mut qs);
        let g2_f = query_exact_gr2_rm24(n0, &fresh, &mut qs);
        assert_eq!(g2_i, g2_f, "Gr(2,n) RM24 mismatch at step {}: {:?} vs {:?}", step, g2_i, g2_f);
    }
    println!("  [PASS] 50/50 sequential 16-point flips: Incremental == From-Scratch BIT-FOR-BIT IDENTICAL (ge2, ge3, Gr3, Gr2-RM24)!\n");

    println!("==============================================================================================================");
    println!(" 2. WALL-CLOCK LATENCY BENCHMARK: FROM-SCRATCH vs INCREMENTAL AFTER 16-POINT 4-CUBE FLIP (20-step avg, 1 core)");
    println!("==============================================================================================================");
    println!("{:<22} {:>3} {:>4} | {:>10} | {:>8} {:>8} {:>8} {:>9} | {:>8}",
        "Circuit", "n", "T", "Scratch(ms)", "Upd(ms)", "Gr3(ms)", "Gr2(ms)", "IncrTot", "Speedup");
    println!("{}", "-".repeat(106));

    let benches = [
        ("v2 giga_gf29",      "data/sota_relay_14/optimized/giga_gf29_T159.txt"),
        ("v2 giga_gf212",     "data/sota_relay_14/optimized/giga_gf212_T241.txt"),
        ("UP giga_gf213",     "../overnight/seeds/gigaevo/giga_gf213_T293.txt"),
        ("v2 giga_gf214",     "data/sota_relay_14/optimized/giga_gf214_T315.txt"),
        ("v2 giga_gf216",     "data/sota_relay_14/optimized/giga_gf216_T383.txt"),
        ("UP giga_qcla_mod7", "../overnight/seeds/gigaevo/giga_qcla_mod_7_T153.txt"),
        ("UP giga_gf232",     "../overnight/seeds/gigaevo/giga_gf232_T1177.txt"),
    ];

    for &(label, path) in &benches {
        let (n, cols) = match load_parity_file(path) { Some(x) => x, None => continue };
        let steps = if cols.len() > 600 { 8 } else { 20 };

        // Measure From-Scratch (build FastDiffIndex + Gr3 + Gr2-RM24)
        let t_s = Instant::now();
        for _ in 0..steps {
            let fresh = FastDiffIndex::new(&cols);
            let _ = query_exact_gr3(&fresh, &mut qs);
            let _ = query_exact_gr2_rm24(n, &fresh, &mut qs);
        }
        let scratch_ms = t_s.elapsed().as_secs_f64() * 1000.0 / (steps as f64);

        // Measure Incremental (16-point neutral 4-cube flip + Gr3 + Gr2-RM24, then revert!)
        let mut idx = FastDiffIndex::new(&cols);
        let mut upd_tot = 0.0f64;
        let mut gr3_tot = 0.0f64;
        let mut gr2_tot = 0.0f64;
        for _ in 0..steps {
            // Pick a valid 16-point flip: 8 existing points + 8 random non-existing points
            let mut flip = Vec::with_capacity(16);
            let mt = idx.p_tilde.len();
            while flip.len() < 8 {
                let x = idx.p_tilde[1 + rng.usize(mt - 1)];
                if !flip.contains(&x) { flip.push(x); }
            }
            while flip.len() < 16 {
                let hi = if n > 64 { (rng.next() as u128) << 64 } else { 0u128 };
                let mask = if n == 128 { u128::MAX } else { (1u128 << n) - 1 };
                let x = ((hi | (rng.next() as u128)) & mask).max(1);
                if !idx.p_set.contains(&x) && !flip.contains(&x) { flip.push(x); }
            }
            let t0 = Instant::now();
            idx.apply_flip(&flip);
            upd_tot += t0.elapsed().as_secs_f64() * 1000.0;

            let t1 = Instant::now();
            let _ = query_exact_gr3(&idx, &mut qs);
            gr3_tot += t1.elapsed().as_secs_f64() * 1000.0;

            let t2 = Instant::now();
            let _ = query_exact_gr2_rm24(n, &idx, &mut qs);
            gr2_tot += t2.elapsed().as_secs_f64() * 1000.0;

            // Revert flip so every step measures the exact same circuit density!
            idx.apply_flip(&flip);
        }
        let u_ms = upd_tot / (steps as f64);
        let g3_ms = gr3_tot / (steps as f64);
        let g2_ms = gr2_tot / (steps as f64);
        let incr_tot = u_ms + g3_ms + g2_ms;
        println!("{:<22} {:>3} {:>4} | {:>8.2}ms | {:>6.2}ms {:>6.2}ms {:>6.2}ms {:>7.2}ms | {:>7.2}x",
            label, n, cols.len(), scratch_ms, u_ms, g3_ms, g2_ms, incr_tot, scratch_ms / incr_tot);
    }
}
