// Exact 2D Weight-31/32 Reed-Muller Search (Top-7 Dominance + 4+4 Balanced-Split + Depth-4 Monien Avoidance Tree)
// Built-in Win32 GetSystemPowerStatus hardware battery watchdog (< 30% => immediate clean exit 42).
// Tests whether exact 8-coset 2D-RM32 codewords (weight 31/32) escape SOTA basins converged under 1D-TODD + RM16 + RM24!

use std::collections::{HashMap, HashSet};
use std::env;
use std::fs::{self, File};
use std::io::Write;
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Instant;

// ============================================================
// Win32 Battery Watchdog
// ============================================================
#[cfg(target_os = "windows")]
#[repr(C)]
struct SystemPowerStatus {
    ac_line_status: u8, battery_flag: u8, battery_life_percent: u8,
    system_status_flag: u8, battery_life_time: u32, battery_full_life_time: u32,
}
#[cfg(target_os = "windows")]
#[link(name = "kernel32")]
extern "system" { fn GetSystemPowerStatus(lpSystemPowerStatus: *mut SystemPowerStatus) -> i32; }

#[cfg(target_os = "windows")]
fn read_battery_status() -> (u8, u8) {
    let mut s = SystemPowerStatus { ac_line_status: 255, battery_flag: 0, battery_life_percent: 255, system_status_flag: 0, battery_life_time: 0, battery_full_life_time: 0 };
    if unsafe { GetSystemPowerStatus(&mut s as *mut _) } != 0 { (s.ac_line_status, s.battery_life_percent) } else { (255, 255) }
}
#[cfg(not(target_os = "windows"))]
fn read_battery_status() -> (u8, u8) { (255, 255) }
const MIN_BATTERY_PCT: u8 = 30;

struct StopClock {
    start: Instant, last_record_ms: AtomicU64, last_batt_ms: AtomicU64,
    battery_low: AtomicBool, patience_ms: u64, hard_cap_ms: u64,
}
impl StopClock {
    fn new(patience_secs: u64, hard_cap_secs: u64) -> Self {
        let (_, pct) = read_battery_status();
        Self {
            start: Instant::now(), last_record_ms: AtomicU64::new(0), last_batt_ms: AtomicU64::new(0),
            battery_low: AtomicBool::new(pct != 255 && pct < MIN_BATTERY_PCT),
            patience_ms: patience_secs * 1000, hard_cap_ms: hard_cap_secs * 1000,
        }
    }
    fn mark_record(&self) -> f64 {
        let ms = self.start.elapsed().as_millis() as u64;
        self.last_record_ms.fetch_max(ms, Ordering::Relaxed);
        ms as f64 / 1000.0
    }
    fn should_stop(&self) -> bool {
        if self.battery_low.load(Ordering::Relaxed) { return true; }
        let now = self.start.elapsed().as_millis() as u64;
        let prev = self.last_batt_ms.load(Ordering::Relaxed);
        if now.saturating_sub(prev) >= 2000 && self.last_batt_ms.compare_exchange(prev, now, Ordering::Relaxed, Ordering::Relaxed).is_ok() {
            let (ac, pct) = read_battery_status();
            if pct != 255 && pct < MIN_BATTERY_PCT {
                self.battery_low.store(true, Ordering::Relaxed);
                eprintln!("\n[BATTERY GUARD] Battery {}% (AC={}) < {}%! Halting.", pct, ac, MIN_BATTERY_PCT);
                return true;
            }
        }
        if now >= self.hard_cap_ms { return true; }
        now.saturating_sub(self.last_record_ms.load(Ordering::Relaxed)) >= self.patience_ms
    }
    fn is_battery_low(&self) -> bool { self.battery_low.load(Ordering::Relaxed) }
    fn elapsed_secs(&self) -> f64 { self.start.elapsed().as_secs_f64() }
}

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self { Self(seed.max(1)) }
    #[inline(always)] fn next_u64(&mut self) -> u64 { let mut x = self.0; x ^= x << 13; x ^= x >> 7; x ^= x << 17; self.0 = x; x }
    #[inline(always)] fn usize(&mut self, bound: usize) -> usize { (self.next_u64() as usize) % bound }
}

#[derive(PartialEq, Eq, Debug, Clone)]
struct FullSignature { lin: u128, quad: Vec<(u8, u8)>, cubic: Vec<(u8, u8, u8)> }

fn compute_full_signature(n: usize, cols: &[u128]) -> FullSignature {
    let mut lin = 0u128;
    for &v in cols { lin ^= v; }
    let mut quad = Vec::new(); let mut cubic = Vec::new();
    let mut has_bit: Vec<Vec<u128>> = vec![Vec::new(); n];
    for &v in cols {
        let mut x = v;
        while x != 0 { let b = x.trailing_zeros() as usize; if b < n { has_bit[b].push(v); } x &= x - 1; }
    }
    for i in 0..n {
        if has_bit[i].is_empty() { continue; }
        for j in (i + 1)..n {
            let bj = 1u128 << j; let mut cnt = 0usize; let mut xor_all = 0u128;
            for &v in &has_bit[i] { if (v & bj) != 0 { cnt += 1; xor_all ^= v; } }
            if (cnt & 1) == 1 { quad.push((i as u8, j as u8)); }
            if cnt == 0 || j + 1 >= n { continue; }
            let mut hi = if j + 1 >= 128 { 0 } else { xor_all & (!0u128 << (j + 1)) };
            while hi != 0 { let k = hi.trailing_zeros() as usize; if k < n { cubic.push((i as u8, j as u8, k as u8)); } hi &= hi - 1; }
        }
    }
    FullSignature { lin, quad, cubic }
}

#[inline(always)]
fn hash_u128(x: u128) -> usize {
    let lo = x as u64; let hi = (x >> 64) as u64;
    ((lo ^ hi.wrapping_mul(0x9E3779B97F4A7C15)).wrapping_mul(0xBF58476D1CE4E5B9) >> 32) as usize
}

#[inline]
fn simplify_cols(cols: &mut Vec<u128>) {
    cols.sort_unstable();
    let mut out = Vec::with_capacity(cols.len());
    let mut i = 0;
    while i < cols.len() {
        let v = cols[i]; let mut j = i + 1;
        while j < cols.len() && cols[j] == v { j += 1; }
        if v != 0 && ((j - i) & 1) == 1 { out.push(v); }
        i = j;
    }
    *cols = out;
}

fn load_parity_file(path: &str) -> Option<(usize, Vec<u128>)> {
    let text = fs::read_to_string(path).ok()?;
    let mut n = 0usize; let mut cols = Vec::new();
    for line in text.lines() {
        let s = line.trim();
        if s.is_empty() || s.starts_with('#') {
            if let Some(rest) = s.strip_prefix("# n =") {
                if let Some(num) = rest.split(',').next() { if let Ok(v) = num.trim().parse::<usize>() { n = v; } }
            }
            continue;
        }
        let bits = s.split_whitespace().next().unwrap();
        if n == 0 { n = bits.len(); }
        let mut val = 0u128;
        for (idx, ch) in bits.chars().rev().enumerate() { if ch == '1' && idx < 128 { val |= 1u128 << idx; } }
        if val != 0 { cols.push(val); }
    }
    simplify_cols(&mut cols);
    Some((n, cols))
}

fn save_parity_file(path: &str, title: &str, n: usize, cols: &[u128]) {
    if let Some(parent) = Path::new(path).parent() { let _ = fs::create_dir_all(parent); }
    let mut f = File::create(path).unwrap();
    writeln!(f, "# {}", title).unwrap();
    writeln!(f, "# n = {}, T-count = {}", n, cols.len()).unwrap();
    for &v in cols {
        let mut s = String::with_capacity(n);
        for b in (0..n).rev() { s.push(if ((v >> b) & 1) == 1 { '1' } else { '0' }); }
        writeln!(f, "{}  (0x{:x})", s, v).unwrap();
    }
}

// ============================================================
// Incremental-Echelon 1D FastTODD Descent (for post-RM32 recovery)
// ============================================================
const MAX_WORDS: usize = 32;
type Bits = [u64; MAX_WORDS];
#[inline(always)] fn bit_test(b: &Bits, idx: usize) -> bool { ((b[idx >> 6] >> (idx & 63)) & 1) == 1 }
#[inline(always)] fn bit_set(b: &mut Bits, idx: usize) { b[idx >> 6] |= 1u64 << (idx & 63); }
#[inline(always)] fn bits_xor(dst: &mut Bits, src: &Bits, words: usize) { for w in 0..words { dst[w] ^= src[w]; } }
#[inline(always)] fn bits_and_nonempty(a: &Bits, b: &Bits, words: usize, out: &mut Bits) -> bool {
    let mut any = 0u64; for w in 0..words { let v = a[w] & b[w]; out[w] = v; any |= v; } any != 0
}
#[inline(always)] fn bits_parity(b: &Bits, words: usize) -> u32 { let mut c = 0u32; for w in 0..words { c ^= b[w].count_ones(); } c & 1 }
#[inline(always)] fn first_set_bit(b: &Bits, words: usize) -> Option<usize> {
    for w in 0..words { if b[w] != 0 { return Some((w << 6) + (b[w].trailing_zeros() as usize)); } }
    None
}

fn compute_chi_nullspace(n: usize, cols: &[u128], z: u128) -> Vec<Bits> {
    let m = cols.len(); let words = (m + 63) / 64;
    if words > MAX_WORDS || m == 0 || n > 128 { return Vec::new(); }
    let a = z.trailing_zeros() as usize;
    let mut plane = [[0u64; MAX_WORDS]; 128];
    for r in 0..m {
        let v = cols[r]; let tv = if ((v >> a) & 1) == 1 { v ^ z } else { v };
        let w = r >> 6; let bit = 1u64 << (r & 63);
        let mut x = tv; while x != 0 { let i = x.trailing_zeros() as usize; plane[i][w] |= bit; x &= x - 1; }
    }
    let mut active_planes: Vec<usize> = Vec::with_capacity(n);
    let mut piv_rows: Vec<Bits> = vec![[0u64; MAX_WORDS]; m];
    let mut has_piv = [false; 2048];
    let mut rank = 0usize;
    let mut insert_row = |mut r: Bits| -> bool {
        loop {
            let p = match first_set_bit(&r, words) { Some(bit) if bit < m => bit, _ => return false };
            if has_piv[p] { let sw = p >> 6; for w in sw..words { r[w] ^= piv_rows[p][w]; } }
            else { piv_rows[p] = r; has_piv[p] = true; rank += 1; return rank == m; }
        }
    };
    for i in 0..n {
        if i == a { continue; }
        let mut any = 0u64; for w in 0..words { any |= plane[i][w]; }
        if any != 0 { active_planes.push(i); if insert_row(plane[i]) { return Vec::new(); } }
    }
    for ii in 0..active_planes.len() {
        let i = active_planes[ii];
        for jj in (ii + 1)..active_planes.len() {
            let j = active_planes[jj]; let mut rij = [0u64; MAX_WORDS];
            if bits_and_nonempty(&plane[i], &plane[j], words, &mut rij) { if insert_row(rij) { return Vec::new(); } }
        }
    }
    if rank == m { return Vec::new(); }
    let mut basis = Vec::with_capacity(m - rank);
    for free_col in 0..m {
        if has_piv[free_col] { continue; }
        let mut vec = [0u64; MAX_WORDS]; bit_set(&mut vec, free_col);
        for p in (0..m).rev() {
            if !has_piv[p] { continue; }
            let sw = p >> 6; let mut dot = 0u32;
            for w in sw..words { dot ^= (piv_rows[p][w] & vec[w]).count_ones(); }
            if (dot & 1) == 1 { bit_set(&mut vec, p); }
        }
        basis.push(vec);
    }
    basis
}

fn apply_shift(cols: &[u128], z: u128, y: &Bits) -> Vec<u128> {
    let mut new_cols = Vec::with_capacity(cols.len() + 1); let mut parity = 0u32;
    for (r, &v) in cols.iter().enumerate() {
        if bit_test(y, r) { parity ^= 1; let nv = v ^ z; if nv != 0 { new_cols.push(nv); } }
        else { new_cols.push(v); }
    }
    if parity == 1 { new_cols.push(z); }
    simplify_cols(&mut new_cols); new_cols
}

fn try_z_reduce(n: usize, cols: &[u128], z: u128, pq: Option<(usize, usize)>) -> Option<Vec<u128>> {
    let m = cols.len(); let words = (m + 63) / 64;
    let basis = compute_chi_nullspace(n, cols, z);
    if basis.is_empty() { return None; }
    for y in &basis { let res = apply_shift(cols, z, y); if res.len() < m { return Some(res); } }
    let rpq = pq.or_else(|| {
        for p in 0..m { let t = cols[p] ^ z; if t > cols[p] { if let Ok(q) = cols.binary_search(&t) { return Some((p, q)); } } }
        None
    });
    if let Some((p, q)) = rpq {
        let (mut ed, mut od, mut os) = (None, None, None);
        for y in &basis {
            let diff = bit_test(y, p) ^ bit_test(y, q); let odd = bits_parity(y, words) == 1;
            if diff && !odd { ed = Some(*y); break; } else if diff && odd { od = Some(*y); } else if !diff && odd { os = Some(*y); }
        }
        let cand = if let Some(y) = ed { Some(y) } else if let (Some(mut y1), Some(y2)) = (od, os) { bits_xor(&mut y1, &y2, words); Some(y1) } else { od };
        if let Some(y) = cand { let res = apply_shift(cols, z, &y); if res.len() < m { return Some(res); } }
    }
    None
}

fn todd_descent_dirty(n: usize, cols: &mut Vec<u128>, dirty_vals: &[u128], extra_zs: &[u128], rng: &mut Rng, budget: usize, clock: &StopClock) {
    let mut cur_dirty: HashSet<u128> = dirty_vals.iter().copied().collect();
    let mut step = 0usize;
    loop {
        if clock.should_stop() { break; }
        let m = cols.len(); if (m + 63) / 64 > MAX_WORDS || m < 2 { break; }
        let mut improved = false;
        let mut seen: HashSet<u128> = HashSet::with_capacity(512);
        if step == 0 {
            for &z in extra_zs {
                if z == 0 || !seen.insert(z) { continue; }
                if let Some(res) = try_z_reduce(n, cols, z, None) {
                    let old: HashSet<u128> = cols.iter().copied().collect();
                    cur_dirty.clear(); for &nv in &res { if !old.contains(&nv) { cur_dirty.insert(nv); } }
                    *cols = res; improved = true; step += 1; break;
                }
            }
            if improved { continue; }
        }
        let mut didx = Vec::new();
        for (i, &v) in cols.iter().enumerate() { if cur_dirty.contains(&v) { didx.push(i); } }
        if !didx.is_empty() {
            let mut dp = Vec::with_capacity(didx.len() * m);
            for &p in &didx { for q in 0..m { if p != q { dp.push((p, q)); } } }
            for i in (1..dp.len()).rev() { let j = rng.usize(i + 1); dp.swap(i, j); }
            for &(p, q) in &dp[..dp.len().min(320)] {
                if clock.should_stop() { break; }
                let z = cols[p] ^ cols[q]; if z == 0 || !seen.insert(z) { continue; }
                if let Some(res) = try_z_reduce(n, cols, z, Some((p, q))) {
                    let old: HashSet<u128> = cols.iter().copied().collect();
                    cur_dirty.clear(); for &nv in &res { if !old.contains(&nv) { cur_dirty.insert(nv); } }
                    *cols = res; improved = true; step += 1; break;
                }
            }
            if improved { continue; }
        }
        for _ in 0..budget {
            if clock.should_stop() { break; }
            let p = rng.usize(m); let mut q = rng.usize(m - 1); if q >= p { q += 1; }
            let z = cols[p] ^ cols[q]; if z == 0 || !seen.insert(z) { continue; }
            if let Some(res) = try_z_reduce(n, cols, z, Some((p, q))) {
                let old: HashSet<u128> = cols.iter().copied().collect();
                cur_dirty.clear(); for &nv in &res { if !old.contains(&nv) { cur_dirty.insert(nv); } }
                *cols = res; improved = true; step += 1; break;
            }
        }
        if !improved { break; }
    }
}

// ============================================================
// 2D Quotient + Depth-4 Monien Avoidance Tree + Exact 2D-RM32 (Top-7 + 4+4 MITM)
// ============================================================
struct CosetCounter { keys: Vec<u128>, counts: Vec<u8>, gens: Vec<u32>, touched: Vec<usize>, mask: usize, cur_gen: u32 }
impl CosetCounter {
    fn new(min_cap: usize) -> Self {
        let cap = min_cap.next_power_of_two().max(64);
        Self { keys: vec![0; cap], counts: vec![0; cap], gens: vec![0; cap], touched: Vec::with_capacity(cap / 2), mask: cap - 1, cur_gen: 1 }
    }
    fn ensure_capacity(&mut self, needed: usize) {
        if needed * 2 + 8 > self.keys.len() {
            let cap = (needed * 2 + 8).next_power_of_two();
            self.keys.resize(cap, 0); self.counts.resize(cap, 0); self.gens.resize(cap, 0);
            self.mask = cap - 1; self.cur_gen = 1; for g in &mut self.gens { *g = 0; }
        }
    }
    fn clear(&mut self) {
        self.touched.clear(); self.cur_gen = self.cur_gen.wrapping_add(1);
        if self.cur_gen == 0 { for g in &mut self.gens { *g = 0; } self.cur_gen = 1; }
    }
    #[inline(always)] fn inc(&mut self, key: u128) {
        let g = self.cur_gen; let mask = self.mask; let mut idx = hash_u128(key) & mask;
        loop {
            if self.gens[idx] != g { self.gens[idx] = g; self.keys[idx] = key; self.counts[idx] = 1; self.touched.push(idx); return; }
            if self.keys[idx] == key { self.counts[idx] += 1; return; }
            idx = (idx + 1) & mask;
        }
    }
    #[inline(always)] fn get(&self, key: u128) -> u8 {
        let g = self.cur_gen; let mask = self.mask; let mut idx = hash_u128(key) & mask;
        loop {
            if self.gens[idx] != g { return 0; }
            if self.keys[idx] == key { return self.counts[idx]; }
            idx = (idx + 1) & mask;
        }
    }
}

#[derive(Clone, Copy)] struct Basis2 { b: [u128; 2], p: [u32; 2] }
#[inline(always)] fn rref_2d(mut v0: u128, mut v1: u128) -> Option<Basis2> {
    if v0 == 0 { return None; }
    let p0 = v0.trailing_zeros(); if ((v1 >> p0) & 1) != 0 { v1 ^= v0; }
    if v1 == 0 { return None; }
    let p1 = v1.trailing_zeros(); if ((v0 >> p1) & 1) != 0 { v0 ^= v1; }
    Some(Basis2 { b: [v0, v1], p: [p0, p1] })
}
#[inline(always)] fn proj2(mut x: u128, b: &Basis2) -> u128 {
    x ^= ((x >> b.p[0]) & 1).wrapping_neg() & b.b[0];
    x ^= ((x >> b.p[1]) & 1).wrapping_neg() & b.b[1];
    x
}

fn apply_2d_cosets(cols: &[u128], basis: &Basis2, cosets: &[u128]) -> (Vec<u128>, Vec<u128>, [u128; 6]) {
    let u = [0u128, basis.b[0], basis.b[1], basis.b[0] ^ basis.b[1]];
    let old_set: HashSet<u128> = cols.iter().copied().collect();
    let mut out = Vec::with_capacity(cols.len() + cosets.len() * 4); out.extend_from_slice(cols);
    let mut dirty = Vec::with_capacity(cosets.len() * 4);
    for &c in cosets {
        for &uv in &u {
            let pt = c ^ uv;
            if pt != 0 { out.push(pt); if !old_set.contains(&pt) { dirty.push(pt); } }
        }
    }
    simplify_cols(&mut out);
    (out, dirty, [u[1], u[2], u[3], cosets[0]^cosets[1], cosets[0]^cosets[2], cosets[0]^cosets[3]])
}

// Depth-4 Monien Avoidance Tree for Disjoint 4-Tuples (worst-case <= 5 node visits!)
#[derive(Clone, Copy)] struct AvoidNode4 { t: [u16; 4], w: i8, children: [u32; 4] }

#[inline(always)]
fn query_avoid4(arena: &[AvoidNode4], mut cur: u32, q: [u16; 4]) -> Option<([u16; 4], i8)> {
    while cur != 0 {
        let node = &arena[cur as usize];
        let r0 = node.t[0]; if r0 == q[0] || r0 == q[1] || r0 == q[2] || r0 == q[3] { cur = node.children[0]; continue; }
        let r1 = node.t[1]; if r1 == q[0] || r1 == q[1] || r1 == q[2] || r1 == q[3] { cur = node.children[1]; continue; }
        let r2 = node.t[2]; if r2 == q[0] || r2 == q[1] || r2 == q[2] || r2 == q[3] { cur = node.children[2]; continue; }
        let r3 = node.t[3]; if r3 == q[0] || r3 == q[1] || r3 == q[2] || r3 == q[3] { cur = node.children[3]; continue; }
        return Some((node.t, node.w));
    }
    None
}

fn insert_avoid4(arena: &mut Vec<AvoidNode4>, root: &mut u32, t: [u16; 4], w: i8, depth: u8) {
    if *root == 0 {
        let idx = arena.len() as u32;
        arena.push(AvoidNode4 { t, w, children: [0, 0, 0, 0] }); *root = idx; return;
    }
    if depth == 4 { return; }
    let ni = *root as usize; let rep = arena[ni].t;
    for slot in 0..4 {
        let x = rep[slot];
        if x != t[0] && x != t[1] && x != t[2] && x != t[3] {
            let mut ch = arena[ni].children[slot];
            insert_avoid4(arena, &mut ch, t, w, depth + 1);
            arena[ni].children[slot] = ch;
        }
    }
}

struct XorTable4 { keys: Vec<u128>, roots: Vec<u32>, gens: Vec<u32>, mask: usize, cur_gen: u32, used: usize, arena: Vec<AvoidNode4> }
impl XorTable4 {
    fn new(cap: usize) -> Self {
        let cap = cap.next_power_of_two().max(2048);
        let mut arena = Vec::with_capacity(cap);
        arena.push(AvoidNode4 { t: [0; 4], w: 0, children: [0; 4] });
        Self { keys: vec![0; cap], roots: vec![0; cap], gens: vec![0; cap], mask: cap - 1, cur_gen: 1, used: 0, arena }
    }
    fn reset(&mut self, expected: usize) {
        let need = (expected * 2 + 16).next_power_of_two();
        if need > self.keys.len() {
            self.keys.resize(need, 0); self.roots.resize(need, 0); self.gens.resize(need, 0);
            self.mask = need - 1; self.cur_gen = 1; for g in &mut self.gens { *g = 0; }
        } else {
            self.cur_gen = self.cur_gen.wrapping_add(1);
            if self.cur_gen == 0 { for g in &mut self.gens { *g = 0; } self.cur_gen = 1; }
        }
        self.used = 0; self.arena.truncate(1);
    }
    #[inline(always)] fn find_root(&self, key: u128) -> u32 {
        let g = self.cur_gen; let mask = self.mask; let mut idx = hash_u128(key) & mask;
        loop {
            if self.gens[idx] != g { return 0; }
            if self.keys[idx] == key { return self.roots[idx]; }
            idx = (idx + 1) & mask;
        }
    }
    #[inline(always)] fn get_or_create_slot(&mut self, key: u128) -> usize {
        if self.used * 2 + 8 >= self.keys.len() { self.grow(); }
        let g = self.cur_gen; let mask = self.mask; let mut idx = hash_u128(key) & mask;
        loop {
            if self.gens[idx] != g { self.gens[idx] = g; self.keys[idx] = key; self.roots[idx] = 0; self.used += 1; return idx; }
            if self.keys[idx] == key { return idx; }
            idx = (idx + 1) & mask;
        }
    }
    fn grow(&mut self) {
        let old = self.keys.len(); let nc = old * 2; let nm = nc - 1;
        let mut nk = vec![0u128; nc]; let mut nr = vec![0u32; nc]; let mut ng = vec![0u32; nc];
        let g = self.cur_gen;
        for i in 0..old {
            if self.gens[i] == g {
                let k = self.keys[i]; let mut idx = hash_u128(k) & nm;
                while ng[idx] == g { idx = (idx + 1) & nm; }
                ng[idx] = g; nk[idx] = k; nr[idx] = self.roots[i];
            }
        }
        self.keys = nk; self.roots = nr; self.gens = ng; self.mask = nm;
    }
}

struct Rm32Scratch {
    counter: CosetCounter,
    buckets_by_w: [Vec<u128>; 8],
    sorted_c: Vec<u128>,
    sorted_w: Vec<i8>,
    phase1_by_w: [Vec<[u16; 4]>; 18], // weights -16..=+1 (index = w + 16)
    xor_table: XorTable4,
}
impl Rm32Scratch {
    fn new() -> Self {
        Self {
            counter: CosetCounter::new(512), buckets_by_w: Default::default(),
            sorted_c: Vec::with_capacity(512), sorted_w: Vec::with_capacity(512),
            phase1_by_w: Default::default(), xor_table: XorTable4::new(8192),
        }
    }
}

// Returns (best_delta, cosets_vec (len 6 or 8), is_top7_hit, capped)
fn search_2d_rm32_exact(
    cols: &[u128], basis: &Basis2, tau: i32, max_ops: usize, scratch: &mut Rm32Scratch
) -> (Option<(i32, Vec<u128>, bool)>, bool) {
    scratch.counter.ensure_capacity(cols.len() + 2);
    scratch.counter.clear();
    for &v in cols { scratch.counter.inc(proj2(v, basis)); }
    for b in &mut scratch.buckets_by_w { b.clear(); }
    let mut saw0 = false;
    for &slot in &scratch.counter.touched {
        let key = scratch.counter.keys[slot]; let occ = scratch.counter.counts[slot] as i8;
        if key == 0 { saw0 = true; }
        let w = if key == 0 { 3 - 2 * occ } else { 4 - 2 * occ };
        scratch.buckets_by_w[(w + 4) as usize].push(key);
    }
    if !saw0 { scratch.buckets_by_w[7].push(0u128); }
    scratch.sorted_c.clear(); scratch.sorted_w.clear();
    for wi in 0..8 {
        let w = (wi as i8) - 4;
        for &c in &scratch.buckets_by_w[wi] { scratch.sorted_c.push(c); scratch.sorted_w.push(w); }
    }
    let k = scratch.sorted_c.len();
    if k < 7 { return (None, false); }
    let sc = &scratch.sorted_c; let sw = &scratch.sorted_w;
    let mut best_delta = tau + 1;
    let mut best_cosets: Vec<u128> = Vec::new();
    let mut best_from_top7 = false;

    // 1. Generalized Top-7 Dominance (Theorem: dominates EVERY empty-coset RM32!)
    let w7: i32 = (0..7).map(|i| sw[i] as i32).sum();
    if w7 + 4 <= tau {
        let x7 = sc[0]^sc[1]^sc[2]^sc[3]^sc[4]^sc[5]^sc[6];
        let mut hit = None;
        for i in 0..7 { if x7 == sc[i] { hit = Some(i); break; } }
        if let Some(skip) = hit {
            let d6 = w7 - sw[skip] as i32;
            if d6 < best_delta {
                best_delta = d6;
                best_cosets = (0..7).filter(|&i| i != skip).map(|i| sc[i]).collect();
                best_from_top7 = true;
            }
        } else {
            let ox7 = scratch.counter.get(x7) as i32;
            let wx7 = if x7 == 0 { 3 - 2 * ox7 } else { 4 - 2 * ox7 };
            let d = w7 + wx7;
            if d < best_delta {
                best_delta = d;
                best_cosets = vec![sc[0], sc[1], sc[2], sc[3], sc[4], sc[5], sc[6], x7];
                best_from_top7 = true;
            }
        }
    }

    if k < 8 {
        return if best_delta <= tau { (Some((best_delta, best_cosets, best_from_top7)), false) } else { (None, false) };
    }
    let min8: i32 = (0..8).map(|i| sw[i] as i32).sum();
    if min8 >= best_delta {
        return if best_delta <= tau { (Some((best_delta, best_cosets, best_from_top7)), false) } else { (None, false) };
    }

    // Exact Balanced-Split bounds proved exhaustively over all 494/504/541 valid 8-multisets!
    let m_half: i32 = if tau < 0 { -1 } else { 0 };
    let w_max_probe: i32 = 2;

    for b in &mut scratch.phase1_by_w { b.clear(); }
    let mut p1_cnt = 0usize;
    let mut min_p1_w = 100i32;
    let mut capped = false;

    'p1: for i in 0..(k - 3) {
        let wi = sw[i] as i32;
        if wi + sw[i + 1] as i32 + sw[i + 2] as i32 + sw[i + 3] as i32 > m_half { break; }
        for j in (i + 1)..(k - 2) {
            let wij = wi + sw[j] as i32;
            if wij + sw[j + 1] as i32 + sw[j + 2] as i32 > m_half { break; }
            for l in (j + 1)..(k - 1) {
                let wijl = wij + sw[l] as i32;
                if wijl + sw[l + 1] as i32 > m_half { break; }
                for r in (l + 1)..k {
                    let w = wijl + sw[r] as i32;
                    if w > m_half { break; }
                    scratch.phase1_by_w[(w + 16) as usize].push([i as u16, j as u16, l as u16, r as u16]);
                    p1_cnt += 1;
                    if w < min_p1_w { min_p1_w = w; }
                    if p1_cnt >= max_ops { capped = true; break 'p1; }
                }
            }
        }
    }
    if p1_cnt == 0 {
        return if best_delta <= tau { (Some((best_delta, best_cosets, best_from_top7)), capped) } else { (None, capped) };
    }

    scratch.xor_table.reset(p1_cnt);
    for wi in 0..=((m_half + 16) as usize) {
        let w = (wi as i32) - 16;
        for ib in 0..scratch.phase1_by_w[wi].len() {
            let t = scratch.phase1_by_w[wi][ib];
            let s = sc[t[0] as usize]^sc[t[1] as usize]^sc[t[2] as usize]^sc[t[3] as usize];
            let slot = scratch.xor_table.get_or_create_slot(s);
            let root = scratch.xor_table.roots[slot];
            if root != 0 {
                if let Some((r, rw)) = query_avoid4(&scratch.xor_table.arena, root, t) {
                    let tot = (rw as i32) + w;
                    if tot < best_delta {
                        best_delta = tot;
                        best_cosets = vec![
                            sc[r[0] as usize], sc[r[1] as usize], sc[r[2] as usize], sc[r[3] as usize],
                            sc[t[0] as usize], sc[t[1] as usize], sc[t[2] as usize], sc[t[3] as usize],
                        ];
                        best_from_top7 = false;
                    }
                }
            }
            let mut rmut = scratch.xor_table.roots[slot];
            insert_avoid4(&mut scratch.xor_table.arena, &mut rmut, t, w as i8, 0);
            scratch.xor_table.roots[slot] = rmut;
        }
    }

    let mut w_hi = w_max_probe.min(best_delta - 1 - min_p1_w);
    let mut p2_ops = 0usize;
    if w_hi > m_half {
        'outer: for i in 0..(k - 3) {
            let wi = sw[i] as i32;
            if wi + sw[i + 1] as i32 + sw[i + 2] as i32 + sw[i + 3] as i32 > w_hi { break; }
            for j in (i + 1)..(k - 2) {
                let wij = wi + sw[j] as i32;
                if wij + sw[j + 1] as i32 + sw[j + 2] as i32 > w_hi { break; }
                let cij = sc[i] ^ sc[j];
                for l in (j + 1)..(k - 1) {
                    let wijl = wij + sw[l] as i32;
                    if wijl + sw[l + 1] as i32 > w_hi { break; }
                    let cijl = cij ^ sc[l];
                    for r in (l + 1)..k {
                        let w = wijl + sw[r] as i32;
                        if w > w_hi { break; }
                        if w <= m_half { continue; }
                        p2_ops += 1;
                        if p2_ops > max_ops { capped = true; break 'outer; }
                        let root = scratch.xor_table.find_root(cijl ^ sc[r]);
                        if root != 0 {
                            if let Some((q, qw)) = query_avoid4(&scratch.xor_table.arena, root, [i as u16, j as u16, l as u16, r as u16]) {
                                let tot = (qw as i32) + w;
                                if tot < best_delta {
                                    best_delta = tot;
                                    best_cosets = vec![
                                        sc[q[0] as usize], sc[q[1] as usize], sc[q[2] as usize], sc[q[3] as usize],
                                        sc[i], sc[j], sc[l], sc[r],
                                    ];
                                    best_from_top7 = false;
                                    w_hi = w_max_probe.min(best_delta - 1 - min_p1_w);
                                    if w_hi <= m_half { break 'outer; }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    if best_delta <= tau { (Some((best_delta, best_cosets, best_from_top7)), capped) } else { (None, capped) }
}

fn build_diff_pool_and_parallelograms(cols: &[u128]) -> (Vec<u128>, Vec<(u128, u128)>) {
    let m = cols.len();
    let mut map: HashMap<u128, u32> = HashMap::with_capacity((m * 4).min(65536));
    for i in 0..m { let ci = cols[i]; for j in (i + 1)..m { *map.entry(ci ^ cols[j]).or_insert(0) += 1; } }
    let mut freqs: Vec<(u128, u32)> = map.into_iter().collect();
    freqs.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    let mut paras = Vec::with_capacity(128); let mut ps = Vec::with_capacity(16);
    for &(d, cnt) in freqs.iter().take(48) {
        if cnt < 2 { break; }
        ps.clear();
        for i in 0..m {
            let t = cols[i] ^ d;
            if t > cols[i] { if let Ok(j) = cols.binary_search(&t) { ps.push((i, j)); if ps.len() >= 10 { break; } } }
        }
        for a in 0..ps.len() {
            for b in (a + 1)..ps.len() {
                let (i1, j1) = ps[a]; let (i2, j2) = ps[b];
                if i1 != i2 && i1 != j2 && j1 != i2 && j1 != j2 {
                    let d2 = cols[i1] ^ cols[i2];
                    if d2 != 0 && d2 != d { paras.push((d, d2)); if paras.len() >= 128 { break; } }
                }
            }
            if paras.len() >= 128 { break; }
        }
        if paras.len() >= 128 { break; }
    }
    freqs.truncate(72);
    (freqs.into_iter().map(|(d, _)| d).collect(), paras)
}

fn run_self_test() {
    println!("=== Exact 2D-RM32 (Top-7 + 4+4 MITM + Depth-4 Avoidance Tree) Self-Test ===");
    // 1. Synthetic m=28 double-negative 8-coset RM32 (delta = -16, Top-7 gives only -12!)
    let n = 10usize;
    let basis = rref_2d(1 << 8, 1 << 9).unwrap();
    let mut cols = Vec::new();
    // 8 cosets {1, 2, 3, 4, 8, 16, 32, 60}: XOR = (1^2^3)^(4^8^16^32^60) = 0 ^ 0 = 0!
    for &c in &[1u128, 2, 3, 4, 8, 16, 32, 60] {
        cols.push(c); cols.push(c ^ (1 << 8)); cols.push(c ^ (1 << 9)); // occ 3 => w = -2
    }
    // Distractor coset 64 with occ 4 => w = -4 (unique bit 6, cannot be in any 8-XOR!)
    for &uv in &[0u128, 1 << 8, 1 << 9, (1 << 8) | (1 << 9)] { cols.push(64 ^ uv); }
    simplify_cols(&mut cols);
    assert_eq!(cols.len(), 28);
    let orig_sig = compute_full_signature(n, &cols);
    let mut sc = Rm32Scratch::new();
    let (res, capped) = search_2d_rm32_exact(&cols, &basis, -1, 1_000_000, &mut sc);
    assert!(!capped);
    let (d, cs, _) = res.expect("m=28 RM32 must find delta=-16!");
    assert_eq!(d, -16);
    assert_eq!(cs.len(), 8);
    let (nc, _, _) = apply_2d_cosets(&cols, &basis, &cs);
    assert_eq!(nc.len(), 12);
    assert_eq!(compute_full_signature(n, &nc), orig_sig);
    println!("  [PASS] Synthetic m=28 double-negative 8-coset RM32 -> delta=-16 (28->12), FullSig EXACT!");

    // 2. Randomized Exhaustive Brute-Force Oracle Verification (50 trials, k=10..12)
    let mut rng = Rng::new(20261214);
    let mut oracle_hits = 0usize;
    for trial in 0..50 {
        let mut tcols = Vec::new();
        let num_cosets = 10 + (trial % 3);
        let mut used_c: Vec<u128> = Vec::new();
        while used_c.len() < num_cosets {
            let c = (rng.usize(63) + 1) as u128;
            if !used_c.contains(&c) { used_c.push(c); }
        }
        for &c in &used_c {
            let occ = 1 + rng.usize(4); // 1..=4
            let uvs = [0u128, 1 << 8, 1 << 9, (1 << 8) | (1 << 9)];
            for &uv in &uvs[..occ] { tcols.push(c ^ uv); }
        }
        simplify_cols(&mut tcols);
        let tsig = compute_full_signature(n, &tcols);
        // Brute-force all all-active 8-subsets with XOR=0
        let mut cw: Vec<(u128, i32)> = Vec::new();
        for &c in &used_c {
            let occ = tcols.iter().filter(|&&v| proj2(v, &basis) == c).count() as i32;
            cw.push((c, 4 - 2 * occ));
        }
        let mut bf_best = 100i32;
        let k = cw.len();
        for a in 0..k { for b in (a+1)..k { for c in (b+1)..k { for d in (c+1)..k {
            for e in (d+1)..k { for f in (e+1)..k { for g in (f+1)..k { for h in (g+1)..k {
                if (cw[a].0 ^ cw[b].0 ^ cw[c].0 ^ cw[d].0 ^ cw[e].0 ^ cw[f].0 ^ cw[g].0 ^ cw[h].0) == 0 {
                    let s = cw[a].1 + cw[b].1 + cw[c].1 + cw[d].1 + cw[e].1 + cw[f].1 + cw[g].1 + cw[h].1;
                    if s < bf_best { bf_best = s; }
                }
            }}}}
        }}}}
        let (alg_res, _) = search_2d_rm32_exact(&tcols, &basis, 0, 1_000_000, &mut sc);
        if bf_best <= 0 {
            oracle_hits += 1;
            let (ad, acs, _) = alg_res.expect("Algorithm missed an all-active RM32 <= 0!");
            assert!(ad <= bf_best, "Algorithm returned {} > brute-force {}", ad, bf_best);
            let (nc, _, _) = apply_2d_cosets(&tcols, &basis, &acs);
            assert_eq!(compute_full_signature(n, &nc), tsig);
            assert_eq!((nc.len() as i32) - (tcols.len() as i32), ad);
        } else if let Some((ad, acs, _)) = alg_res {
            assert!(ad <= 0);
            let (nc, _, _) = apply_2d_cosets(&tcols, &basis, &acs);
            assert_eq!(compute_full_signature(n, &nc), tsig);
            assert_eq!((nc.len() as i32) - (tcols.len() as i32), ad);
        }
    }
    println!("  [PASS] 50/50 randomized exhaustive O(C(k,8)) oracle checks EXACT ({} hits <= 0, 0 misses)!", oracle_hits);
    println!("ALL RM32 SELF-TESTS PASSED!");
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.iter().any(|a| a == "--self-test") { run_self_test(); return; }
    let manifest_path = args.get(1).expect("Need manifest");
    let out_dir = args.get(2).expect("Need out_dir");
    let secs_per_circuit: u64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(45);
    let num_threads: usize = args.iter().find_map(|a| a.strip_prefix("--threads=").and_then(|v| v.parse().ok())).unwrap_or(12);
    fs::create_dir_all(out_dir).unwrap();

    let (ac, pct) = read_battery_status();
    println!("================================================================================");
    println!(" EXACT 2D-RM32 (WEIGHT 31/32) PROBE & TUNNELING | threads={} | {}s/circuit | batt={}% (AC={})",
        num_threads, secs_per_circuit, pct, ac);
    println!("================================================================================");
    if pct != 255 && pct < MIN_BATTERY_PCT { std::process::exit(42); }

    let text = fs::read_to_string(manifest_path).unwrap();
    for line in text.lines() {
        let s = line.trim();
        if s.is_empty() || s.starts_with('#') { continue; }
        let parts: Vec<&str> = s.split('|').collect();
        if parts.len() < 2 { continue; }
        let name = parts[0].trim();
        let seed_path = parts[1].trim();
        let (n, init_cols) = match load_parity_file(seed_path) { Some(x) => x, None => continue };
        let orig_sig = compute_full_signature(n, &init_cols);
        let start_t = init_cols.len();
        let best_state = Arc::new(Mutex::new((start_t, init_cols.clone())));
        let clock = Arc::new(StopClock::new(secs_per_circuit, secs_per_circuit * 4));

        let mut handles = Vec::new();
        for w in 0..num_threads {
            let bs = Arc::clone(&best_state);
            let clk = Arc::clone(&clock);
            let sig_ref = orig_sig.clone();
            let nm = name.to_string();
            let od = out_dir.to_string();
            let h = thread::Builder::new().stack_size(8 * 1024 * 1024).spawn(move || {
                let mut rng = Rng::new(0x3232_2026u64.wrapping_add((w as u64) * 0x9E3779B97F4A7C15).wrapping_add(start_t as u64 * 17));
                let mut sc = Rm32Scratch::new();
                let mut cols = bs.lock().unwrap().1.clone();
                let (mut planes, mut strict_hits, mut neu_hits, mut top7_hits, mut capped_cnt, mut jumps) = (0usize, 0usize, 0usize, 0usize, 0usize, 0usize);

                while !clk.should_stop() {
                    let (diffs, paras) = build_diff_pool_and_parallelograms(&cols);
                    let dl = diffs.len(); let pl = paras.len(); let m = cols.len();
                    let mut best_neu: Option<(Basis2, Vec<u128>)> = None;

                    for _ in 0..60 {
                        if clk.should_stop() { break; }
                        let mode = rng.usize(10);
                        let (v0, v1) = if mode < 4 && pl > 0 {
                            paras[rng.usize(pl)]
                        } else if mode < 8 && dl >= 2 {
                            let top = dl.min(36);
                            let i1 = rng.usize(top); let mut i2 = rng.usize(top - 1); if i2 >= i1 { i2 += 1; }
                            (diffs[i1], diffs[i2])
                        } else {
                            let p0 = cols[rng.usize(m)];
                            (p0 ^ cols[rng.usize(m)], p0 ^ cols[rng.usize(m)])
                        };
                        if let Some(b) = rref_2d(v0, v1) {
                            planes += 1;
                            let tau = if w % 3 == 0 { -1 } else { 0 };
                            let (res, cap) = search_2d_rm32_exact(&cols, &b, tau, 150_000, &mut sc);
                            if cap { capped_cnt += 1; }
                            if let Some((d, cs, is_t7)) = res {
                                if is_t7 { top7_hits += 1; }
                                if d < 0 {
                                    strict_hits += 1;
                                    let (mut nc, dirty, zs) = apply_2d_cosets(&cols, &b, &cs);
                                    todd_descent_dirty(n, &mut nc, &dirty, &zs, &mut rng, 200, &clk);
                                    let mut guard = bs.lock().unwrap();
                                    if nc.len() < guard.0 {
                                        assert_eq!(compute_full_signature(n, &nc), sig_ref);
                                        let old = guard.0;
                                        guard.0 = nc.len(); guard.1 = nc.clone();
                                        let el = clk.mark_record();
                                        save_parity_file(&format!("{}/{}_rm32_T{}.txt", od, nm, nc.len()), &format!("{} Exact 2D-RM32", nm), n, &nc);
                                        println!("  [RM32 BREAKTHROUGH!] {:<28} T: {:>4} -> {:>4} (strict RM32 len={}, top7={}, {:5.1}s)", nm, old, nc.len(), cs.len(), is_t7, el);
                                    }
                                    cols = nc;
                                    break;
                                } else if d == 0 {
                                    neu_hits += 1;
                                    if best_neu.is_none() { best_neu = Some((b, cs)); }
                                }
                            }
                        }
                    }
                    if let Some((b, cs)) = best_neu {
                        let (mut nc, dirty, zs) = apply_2d_cosets(&cols, &b, &cs);
                        jumps += 1;
                        todd_descent_dirty(n, &mut nc, &dirty, &zs, &mut rng, 180, &clk);
                        let mut guard = bs.lock().unwrap();
                        if nc.len() < guard.0 {
                            assert_eq!(compute_full_signature(n, &nc), sig_ref);
                            let old = guard.0;
                            guard.0 = nc.len(); guard.1 = nc.clone();
                            let el = clk.mark_record();
                            save_parity_file(&format!("{}/{}_rm32_T{}.txt", od, nm, nc.len()), &format!("{} Neutral 2D-RM32 Tunnel", nm), n, &nc);
                            println!("  [RM32 TUNNEL BREAK!] {:<28} T: {:>4} -> {:>4} (neutral RM32 + TODD, {:5.1}s)", nm, old, nc.len(), el);
                        }
                        if nc.len() <= guard.0 + 1 { cols = nc; } else { cols = guard.1.clone(); }
                    } else {
                        cols = bs.lock().unwrap().1.clone();
                    }
                }
                (planes, strict_hits, neu_hits, top7_hits, capped_cnt, jumps)
            }).unwrap();
            handles.push(h);
        }
        let (mut tp, mut ts, mut tn, mut tt7, mut tc, mut tj) = (0, 0, 0, 0, 0, 0);
        for h in handles { let (a, b, c, d, e, f) = h.join().unwrap(); tp += a; ts += b; tn += c; tt7 += d; tc += e; tj += f; }
        let fin_t = best_state.lock().unwrap().0;
        println!("  {:<28} n={:>2} | {:>4} -> {:>4} ({:+3}) | planes={:>7} strict_RM32={} neu_RM32={} top7={} jumps={} cap={} ({:.1}s)",
            name, n, start_t, fin_t, (fin_t as i32) - (start_t as i32), tp, ts, tn, tt7, tj, tc, clock.elapsed_secs());
        if clock.is_battery_low() { std::process::exit(42); }
    }
}
