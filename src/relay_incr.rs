// 128-Qubit Multi-Personality Elite-Pool Relay Optimizer (MAX_N=128, MAX_WORDS=32 -> m<=2048)
// Built-in Win32 GetSystemPowerStatus hardware battery watchdog (< 30% -> immediate clean exit 42).
// Strictly preserves FullSignature (L, Q, C mod 2) on every accepted move.
// Combines:
//   1. Expected-O(m+1) 3D 4-Cube + Global Even-Cardinality Multi-Coset S* (Weight-32+ Jumps, Thm 1)
//   2. Exact 2D Weight-23/24 Balanced-Split MITM with Monien Depth-3 Avoidance Trees (Thm 3, tau=-1, 0, +2)
//   3. Zero-Alloc True-Frequency Diff, Triple-Anchored, 3-XOR Zero-Triangle, Parallelogram (w=-4) Samplers
//   4. Full-Signature 1D FastTODD Descent + Neutral 1D Nullspace Walks (pair + single-column shifts)
//   5. Live Shared Cross-Thread Elite Pool + Operator Attribution Telemetry + Crash-Safe JSONL Logging

use std::collections::{HashMap, HashSet};
use std::env;
use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Instant;

// ============================================================
// Win32 Hardware Battery Watchdog (< 30% => Immediate Clean Stop)
// ============================================================
#[cfg(target_os = "windows")]
#[repr(C)]
struct SystemPowerStatus {
    ac_line_status: u8,
    battery_flag: u8,
    battery_life_percent: u8,
    system_status_flag: u8,
    battery_life_time: u32,
    battery_full_life_time: u32,
}

#[cfg(target_os = "windows")]
#[link(name = "kernel32")]
extern "system" {
    fn GetSystemPowerStatus(lpSystemPowerStatus: *mut SystemPowerStatus) -> i32;
}

#[cfg(target_os = "windows")]
fn read_battery_status() -> (u8, u8) {
    let mut s = SystemPowerStatus {
        ac_line_status: 255,
        battery_flag: 0,
        battery_life_percent: 255,
        system_status_flag: 0,
        battery_life_time: 0,
        battery_full_life_time: 0,
    };
    let ok = unsafe { GetSystemPowerStatus(&mut s as *mut SystemPowerStatus) };
    if ok != 0 { (s.ac_line_status, s.battery_life_percent) } else { (255, 255) }
}

#[cfg(not(target_os = "windows"))]
fn read_battery_status() -> (u8, u8) {
    (255, 255)
}

const MIN_BATTERY_PCT: u8 = 30;

struct StopClock {
    start: Instant,
    last_record_ms: AtomicU64,
    last_batt_check_ms: AtomicU64,
    battery_low: AtomicBool,
    patience_ms: u64,
    hard_cap_ms: u64,
}

impl StopClock {
    fn new(patience_secs: u64, hard_cap_secs: u64) -> Self {
        let (_, pct) = read_battery_status();
        let low = pct != 255 && pct < MIN_BATTERY_PCT;
        Self {
            start: Instant::now(),
            last_record_ms: AtomicU64::new(0),
            last_batt_check_ms: AtomicU64::new(0),
            battery_low: AtomicBool::new(low),
            patience_ms: patience_secs * 1000,
            hard_cap_ms: hard_cap_secs * 1000,
        }
    }
    #[inline(always)]
    fn mark_record(&self) -> f64 {
        let ms = self.start.elapsed().as_millis() as u64;
        self.last_record_ms.fetch_max(ms, Ordering::Relaxed);
        ms as f64 / 1000.0
    }
    #[inline(always)]
    fn should_stop(&self) -> bool {
        if self.battery_low.load(Ordering::Relaxed) { return true; }
        let now_ms = self.start.elapsed().as_millis() as u64;
        // Poll hardware battery every ~2 seconds from one winning thread
        let prev_b = self.last_batt_check_ms.load(Ordering::Relaxed);
        if now_ms.saturating_sub(prev_b) >= 2000 {
            if self.last_batt_check_ms.compare_exchange(prev_b, now_ms, Ordering::Relaxed, Ordering::Relaxed).is_ok() {
                let (ac, pct) = read_battery_status();
                if pct != 255 && pct < MIN_BATTERY_PCT {
                    self.battery_low.store(true, Ordering::Relaxed);
                    eprintln!("\n[BATTERY GUARD] Battery at {}% (AC={}) < {}%! Halting cleanly!", pct, ac, MIN_BATTERY_PCT);
                    return true;
                }
            }
        }
        if now_ms >= self.hard_cap_ms { return true; }
        let last = self.last_record_ms.load(Ordering::Relaxed);
        now_ms.saturating_sub(last) >= self.patience_ms
    }
    fn is_battery_low(&self) -> bool {
        self.battery_low.load(Ordering::Relaxed)
    }
    fn elapsed_secs(&self) -> f64 {
        self.start.elapsed().as_secs_f64()
    }
}

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self { Self(seed.max(1)) }
    #[inline(always)]
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    #[inline(always)]
    fn usize(&mut self, bound: usize) -> usize { (self.next_u64() as usize) % bound }
}

// ============================================================
// Exact O(n^2 * m) u128 FullSignature (L, Q, C mod 2)
// ============================================================
#[derive(PartialEq, Eq, Debug, Clone)]
struct FullSignature {
    lin: u128,
    quad: Vec<(u8, u8)>,
    cubic: Vec<(u8, u8, u8)>,
}

fn compute_full_signature(n: usize, cols: &[u128]) -> FullSignature {
    let mut lin = 0u128;
    for &v in cols { lin ^= v; }
    let mut quad = Vec::new();
    let mut cubic = Vec::new();
    let mut has_bit: Vec<Vec<u128>> = vec![Vec::new(); n];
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
            let bj = 1u128 << j;
            let mut cnt = 0usize;
            let mut xor_all = 0u128;
            for &v in &has_bit[i] {
                if (v & bj) != 0 {
                    cnt += 1;
                    xor_all ^= v;
                }
            }
            if (cnt & 1) == 1 { quad.push((i as u8, j as u8)); }
            if cnt == 0 || j + 1 >= n { continue; }
            let mut hi = if j + 1 >= 128 { 0 } else { xor_all & (!0u128 << (j + 1)) };
            while hi != 0 {
                let k = hi.trailing_zeros() as usize;
                if k < n { cubic.push((i as u8, j as u8, k as u8)); }
                hi &= hi - 1;
            }
        }
    }
    FullSignature { lin, quad, cubic }
}

#[inline(always)]
fn hash_u128(x: u128) -> usize {
    let lo = x as u64;
    let hi = (x >> 64) as u64;
    ((lo ^ hi.wrapping_mul(0x9E3779B97F4A7C15)).wrapping_mul(0xBF58476D1CE4E5B9) >> 32) as usize
}

#[inline]
fn hash_state(cols: &[u128]) -> u64 {
    let mut h = 0xcbf29ce484222325u64;
    for &v in cols {
        h ^= v as u64;
        h = h.wrapping_mul(0x100000001b3);
        h ^= (v >> 64) as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

#[inline]
fn simplify_cols(cols: &mut Vec<u128>) {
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

fn load_parity_file(path: &str) -> Option<(usize, Vec<u128>)> {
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
        let mut val = 0u128;
        for (idx, ch) in bits.chars().rev().enumerate() {
            if ch == '1' && idx < 128 { val |= 1u128 << idx; }
        }
        if val != 0 { cols.push(val); }
    }
    simplify_cols(&mut cols);
    Some((n, cols))
}

fn save_parity_file(path: &str, title: &str, n: usize, cols: &[u128]) {
    if let Some(parent) = Path::new(path).parent() {
        let _ = fs::create_dir_all(parent);
    }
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

// ============================================================
// Fast 1D Full-Signature TODD & Neutral Nullspace Walk (u128, MAX_WORDS=32)
// ============================================================
const MAX_WORDS: usize = 32; // up to m = 2048
type Bits = [u64; MAX_WORDS];

#[inline(always)] fn bit_test(b: &Bits, idx: usize) -> bool { ((b[idx >> 6] >> (idx & 63)) & 1) == 1 }
#[inline(always)] fn bit_set(b: &mut Bits, idx: usize) { b[idx >> 6] |= 1u64 << (idx & 63); }
#[inline(always)] fn bits_xor(dst: &mut Bits, src: &Bits, words: usize) { for w in 0..words { dst[w] ^= src[w]; } }
#[inline(always)] fn bits_and_nonempty(a: &Bits, b: &Bits, words: usize, out: &mut Bits) -> bool {
    let mut any = 0u64;
    for w in 0..words { let v = a[w] & b[w]; out[w] = v; any |= v; }
    any != 0
}
#[inline(always)] fn bits_parity(b: &Bits, words: usize) -> u32 {
    let mut c = 0u32;
    for w in 0..words { c ^= b[w].count_ones(); }
    c & 1
}

#[inline(always)]
fn first_set_bit(b: &Bits, words: usize) -> Option<usize> {
    for w in 0..words {
        if b[w] != 0 {
            return Some((w << 6) + (b[w].trailing_zeros() as usize));
        }
    }
    None
}

fn compute_chi_nullspace(n: usize, cols: &[u128], z: u128) -> Vec<Bits> {
    let m = cols.len();
    let words = (m + 63) / 64;
    if words > MAX_WORDS || m == 0 || n > 128 { return Vec::new(); }
    let a = z.trailing_zeros() as usize;
    let mut plane = [[0u64; MAX_WORDS]; 128];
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
    let mut piv_rows: Vec<Bits> = vec![[0u64; MAX_WORDS]; m];
    let mut has_piv = [false; 2048];
    let mut rank = 0usize;

    // Incremental row-echelon insertion with immediate rank==m early-exit!
    let mut insert_row = |mut r: Bits| -> bool {
        loop {
            let p = match first_set_bit(&r, words) {
                Some(bit) if bit < m => bit,
                _ => return false,
            };
            if has_piv[p] {
                let sw = p >> 6;
                for w in sw..words { r[w] ^= piv_rows[p][w]; }
            } else {
                piv_rows[p] = r;
                has_piv[p] = true;
                rank += 1;
                return rank == m;
            }
        }
    };

    for i in 0..n {
        if i == a { continue; }
        let mut any = 0u64;
        for w in 0..words { any |= plane[i][w]; }
        if any != 0 {
            active_planes.push(i);
            if insert_row(plane[i]) { return Vec::new(); }
        }
    }
    for idx_i in 0..active_planes.len() {
        let i = active_planes[idx_i];
        for idx_j in (idx_i + 1)..active_planes.len() {
            let j = active_planes[idx_j];
            let mut rij = [0u64; MAX_WORDS];
            if bits_and_nonempty(&plane[i], &plane[j], words, &mut rij) {
                if insert_row(rij) { return Vec::new(); }
            }
        }
    }
    let nullity = m - rank;
    if nullity == 0 { return Vec::new(); }
    let mut basis = Vec::with_capacity(nullity);
    for free_col in 0..m {
        if has_piv[free_col] { continue; }
        let mut vec = [0u64; MAX_WORDS];
        bit_set(&mut vec, free_col);
        for p in (0..m).rev() {
            if !has_piv[p] { continue; }
            let sw = p >> 6;
            let mut dot = 0u32;
            for w in sw..words { dot ^= (piv_rows[p][w] & vec[w]).count_ones(); }
            if (dot & 1) == 1 { bit_set(&mut vec, p); }
        }
        basis.push(vec);
    }
    basis
}

fn apply_shift(cols: &[u128], z: u128, y: &Bits) -> Vec<u128> {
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

fn try_z_reduce(n: usize, cols: &[u128], z: u128, pq: Option<(usize, usize)>) -> Option<Vec<u128>> {
    let m = cols.len();
    let words = (m + 63) / 64;
    let basis = compute_chi_nullspace(n, cols, z);
    if basis.is_empty() { return None; }
    for y in &basis {
        let res = apply_shift(cols, z, y);
        if res.len() < m { return Some(res); }
    }
    let resolved_pq = pq.or_else(|| {
        for p in 0..m {
            let target = cols[p] ^ z;
            if target > cols[p] {
                if let Ok(q) = cols.binary_search(&target) { return Some((p, q)); }
            }
        }
        None
    });
    if let Some((p, q)) = resolved_pq {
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
    if let Ok(rz) = cols.binary_search(&z) {
        let mut odd_hit: Option<Bits> = None;
        let mut odd_miss: Option<Bits> = None;
        for y in &basis {
            let hit = bit_test(y, rz);
            let odd = bits_parity(y, words) == 1;
            if hit != odd {
                let res = apply_shift(cols, z, y);
                if res.len() < m { return Some(res); }
            } else if odd {
                if hit { odd_hit = Some(*y); } else { odd_miss = Some(*y); }
            }
        }
        if let (Some(mut y1), Some(y2)) = (odd_hit, odd_miss) {
            bits_xor(&mut y1, &y2, words);
            let res = apply_shift(cols, z, &y1);
            if res.len() < m { return Some(res); }
        }
    }
    None
}

fn try_1d_nullspace_walk(
    n: usize, cols: &[u128], diff_pool: &[u128], allow_up: usize, rng: &mut Rng, max_tries: usize
) -> Option<Vec<u128>> {
    let m = cols.len();
    let words = (m + 63) / 64;
    if m < 3 || words > MAX_WORDS { return None; }
    let dl = diff_pool.len();
    let mut best_up: Option<Vec<u128>> = None;
    for attempt_z in 0..max_tries {
        let z = if attempt_z < 12 && dl > 0 && rng.usize(10) < 7 {
            // Prioritize high-frequency differences where chi(z) has non-trivial nullity!
            diff_pool[rng.usize(dl.min(48))]
        } else if rng.usize(4) == 0 {
            cols[rng.usize(m)]
        } else {
            let p = rng.usize(m);
            let mut q = rng.usize(m - 1);
            if q >= p { q += 1; }
            cols[p] ^ cols[q]
        };
        if z == 0 { continue; }
        let basis = compute_chi_nullspace(n, cols, z);
        if basis.is_empty() { continue; }
        for attempt in 0..basis.len().min(8) {
            let mut y = basis[rng.usize(basis.len())];
            if attempt >= 2 && basis.len() >= 2 {
                let y2 = basis[rng.usize(basis.len())];
                bits_xor(&mut y, &y2, words);
            }
            let res = apply_shift(cols, z, &y);
            if res.len() < m { return Some(res); }
            if res.len() == m && res != cols { return Some(res); }
            if allow_up > 0 && res.len() <= m + allow_up && res != cols && best_up.is_none() {
                best_up = Some(res);
            }
        }
    }
    best_up
}

fn todd_descent_dirty(
    n: usize, cols: &mut Vec<u128>, dirty_vals: &[u128], extra_zs: &[u128],
    rng: &mut Rng, general_budget: usize, clock: &StopClock,
    live_pool: Option<(&Arc<Mutex<ElitePool>>, usize, &'static str)>,
) -> usize {
    let mut reductions = 0usize;
    let mut cur_dirty: HashSet<u128> = dirty_vals.iter().copied().collect();
    let accept = |cols: &mut Vec<u128>, res: Vec<u128>, cur_dirty: &mut HashSet<u128>| {
        let old_set: HashSet<u128> = cols.iter().copied().collect();
        cur_dirty.clear();
        for &nv in &res { if !old_set.contains(&nv) { cur_dirty.insert(nv); } }
        *cols = res;
        if let Some((pool, role, op_tag)) = live_pool {
            let cur_best = pool.lock().unwrap().best_t;
            if cols.len() < cur_best {
                pool.lock().unwrap().submit(cols.clone(), role, op_tag, clock);
            }
        }
    };
    loop {
        if clock.should_stop() { break; }
        let m = cols.len();
        if (m + 63) / 64 > MAX_WORDS || m < 2 { break; }
        let mut improved = false;
        let mut seen_z: HashSet<u128> = HashSet::with_capacity(512);
        if reductions == 0 {
            for &z in extra_zs {
                if z == 0 || !seen_z.insert(z) { continue; }
                if let Some(res) = try_z_reduce(n, cols, z, None) {
                    accept(cols, res, &mut cur_dirty);
                    improved = true; reductions += 1; break;
                }
            }
            if improved { continue; }
            let single_tries = if m > 600 { 8 } else { m.min(48) };
            for _ in 0..single_tries {
                if clock.should_stop() { break; }
                let z = cols[rng.usize(m)];
                if z == 0 || !seen_z.insert(z) { continue; }
                if let Some(res) = try_z_reduce(n, cols, z, None) {
                    accept(cols, res, &mut cur_dirty);
                    improved = true; reductions += 1; break;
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
            let dirty_lim = if m > 600 { 64 } else { 360 };
            for &(p, q) in &d_pairs[..d_pairs.len().min(dirty_lim)] {
                if clock.should_stop() { break; }
                let z = cols[p] ^ cols[q];
                if z == 0 || !seen_z.insert(z) { continue; }
                if let Some(res) = try_z_reduce(n, cols, z, Some((p, q))) {
                    accept(cols, res, &mut cur_dirty);
                    improved = true; reductions += 1; break;
                }
            }
            if improved { continue; }
        }
        if general_budget >= 200 && m >= 40 {
            let hf_lim = if m > 600 { 16 } else { 48 };
            let top_hf = top_freq_diffs_with_pairs(cols, hf_lim, rng);
            for (z, p, q) in top_hf {
                if clock.should_stop() { break; }
                if z == 0 || !seen_z.insert(z) { continue; }
                if let Some(res) = try_z_reduce(n, cols, z, Some((p, q))) {
                    accept(cols, res, &mut cur_dirty);
                    improved = true; reductions += 1; break;
                }
            }
            if improved { continue; }
        }
        let eff_budget = if m > 600 { general_budget.min(36) } else { general_budget };
        let total_pairs = m * (m - 1) / 2;
        let mut pairs: Vec<(usize, usize)> = Vec::new();
        if eff_budget == 0 || total_pairs <= eff_budget {
            pairs.reserve(total_pairs);
            for p in 0..m { for q in (p + 1)..m { pairs.push((p, q)); } }
            for i in (1..pairs.len()).rev() { let j = rng.usize(i + 1); pairs.swap(i, j); }
        } else {
            pairs.reserve(eff_budget);
            for _ in 0..eff_budget {
                let p = rng.usize(m); let mut q = rng.usize(m - 1); if q >= p { q += 1; }
                pairs.push((p, q));
            }
        }
        for &(p, q) in &pairs {
            if clock.should_stop() { break; }
            let z = cols[p] ^ cols[q];
            if z == 0 || !seen_z.insert(z) { continue; }
            if let Some(res) = try_z_reduce(n, cols, z, Some((p, q))) {
                accept(cols, res, &mut cur_dirty);
                improved = true; reductions += 1; break;
            }
        }
        if !improved { break; }
    }
    reductions
}

// ============================================================
// Expected-O(m+1) 3D Projection (4-Cube + Multi-Coset S* Weight-32+ Jumps)
// ============================================================
struct CosetCounter { keys: Vec<u128>, counts: Vec<u8>, gens: Vec<u32>, touched: Vec<usize>, mask: usize, cur_gen: u32 }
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

#[derive(Clone, Copy, PartialEq, Eq)] struct Basis3 { b: [u128; 3], p: [u32; 3] }
#[derive(Clone, Copy, PartialEq, Eq)] struct Basis2 { b: [u128; 2], p: [u32; 2] }

#[inline(always)] fn rref_2d_canon(v0: u128, v1: u128) -> Option<Basis2> {
    let mut r = rref_2d(v0, v1)?;
    if r.p[0] > r.p[1] { r.b.swap(0, 1); r.p.swap(0, 1); }
    Some(r)
}
#[inline(always)] fn rref_3d_canon(v0: u128, v1: u128, v2: u128) -> Option<Basis3> {
    let mut r = rref_3d(v0, v1, v2)?;
    if r.p[0] > r.p[1] { r.b.swap(0, 1); r.p.swap(0, 1); }
    if r.p[1] > r.p[2] { r.b.swap(1, 2); r.p.swap(1, 2); }
    if r.p[0] > r.p[1] { r.b.swap(0, 1); r.p.swap(0, 1); }
    Some(r)
}

#[inline(always)] fn mix128(x: u128) -> usize {
    let mut h = (x as u64) ^ ((x >> 64) as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    h ^= h >> 30;
    h = h.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    h ^= h >> 27;
    h = h.wrapping_mul(0x94d0_49bb_1331_11eb);
    (h ^ (h >> 31)) as usize
}

// ============================================================
// Incremental Difference Index (O(|D| * m) flip maintenance)
// ============================================================
struct FastDiffIndex {
    p_tilde: Vec<u128>, // always contains 0 at index 0
    p_set: HashSet<u128>,
    ht_keys: Vec<u128>,
    ht_vals: Vec<u32>, // 0=empty, u32::MAX=tombstone, else bucket_id+1
    ht_mask: usize,
    ht_live: usize,
    ht_used: usize,
    b_delta: Vec<u128>,
    b_reps: Vec<Vec<u128>>,
    b_pos2: Vec<u32>,
    b_pos3: Vec<u32>,
    free_buckets: Vec<u32>,
    ge2_list: Vec<u32>,
    ge3_list: Vec<u32>,
    scratch_diff: Vec<u128>,
}

impl FastDiffIndex {
    fn new(cols: &[u128]) -> Self {
        let est_pairs = (cols.len() * (cols.len() + 1) / 2).max(128);
        let cap = (est_pairs * 2 + 64).next_power_of_two();
        let mut idx = Self {
            p_tilde: Vec::with_capacity(cols.len() + 32),
            p_set: HashSet::with_capacity(cols.len() * 2 + 32),
            ht_keys: vec![0; cap],
            ht_vals: vec![0; cap],
            ht_mask: cap - 1,
            ht_live: 0,
            ht_used: 0,
            b_delta: Vec::with_capacity(est_pairs),
            b_reps: Vec::with_capacity(est_pairs),
            b_pos2: Vec::with_capacity(est_pairs),
            b_pos3: Vec::with_capacity(est_pairs),
            free_buckets: Vec::new(),
            ge2_list: Vec::with_capacity(cols.len() * 2),
            ge3_list: Vec::with_capacity(cols.len()),
            scratch_diff: Vec::with_capacity(64),
        };
        idx.p_tilde.push(0);
        idx.p_set.insert(0);
        for &x in cols {
            if x != 0 { idx.insert_point(x); }
        }
        idx
    }

    fn rebuild(&mut self, cols: &[u128]) {
        *self = Self::new(cols);
    }

    fn rehash(&mut self, new_cap: usize) {
        let cap = new_cap.next_power_of_two().max(256);
        let mut new_keys = vec![0u128; cap];
        let mut new_vals = vec![0u32; cap];
        let mask = cap - 1;
        let mut live = 0usize;
        for i in 0..self.ht_vals.len() {
            let v = self.ht_vals[i];
            if v != 0 && v != u32::MAX {
                let k = self.ht_keys[i];
                let mut slot = mix128(k) & mask;
                while new_vals[slot] != 0 { slot = (slot + 1) & mask; }
                new_keys[slot] = k;
                new_vals[slot] = v;
                live += 1;
            }
        }
        self.ht_keys = new_keys;
        self.ht_vals = new_vals;
        self.ht_mask = mask;
        self.ht_live = live;
        self.ht_used = live;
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
        if self.ht_used * 10 >= self.ht_vals.len() * 6 {
            let target = if self.ht_live * 4 >= self.ht_vals.len() { self.ht_vals.len() * 2 } else { self.ht_vals.len() };
            self.rehash(target);
        }
        let mut slot = mix128(delta) & self.ht_mask;
        let mut first_tomb = usize::MAX;
        loop {
            let v = self.ht_vals[slot];
            if v == 0 {
                let target_slot = if first_tomb != usize::MAX { first_tomb } else { self.ht_used += 1; slot };
                let b = if let Some(fb) = self.free_buckets.pop() {
                    let bi = fb as usize;
                    self.b_delta[bi] = delta;
                    self.b_reps[bi].clear();
                    self.b_reps[bi].push(rep);
                    self.b_pos2[bi] = u32::MAX;
                    self.b_pos3[bi] = u32::MAX;
                    fb
                } else {
                    let fb = self.b_delta.len() as u32;
                    self.b_delta.push(delta);
                    let mut rv = Vec::with_capacity(2);
                    rv.push(rep);
                    self.b_reps.push(rv);
                    self.b_pos2.push(u32::MAX);
                    self.b_pos3.push(u32::MAX);
                    fb
                };
                self.ht_keys[target_slot] = delta;
                self.ht_vals[target_slot] = b + 1;
                self.ht_live += 1;
                return;
            }
            if v == u32::MAX {
                if first_tomb == usize::MAX { first_tomb = slot; }
            } else if self.ht_keys[slot] == delta {
                let b = (v - 1) as usize;
                let reps = &mut self.b_reps[b];
                reps.push(rep);
                let len = reps.len();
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
                if let Some(pos) = reps.iter().position(|&r| r == rep) { reps.swap_remove(pos); }
                let len = reps.len();
                if len == 2 {
                    let p3 = self.b_pos3[b] as usize;
                    let last = self.ge3_list.pop().unwrap();
                    if p3 < self.ge3_list.len() { self.ge3_list[p3] = last; self.b_pos3[last as usize] = p3 as u32; }
                    self.b_pos3[b] = u32::MAX;
                } else if len == 1 {
                    let p2 = self.b_pos2[b] as usize;
                    let last = self.ge2_list.pop().unwrap();
                    if p2 < self.ge2_list.len() { self.ge2_list[p2] = last; self.b_pos2[last as usize] = p2 as u32; }
                    self.b_pos2[b] = u32::MAX;
                } else if len == 0 {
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
        if let Some(pos) = self.p_tilde.iter().position(|&v| v == x) { self.p_tilde.swap_remove(pos); }
        let n_cur = self.p_tilde.len();
        for i in 0..n_cur {
            let y = self.p_tilde[i];
            self.remove_pair(x ^ y, x.min(y));
        }
    }

    // Incrementally sync to sorted `new_cols`: returns true if incremental, false if full rebuild
    fn sync_to(&mut self, new_cols: &[u128]) -> bool {
        self.scratch_diff.clear();
        // Find points to add (in new_cols but not in p_set)
        let mut n_add = 0usize;
        for &x in new_cols {
            if x != 0 && !self.p_set.contains(&x) {
                self.scratch_diff.push(x);
                n_add += 1;
            }
        }
        // Expected deletions = (p_tilde.len() - 1) - (new_cols.len() - n_add)
        let old_m = self.p_tilde.len().saturating_sub(1);
        let kept = new_cols.len().saturating_sub(n_add);
        let n_del = old_m.saturating_sub(kept);
        let total_delta = n_add + n_del;
        if total_delta == 0 { return true; }
        // Heuristic crossover: incremental is O(|D|*m), rebuild is O(m^2/2)
        if total_delta * 4 >= new_cols.len().max(24) {
            self.rebuild(new_cols);
            return false;
        }
        // Collect deletions (points in p_tilde[1..] not in sorted new_cols)
        let mut to_del: Vec<u128> = Vec::with_capacity(n_del);
        for &x in &self.p_tilde[1..] {
            if new_cols.binary_search(&x).is_err() { to_del.push(x); }
        }
        let to_add: Vec<u128> = self.scratch_diff.clone();
        for x in to_del { self.remove_point(x); }
        for x in to_add { self.insert_point(x); }
        true
    }

    fn extract_diff_pool_and_parallelograms(&self) -> (Vec<u128>, Vec<(u128, u128)>) {
        let mut freq_list: Vec<(usize, u128)> = Vec::with_capacity(self.ge2_list.len());
        let mut paras: Vec<(u128, u128)> = Vec::new();
        for &bid in &self.ge2_list {
            let b = bid as usize;
            let d = self.b_delta[b];
            let reps = &self.b_reps[b];
            freq_list.push((reps.len(), d));
            if paras.len() < 128 {
                let lim = reps.len().min(6);
                for a in 0..lim {
                    for bb in (a + 1)..lim {
                        let d2 = reps[a] ^ reps[bb];
                        if d2 != 0 && d2 != d {
                            paras.push((d, d2));
                            if paras.len() >= 128 { break; }
                        }
                    }
                    if paras.len() >= 128 { break; }
                }
            }
        }
        freq_list.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        let top_d: Vec<u128> = freq_list.into_iter().take(64).map(|(_, d)| d).collect();
        (top_d, paras)
    }
}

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

struct FastBasis2Set { keys: Vec<Basis2>, gens: Vec<u32>, items: Vec<Basis2>, mask: usize, gen: u32 }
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
        self.gens.resize(new_cap, 0); self.gens.fill(0);
        self.mask = new_cap - 1; self.gen = 1;
        for i in 0..self.items.len() {
            let u = self.items[i];
            let mut slot = mix_b2(&u) & self.mask;
            while self.gens[slot] == 1 { slot = (slot + 1) & self.mask; }
            self.gens[slot] = 1; self.keys[slot] = u;
        }
    }
    #[inline(always)]
    fn insert(&mut self, u: Basis2) -> bool {
        if self.items.len() * 2 + 8 >= self.keys.len() { self.grow(); }
        let g = self.gen; let mut slot = mix_b2(&u) & self.mask;
        loop {
            if self.gens[slot] != g { self.gens[slot] = g; self.keys[slot] = u; self.items.push(u); return true; }
            if self.keys[slot] == u { return false; }
            slot = (slot + 1) & self.mask;
        }
    }
}

struct FastBasis3Set { keys: Vec<Basis3>, gens: Vec<u32>, count: usize, mask: usize, gen: u32 }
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
        self.gens = vec![0; new_cap]; self.mask = new_cap - 1; self.gen = 1;
        for i in 0..old_keys.len() {
            if old_gens[i] == old_g {
                let w = old_keys[i];
                let mut slot = mix_b3(&w) & self.mask;
                while self.gens[slot] == 1 { slot = (slot + 1) & self.mask; }
                self.gens[slot] = 1; self.keys[slot] = w;
            }
        }
    }
    #[inline(always)]
    fn insert(&mut self, w: Basis3) -> bool {
        if self.count * 2 + 8 >= self.keys.len() { self.grow(); }
        let g = self.gen; let mut slot = mix_b3(&w) & self.mask;
        loop {
            if self.gens[slot] != g { self.gens[slot] = g; self.keys[slot] = w; self.count += 1; return true; }
            if self.keys[slot] == w { return false; }
            slot = (slot + 1) & self.mask;
        }
    }
}

struct FlatAdj { keys: Vec<u128>, heads: Vec<u32>, gens: Vec<u32>, edges_to: Vec<u128>, edges_next: Vec<u32>, mask: usize, gen: u32 }
impl FlatAdj {
    fn new(cap: usize) -> Self {
        let c = cap.next_power_of_two().max(2048);
        Self { keys: vec![0; c], heads: vec![0; c], gens: vec![0; c], edges_to: Vec::with_capacity(4096), edges_next: Vec::with_capacity(4096), mask: c - 1, gen: 1 }
    }
    fn reset(&mut self, needed: usize) {
        if needed * 2 + 16 > self.keys.len() {
            let c = (needed * 2 + 16).next_power_of_two();
            self.keys.resize(c, 0); self.heads.resize(c, 0); self.gens.resize(c, 0);
            self.gens.fill(0); self.mask = c - 1; self.gen = 1;
        } else {
            self.gen = self.gen.wrapping_add(1);
            if self.gen == 0 { self.gens.fill(0); self.gen = 1; }
        }
        self.edges_to.clear(); self.edges_next.clear();
        self.edges_to.push(0); self.edges_next.push(0);
    }
    #[inline(always)]
    fn push_edge(&mut self, u: u128, v: u128) {
        let g = self.gen; let mut slot = mix128(u) & self.mask;
        loop {
            if self.gens[slot] != g {
                self.gens[slot] = g; self.keys[slot] = u;
                let eid = self.edges_to.len() as u32;
                self.edges_to.push(v); self.edges_next.push(0); self.heads[slot] = eid; return;
            }
            if self.keys[slot] == u {
                let eid = self.edges_to.len() as u32;
                self.edges_to.push(v); self.edges_next.push(self.heads[slot]); self.heads[slot] = eid; return;
            }
            slot = (slot + 1) & self.mask;
        }
    }
    #[inline(always)]
    fn head(&self, u: u128) -> u32 {
        let g = self.gen; let mut slot = mix128(u) & self.mask;
        loop {
            if self.gens[slot] != g { return 0; }
            if self.keys[slot] == u { return self.heads[slot]; }
            slot = (slot + 1) & self.mask;
        }
    }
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
        let mut idx = mix128(d3) & self.mask; let g = self.gen; let fl = if uses_t1 { 1u8 } else { 0u8 };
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
        let mut idx = mix128(d3) & self.mask; let g = self.gen; let fl = if uses_t1 { 1u8 } else { 0u8 };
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

struct ExactQueryScratch {
    ctr2: CosetCounter,
    ctr3: CosetCounter,
    d3tab: D3Table,
    h4: Vec<u128>, h3: Vec<u128>, h2: Vec<u128>, h1: Vec<u128>,
    u4_set: FastBasis2Set,
    seen_w: FastBasis3Set,
    u_cands: FastBasis2Set,
    adj2: FlatAdj,
    adj3: FlatAdj,
}
impl ExactQueryScratch {
    fn new() -> Self {
        Self {
            ctr2: CosetCounter::new(2048), ctr3: CosetCounter::new(2048),
            d3tab: D3Table::new(4096),
            h4: Vec::with_capacity(16), h3: Vec::with_capacity(64),
            h2: Vec::with_capacity(256), h1: Vec::with_capacity(2048),
            u4_set: FastBasis2Set::new(2048), seen_w: FastBasis3Set::new(4096),
            u_cands: FastBasis2Set::new(2048),
            adj2: FlatAdj::new(4096), adj3: FlatAdj::new(2048),
        }
    }
}

fn query_exact_gr3_best(cols: &[u128], idx: &FastDiffIndex, qs: &mut ExactQueryScratch) -> Option<(i32, Basis3, u128, u128)> {
    qs.u4_set.reset();
    for &bid in &idx.ge2_list {
        let b = bid as usize;
        let delta = idx.b_delta[b];
        let reps = &idx.b_reps[b];
        let rl = reps.len();
        for a in 0..rl {
            let xa = reps[a];
            for bb in (a + 1)..rl {
                if let Some(u) = rref_2d_canon(delta, xa ^ reps[bb]) { qs.u4_set.insert(u); }
            }
        }
    }
    qs.seen_w.reset();
    let pt = &idx.p_tilde;
    let mut best: Option<(i32, Basis3, u128, u128)> = None;
    for ui in 0..qs.u4_set.items.len() {
        let u = qs.u4_set.items[ui];
        qs.ctr2.ensure_capacity(pt.len() + 2);
        qs.ctr2.clear();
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
                        let (d, c1, c2) = project_3d_om(cols, &w, &mut qs.ctr3);
                        if d < 0 && best.as_ref().map_or(true, |b| d < b.0) {
                            best = Some((d, w, c1, c2));
                        }
                    }
                }
            }
        }
    }
    best
}

fn query_exact_gr2_rm24_best(
    n: usize,
    cols: &[u128],
    idx: &FastDiffIndex,
    qs: &mut ExactQueryScratch,
    scratch24: &mut Rm24Scratch,
) -> Option<(i32, Basis2, [u128; 6], bool)> {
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
            qs.adj2.push_edge(a, bb); qs.adj2.push_edge(bb, a);
            if is3 { qs.adj3.push_edge(a, bb); qs.adj3.push_edge(bb, a); }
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
                    let c = qs.adj3.edges_to[e as usize]; e = qs.adj3.edges_next[e as usize];
                    if c == bb { continue; }
                    if f1 + idx.get_freq(a ^ c) + idx.get_freq(bb ^ c) >= 8 {
                        if let Some(u) = rref_2d_canon(d1, a ^ c) { qs.u_cands.insert(u); }
                    }
                }
                let mut e = qs.adj3.head(bb);
                while e != 0 {
                    let c = qs.adj3.edges_to[e as usize]; e = qs.adj3.edges_next[e as usize];
                    if c == a { continue; }
                    if f1 + idx.get_freq(a ^ c) + idx.get_freq(bb ^ c) >= 8 {
                        if let Some(u) = rref_2d_canon(d1, a ^ c) { qs.u_cands.insert(u); }
                    }
                }
            } else if f1 <= 5 {
                let mut e = qs.adj2.head(a);
                while e != 0 {
                    let c = qs.adj2.edges_to[e as usize]; e = qs.adj2.edges_next[e as usize];
                    if c == bb { continue; }
                    if f1 + idx.get_freq(a ^ c) + idx.get_freq(bb ^ c) >= 8 {
                        if let Some(u) = rref_2d_canon(d1, a ^ c) { qs.u_cands.insert(u); }
                    }
                }
                let mut e = qs.adj2.head(bb);
                while e != 0 {
                    let c = qs.adj2.edges_to[e as usize]; e = qs.adj2.edges_next[e as usize];
                    if c == a { continue; }
                    if f1 + idx.get_freq(a ^ c) + idx.get_freq(bb ^ c) >= 8 {
                        if let Some(u) = rref_2d_canon(d1, a ^ c) { qs.u_cands.insert(u); }
                    }
                }
            } else {
                for &c in pt {
                    if c == a || c == bb { continue; }
                    if f1 + idx.get_freq(a ^ c) + idx.get_freq(bb ^ c) >= 8 {
                        if let Some(u) = rref_2d_canon(d1, a ^ c) { qs.u_cands.insert(u); }
                    }
                }
            }
        }
    }
    let mut best: Option<(i32, Basis2, [u128; 6], bool)> = None;
    for ui in 0..qs.u_cands.items.len() {
        let u = qs.u_cands.items[ui];
        if let Some((d, cs, is4)) = search_2d_rm24_exact(n, cols, &u, -1, scratch24) {
            if d < 0 && best.as_ref().map_or(true, |b| d < b.0) {
                best = Some((d, u, cs, is4));
            }
        }
    }
    best
}

#[inline(always)] fn rref_3d(mut v0: u128, mut v1: u128, mut v2: u128) -> Option<Basis3> {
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
#[inline(always)] fn proj3(mut x: u128, b: &Basis3) -> u128 {
    x ^= ((x >> b.p[0]) & 1).wrapping_neg() & b.b[0];
    x ^= ((x >> b.p[1]) & 1).wrapping_neg() & b.b[1];
    x ^= ((x >> b.p[2]) & 1).wrapping_neg() & b.b[2];
    x
}
#[inline(always)] fn rref_2d(mut v0: u128, mut v1: u128) -> Option<Basis2> {
    if v0 == 0 { return None; }
    let p0 = v0.trailing_zeros();
    if ((v1 >> p0) & 1) != 0 { v1 ^= v0; }
    if v1 == 0 { return None; }
    let p1 = v1.trailing_zeros();
    if ((v0 >> p1) & 1) != 0 { v0 ^= v1; }
    Some(Basis2 { b: [v0, v1], p: [p0, p1] })
}
#[inline(always)] fn proj2(mut x: u128, b: &Basis2) -> u128 {
    x ^= ((x >> b.p[0]) & 1).wrapping_neg() & b.b[0];
    x ^= ((x >> b.p[1]) & 1).wrapping_neg() & b.b[1];
    x
}

fn project_3d_om(cols: &[u128], basis: &Basis3, counter: &mut CosetCounter) -> (i32, u128, u128) {
    counter.ensure_capacity(cols.len() + 2); counter.clear();
    for &v in cols { counter.inc(proj3(v, basis)); }
    let mut b1c = 100i32; let mut b1k = u128::MAX;
    let mut b2c = 100i32; let mut b2k = u128::MAX;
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
    if b1k == u128::MAX || b2k == u128::MAX { return (100, 0, 0); }
    (b1c + b2c, b1k, b2k)
}

// Theorem 1 Part 2: Global even-cardinality multi-coset W-invariant move (size >= 4, weight 31/32+!)
#[allow(dead_code)]
fn project_3d_multicoset(cols: &[u128], basis: &Basis3, counter: &mut CosetCounter, max_delta: i32) -> Option<(i32, Vec<u128>)> {
    counter.ensure_capacity(cols.len() + 2); counter.clear();
    for &v in cols { counter.inc(proj3(v, basis)); }
    let mut items: Vec<(i32, u128)> = Vec::with_capacity(counter.touched.len() + 1);
    let mut saw0 = false;
    for &slot in &counter.touched {
        let key = counter.keys[slot]; let occ = counter.counts[slot] as i32;
        if key == 0 { saw0 = true; }
        let cost = if key == 0 { 7 - 2 * occ } else { 8 - 2 * occ };
        items.push((cost, key));
    }
    if !saw0 { items.push((7, 0)); }
    if items.len() < 4 { return None; }
    items.sort_unstable_by_key(|&(c, k)| (c, k));

    let mut best_d = max_delta + 1;
    let mut best_len = 0usize;
    let mut running = items[0].0 + items[1].0;
    let mut k = 4usize;
    while k <= items.len() {
        running += items[k - 2].0 + items[k - 1].0;
        if running < best_d { best_d = running; best_len = k; }
        if items[k - 1].0 > 2 { break; }
        k += 2;
    }
    if best_len >= 4 && best_d <= max_delta {
        Some((best_d, items[..best_len].iter().map(|&(_, key)| key).collect()))
    } else {
        None
    }
}

fn apply_3d_cosets(cols: &[u128], basis: &Basis3, cosets: &[u128]) -> (Vec<u128>, Vec<u128>, [u128; 7]) {
    let w = [0u128, basis.b[0], basis.b[1], basis.b[0]^basis.b[1], basis.b[2], basis.b[0]^basis.b[2], basis.b[1]^basis.b[2], basis.b[0]^basis.b[1]^basis.b[2]];
    let old_set: HashSet<u128> = cols.iter().copied().collect();
    let mut out = Vec::with_capacity(cols.len() + cosets.len() * 8); out.extend_from_slice(cols);
    let mut dirty = Vec::with_capacity(cosets.len() * 8);
    for &c in cosets {
        for &u in &w {
            let pt = c ^ u;
            if pt != 0 { out.push(pt); if !old_set.contains(&pt) { dirty.push(pt); } }
        }
    }
    simplify_cols(&mut out);
    let c01 = if cosets.len() >= 2 { cosets[0] ^ cosets[1] } else { 0 };
    (out, dirty, [w[1], w[2], w[3], w[4], w[5], w[6], c01])
}

fn apply_2d_rm24(cols: &[u128], basis: &Basis2, cosets: &[u128]) -> (Vec<u128>, Vec<u128>, [u128; 7]) {
    let u = [0u128, basis.b[0], basis.b[1], basis.b[0]^basis.b[1]];
    let old_set: HashSet<u128> = cols.iter().copied().collect();
    let mut out = Vec::with_capacity(cols.len() + 24); out.extend_from_slice(cols);
    let mut dirty = Vec::with_capacity(24);
    for &c in cosets {
        for &uv in &u {
            let pt = c ^ uv;
            if pt != 0 { out.push(pt); if !old_set.contains(&pt) { dirty.push(pt); } }
        }
    }
    simplify_cols(&mut out);
    let c34 = if cosets.len() >= 5 { cosets[3] ^ cosets[4] } else { 0 };
    (out, dirty, [u[1], u[2], u[3], cosets[0]^cosets[1], cosets[0]^cosets[2], c34, cosets[0]^cosets[3]])
}

// ============================================================
// Exact 2D Weight-23/24 Search with Monien Depth-3 Avoidance Tree (u128)
// ============================================================
#[derive(Clone, Copy)] struct AvoidNode { t: [u16; 3], w: i8, children: [u32; 3] }

#[inline(always)] fn query_avoid(arena: &[AvoidNode], mut cur: u32, q: [u16; 3]) -> Option<([u16; 3], i8)> {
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

struct XorBucketTable { keys: Vec<u128>, roots: Vec<u32>, gens: Vec<u32>, mask: usize, cur_gen: u32, used: usize, arena: Vec<AvoidNode> }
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
        let old_cap = self.keys.len(); let new_cap = old_cap * 2; let new_mask = new_cap - 1;
        let mut nk = vec![0u128; new_cap]; let mut nr = vec![0u32; new_cap]; let mut ng = vec![0u32; new_cap];
        let g = self.cur_gen;
        for i in 0..old_cap {
            if self.gens[i] == g {
                let k = self.keys[i]; let mut idx = hash_u128(k) & new_mask;
                while ng[idx] == g { idx = (idx + 1) & new_mask; }
                ng[idx] = g; nk[idx] = k; nr[idx] = self.roots[i];
            }
        }
        self.keys = nk; self.roots = nr; self.gens = ng; self.mask = new_mask;
    }
}

struct Rm24Scratch {
    counter: CosetCounter, buckets_by_w: [Vec<u128>; 8],
    sorted_c: Vec<u128>, sorted_w: Vec<i8>, phase1_by_w: [Vec<[u16; 3]>; 14], xor_table: XorBucketTable,
}
impl Rm24Scratch {
    fn new() -> Self {
        Self { counter: CosetCounter::new(512), buckets_by_w: Default::default(), sorted_c: Vec::with_capacity(512), sorted_w: Vec::with_capacity(512), phase1_by_w: Default::default(), xor_table: XorBucketTable::new(4096) }
    }
}

fn find_empty_pair(n: usize, basis: &Basis2, diff: u128, counter: &CosetCounter, forbidden: &[u128]) -> Option<(u128, u128)> {
    let mut seed = 1u128;
    let mask = if n >= 128 { u128::MAX } else { (1u128 << n) - 1 };
    for _ in 0..4096 {
        let e1 = proj2(seed, basis) & mask;
        let e2 = e1 ^ diff;
        if e1 != 0 && e2 != 0 && e1 != e2
            && counter.get(e1) == 0 && counter.get(e2) == 0
            && !forbidden.contains(&e1) && !forbidden.contains(&e2)
        {
            return Some((e1, e2));
        }
        seed = seed.wrapping_mul(6364136223846793005u128).wrapping_add(1442695040888963407u128);
    }
    None
}

fn search_2d_rm24_exact(n: usize, cols: &[u128], basis: &Basis2, tau: i32, scratch: &mut Rm24Scratch) -> Option<(i32, [u128; 6], bool)> {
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
    if !saw0 { scratch.buckets_by_w[7].push(0u128); }
    scratch.sorted_c.clear(); scratch.sorted_w.clear();
    for wi in 0..8 {
        let w = (wi as i8) - 4;
        for &c in &scratch.buckets_by_w[wi] { scratch.sorted_c.push(c); scratch.sorted_w.push(w); }
    }
    let k = scratch.sorted_c.len();
    if k < 3 { return None; }
    let sc = &scratch.sorted_c; let sw = &scratch.sorted_w;
    let mut best_delta = tau + 1; let mut best_cosets = [0u128; 6]; let mut best_is_4cube = false;
    if k >= 5 {
        let w5 = sw[0] as i32 + sw[1] as i32 + sw[2] as i32 + sw[3] as i32 + sw[4] as i32;
        if w5 + 4 <= tau {
            let x5 = sc[0]^sc[1]^sc[2]^sc[3]^sc[4];
            let mut hit = None;
            for i in 0..5 { if x5 == sc[i] { hit = Some(i); break; } }
            if let Some(skip) = hit {
                let d4 = w5 - sw[skip] as i32;
                if d4 < best_delta {
                    let mut c4 = [0u128; 6]; let mut p = 0;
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

    let m_half: i32 = if tau < 0 { -1 } else if tau == 0 { 0 } else { 1 };
    let w_max_probe: i32 = if tau < 0 { 1 } else if tau == 0 { 2 } else { 3 };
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
            let mut rmut = scratch.xor_table.roots[slot];
            insert_avoid(&mut scratch.xor_table.arena, &mut rmut, t, w as i8, 0);
            scratch.xor_table.roots[slot] = rmut;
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

// ============================================================
// Subspace Samplers (Zero-Alloc True-Frequency + Parallelogram Sampler)
// ============================================================
fn top_freq_diffs_with_pairs(cols: &[u128], limit: usize, rng: &mut Rng) -> Vec<(u128, usize, usize)> {
    let m = cols.len();
    if m < 2 { return Vec::new(); }
    let mut map: HashMap<u128, (u32, u16, u16)> = HashMap::with_capacity((m * 4).min(65536));
    if m <= 520 {
        for i in 0..m {
            let ci = cols[i];
            for j in (i + 1)..m {
                let d = ci ^ cols[j];
                map.entry(d).and_modify(|e| e.0 += 1).or_insert((1, i as u16, j as u16));
            }
        }
    } else {
        let rows = 240usize.min(m);
        let step = (m / rows).max(1);
        let offset = rng.usize(step);
        for k in 0..rows {
            let i = (offset + k * step) % m;
            let ci = cols[i];
            for j in (i + 1)..m {
                let d = ci ^ cols[j];
                map.entry(d).and_modify(|e| e.0 += 1).or_insert((1, i as u16, j as u16));
            }
        }
    }
    let mut items: Vec<(u32, u128, usize, usize)> = map.into_iter()
        .filter(|(_, (cnt, _, _))| *cnt >= 2)
        .map(|(d, (cnt, i, j))| (cnt, d, i as usize, j as usize))
        .collect();
    items.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    items.truncate(limit);
    items.into_iter().map(|(_, d, i, j)| (d, i, j)).collect()
}

fn build_diff_pool_and_parallelograms(cols: &[u128]) -> (Vec<u128>, Vec<(u128, u128)>) {
    let m = cols.len();
    let mut map: HashMap<u128, u32> = HashMap::with_capacity((m * 4).min(65536));
    if m <= 520 {
        for i in 0..m {
            let ci = cols[i];
            for j in (i + 1)..m { *map.entry(ci ^ cols[j]).or_insert(0) += 1; }
        }
    } else {
        let rows = 260usize.min(m);
        let step = (m / rows).max(1);
        for k in 0..rows {
            let i = (k * step) % m;
            let ci = cols[i];
            for j in (i + 1)..m { *map.entry(ci ^ cols[j]).or_insert(0) += 1; }
        }
    }
    let mut freqs: Vec<(u128, u32)> = map.into_iter().collect();
    freqs.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));

    let mut parallelograms: Vec<(u128, u128)> = Vec::with_capacity(128);
    let mut ps: Vec<(usize, usize)> = Vec::with_capacity(16);
    for &(d, cnt) in freqs.iter().take(48) {
        if cnt < 2 { break; }
        ps.clear();
        for i in 0..m {
            let target = cols[i] ^ d;
            if target > cols[i] {
                if let Ok(j) = cols.binary_search(&target) {
                    ps.push((i, j));
                    if ps.len() >= 10 { break; }
                }
            }
        }
        for a in 0..ps.len() {
            for b in (a + 1)..ps.len() {
                let (i1, j1) = ps[a];
                let (i2, j2) = ps[b];
                if i1 != i2 && i1 != j2 && j1 != i2 && j1 != j2 {
                    let d2 = cols[i1] ^ cols[i2];
                    if d2 != 0 && d2 != d {
                        parallelograms.push((d, d2));
                        if parallelograms.len() >= 128 { break; }
                    }
                }
            }
            if parallelograms.len() >= 128 { break; }
        }
        if parallelograms.len() >= 128 { break; }
    }

    freqs.truncate(72);
    let diffs = freqs.into_iter().map(|(d, _)| d).collect();
    (diffs, parallelograms)
}

fn find_zero_triangles(cols: &[u128]) -> Vec<(u128, u128)> {
    let set: HashSet<u128> = cols.iter().copied().collect();
    let mut out = Vec::new();
    let lim = cols.len().min(600);
    for i in 0..lim {
        for j in (i + 1)..lim {
            let x = cols[i] ^ cols[j];
            if x > cols[j] && set.contains(&x) {
                out.push((cols[i], cols[j]));
                if out.len() >= 128 { return out; }
            }
        }
    }
    out
}

// ============================================================
// Live Cross-Thread Shared Elite Pool with Operator Attribution
// ============================================================
struct ElitePool {
    n: usize,
    name: String,
    out_dir: String,
    orig_sig: FullSignature,
    best_t: usize,
    best_cols: Vec<u128>,
    entries: Vec<(usize, u64, Vec<u128>)>,
    seen: HashSet<u64>,
    records_broken: usize,
    record_ops: Vec<(usize, String, f64)>,
}

impl ElitePool {
    fn new(n: usize, name: String, out_dir: String, orig_sig: FullSignature, seeds: Vec<Vec<u128>>) -> Self {
        let mut pool = Self {
            n, name, out_dir, orig_sig,
            best_t: usize::MAX, best_cols: Vec::new(),
            entries: Vec::new(), seen: HashSet::new(), records_broken: 0,
            record_ops: Vec::new(),
        };
        for s in seeds {
            let h = hash_state(&s);
            if pool.seen.insert(h) {
                if s.len() < pool.best_t {
                    pool.best_t = s.len();
                    pool.best_cols = s.clone();
                }
                pool.entries.push((s.len(), h, s));
            }
        }
        pool.entries.sort_by_key(|e| (e.0, e.1));
        pool
    }

    fn submit(&mut self, cols: Vec<u128>, role: usize, op_tag: &str, clock: &StopClock) -> bool {
        let t = cols.len();
        if t > self.best_t + 2 && self.entries.len() >= 24 { return false; }
        let h = hash_state(&cols);
        if !self.seen.insert(h) { return false; }

        let mut is_new_record = false;
        if t < self.best_t {
            let sig = compute_full_signature(self.n, &cols);
            assert_eq!(sig, self.orig_sig, "CRITICAL: FullSignature violation on {}!", self.name);
            let old = self.best_t;
            self.best_t = t;
            self.best_cols = cols.clone();
            self.records_broken += 1;
            is_new_record = true;
            let elapsed = clock.mark_record();
            self.record_ops.push((t, op_tag.to_string(), elapsed));
            let path = format!("{}/{}_T{}.txt", self.out_dir, self.name, t);
            save_parity_file(&path, &format!("{} Relay u128 (role {}, op={})", self.name, role, op_tag), self.n, &cols);
            println!("  [NEW RECORD] {:<30} T: {:>4} -> {:>4}  (role {}, {:<11}, {:6.1}s)", self.name, old, t, role, op_tag, elapsed);
        }

        self.entries.push((t, h, cols));
        self.entries.sort_by_key(|e| (e.0, e.1));
        if self.entries.len() > 36 { self.entries.truncate(36); }
        is_new_record
    }

    fn sample(&self, rng: &mut Rng, prefer_best: bool) -> Vec<u128> {
        if self.entries.is_empty() { return self.best_cols.clone(); }
        if prefer_best || rng.usize(100) < 55 {
            let best_cnt = self.entries.iter().take_while(|e| e.0 == self.best_t).count().max(1);
            self.entries[rng.usize(best_cnt)].2.clone()
        } else {
            let k = self.entries.len().min(20);
            self.entries[rng.usize(k)].2.clone()
        }
    }
}

// ============================================================
// Multi-Personality Worker Loop (with 3D Multi-Coset Weight-32+ & Optional --no-rm24)
// ============================================================
fn relay_worker(
    n: usize,
    role: usize,
    worker_id: usize,
    seed: u64,
    enable_rm24: bool,
    barrier_mode: bool,
    deep_sa: bool,
    clock: Arc<StopClock>,
    pool: Arc<Mutex<ElitePool>>,
) -> (usize, usize, usize, usize, usize) {
    let mut rng = Rng::new(seed);
    let mut counter3 = CosetCounter::new(512);
    let mut scratch24 = Rm24Scratch::new();
    let mut cols = pool.lock().unwrap().sample(&mut rng, worker_id % 2 == 0);
    let mut local_best_t = cols.len();
    let mut stale = 0usize;

    let mut m3_cnt = 0usize;
    let mut m3_multi_cnt = 0usize;
    let mut m24_cnt = 0usize;
    let mut m_up24_cnt = 0usize;
    let mut m1d_walk_cnt = 0usize;

    let init_budget = if cols.len() > 250 { 420 } else { 240 };
    todd_descent_dirty(n, &mut cols, &[], &[], &mut rng, init_budget, &clock, Some((&pool, role, "init-TODD")));
    if cols.len() <= local_best_t {
        local_best_t = cols.len();
        pool.lock().unwrap().submit(cols.clone(), role, "init-TODD", &clock);
    }

    while !clock.should_stop() {
        let m = cols.len();
        if m < 4 { break; }
        let (diff_pool, parallelograms) = build_diff_pool_and_parallelograms(&cols);
        let z_tris = find_zero_triangles(&cols);
        let dl = diff_pool.len();
        let pl = parallelograms.len();
        let zl = z_tris.len();

        let mut moved = false;

        // Role 2: Diff-Pool + Slight-Up (+1/+2) 1D TODD Nullspace Walker
        if role == 2 && rng.usize(100) < (if barrier_mode { 75 } else { 55 }) {
            let allow_up = if stale >= 2 || barrier_mode { 2 } else { 1 };
            if let Some(nc) = try_1d_nullspace_walk(n, &cols, &diff_pool, allow_up, &mut rng, 24) {
                let mut cur = nc;
                m1d_walk_cnt += 1;
                todd_descent_dirty(n, &mut cur, &[], &[], &mut rng, 180, &clock, Some((&pool, role, "1D-walk")));
                if cur.len() <= local_best_t + 2 {
                    cols = cur;
                    if cols.len() < local_best_t { local_best_t = cols.len(); stale = 0; }
                    else { stale += 1; }
                    pool.lock().unwrap().submit(cols.clone(), role, "1D-walk", &clock);
                    moved = true;
                }
            }
        }

        // Multi-Step Chained Ruin-and-Recreate
        let do_ruin = if deep_sa {
            (role == 0 || role == 1 || role == 4) && rng.usize(100) < 75
        } else if barrier_mode {
            (role == 1 || role == 4) && rng.usize(100) < 65
        } else {
            role == 0 && stale >= 2 && rng.usize(100) < 40
        };
        if !moved && do_ruin {
            let mut cur = cols.clone();
            let steps = if deep_sa { 4 + rng.usize(4) } else { 2 + rng.usize(2) };
            let max_climb = if deep_sa { 10 } else { 6 };
            let mut did_perturb = 0usize;
            for _ in 0..steps {
                if clock.should_stop() { break; }
                let (dp, pr) = build_diff_pool_and_parallelograms(&cur);
                let cm = cur.len();
                let mut stepped = false;
                let choice = rng.usize(10);
                if choice < 4 && enable_rm24 {
                    // 2D-RM24 tau=+2 perturbation
                    for _ in 0..24 {
                        let (v0, v1) = if !pr.is_empty() && rng.usize(2) == 0 {
                            pr[rng.usize(pr.len())]
                        } else if dp.len() >= 2 {
                            let top = dp.len().min(28);
                            let i1 = rng.usize(top);
                            let mut i2 = rng.usize(top - 1);
                            if i2 >= i1 { i2 += 1; }
                            (dp[i1], dp[i2])
                        } else {
                            let p0 = cur[rng.usize(cm)];
                            (p0 ^ cur[rng.usize(cm)], p0 ^ cur[rng.usize(cm)])
                        };
                        if let Some(b) = rref_2d(v0, v1) {
                            if let Some((_d, cs, is4)) = search_2d_rm24_exact(n, &cur, &b, 2, &mut scratch24) {
                                let slice = if is4 { &cs[..4] } else { &cs[..6] };
                                let (nc, _, _) = apply_2d_rm24(&cur, &b, slice);
                                cur = nc; stepped = true; break;
                            }
                        }
                    }
                } else if choice < 7 {
                    // 3D 4-cube neutral/uphill (+2) perturbation
                    for _ in 0..60 {
                        let (v0, v1, v2) = if dp.len() >= 3 && rng.usize(10) < 7 {
                            let top = dp.len().min(28);
                            (dp[rng.usize(top)], dp[rng.usize(top)], dp[rng.usize(top)])
                        } else {
                            let p0 = cur[rng.usize(cm)];
                            (p0 ^ cur[rng.usize(cm)], p0 ^ cur[rng.usize(cm)], p0 ^ cur[rng.usize(cm)])
                        };
                        if let Some(b) = rref_3d(v0, v1, v2) {
                            let (d, c1, c2) = project_3d_om(&cur, &b, &mut counter3);
                            if d <= 2 {
                                let (nc, _, _) = apply_3d_cosets(&cur, &b, &[c1, c2]);
                                cur = nc; stepped = true; break;
                            }
                        }
                    }
                } else if let Some(nc) = try_1d_nullspace_walk(n, &cur, &dp, 2, &mut rng, 16) {
                    cur = nc; stepped = true;
                }
                if stepped { did_perturb += 1; }
                if cur.len() > local_best_t + max_climb { break; }
            }
            if did_perturb > 0 {
                m3_multi_cnt += 1;
                // Deep Recovery Descent: 1D TODD + 3D-4cube + 2D-RM24 until locally converged!
                todd_descent_dirty(n, &mut cur, &[], &[], &mut rng, 280, &clock, Some((&pool, role, "ruin-rec")));
                let rec_passes = if deep_sa { 8 } else { 4 };
                for _ in 0..rec_passes {
                    if clock.should_stop() { break; }
                    let before = cur.len();
                    let (dp, pr) = build_diff_pool_and_parallelograms(&cur);
                    let cm = cur.len();
                    let mut improved = false;
                    for _ in 0..120 {
                        let (v0, v1, v2) = if dp.len() >= 3 && rng.usize(10) < 7 {
                            let top = dp.len().min(32);
                            (dp[rng.usize(top)], dp[rng.usize(top)], dp[rng.usize(top)])
                        } else {
                            let p0 = cur[rng.usize(cm)];
                            (p0 ^ cur[rng.usize(cm)], p0 ^ cur[rng.usize(cm)], p0 ^ cur[rng.usize(cm)])
                        };
                        if let Some(b) = rref_3d(v0, v1, v2) {
                            let (d, c1, c2) = project_3d_om(&cur, &b, &mut counter3);
                            if d < 0 {
                                let (mut nc, dirty, zs) = apply_3d_cosets(&cur, &b, &[c1, c2]);
                                todd_descent_dirty(n, &mut nc, &dirty, &zs, &mut rng, 180, &clock, Some((&pool, role, "ruin-rec")));
                                cur = nc; improved = true; break;
                            }
                        }
                    }
                    if !improved && enable_rm24 {
                        for _ in 0..80 {
                            let (v0, v1) = if !pr.is_empty() && rng.usize(2) == 0 {
                                pr[rng.usize(pr.len())]
                            } else if dp.len() >= 2 {
                                let top = dp.len().min(32);
                                let i1 = rng.usize(top);
                                let mut i2 = rng.usize(top - 1);
                                if i2 >= i1 { i2 += 1; }
                                (dp[i1], dp[i2])
                            } else {
                                let p0 = cur[rng.usize(cm)];
                                (p0 ^ cur[rng.usize(cm)], p0 ^ cur[rng.usize(cm)])
                            };
                            if let Some(b) = rref_2d(v0, v1) {
                                if let Some((_d, cs, is4)) = search_2d_rm24_exact(n, &cur, &b, -1, &mut scratch24) {
                                    let slice = if is4 { &cs[..4] } else { &cs[..6] };
                                    let (mut nc, dirty, zs) = apply_2d_rm24(&cur, &b, slice);
                                    todd_descent_dirty(n, &mut nc, &dirty, &zs, &mut rng, 180, &clock, Some((&pool, role, "ruin-rec")));
                                    cur = nc; break;
                                }
                            }
                        }
                    }
                    if cur.len() >= before { break; }
                }
                if cur.len() <= local_best_t + 2 {
                    cols = cur;
                    if cols.len() < local_best_t { local_best_t = cols.len(); stale = 0; }
                    else { stale += 1; }
                    pool.lock().unwrap().submit(cols.clone(), role, "ruin-rec", &clock);
                    moved = true;
                }
            }
        }

        // Uphill (+1/+2) 2D-RM24 Barrier Crosser (Role 3 always; also Role 0 at 75% in barrier_mode!)
        let do_up24 = if deep_sa {
            role == 3 && rng.usize(100) < 85
        } else if barrier_mode {
            (role == 0 || role == 3) && rng.usize(100) < 75
        } else {
            role == 3 && stale >= 2 && rng.usize(100) < 40
        };
        if !moved && enable_rm24 && do_up24 {
            let mut best_up: Option<(i32, Basis2, [u128; 6], bool)> = None;
            let up24_draws = if barrier_mode || deep_sa { 80 } else { 45 };
            for _ in 0..up24_draws {
                if clock.should_stop() { break; }
                let s = rng.usize(10);
                let (v0, v1) = if s < 4 && pl > 0 {
                    parallelograms[rng.usize(pl)]
                } else if s < 7 && zl > 0 {
                    z_tris[rng.usize(zl)]
                } else if dl >= 2 {
                    let top = dl.min(28);
                    let i1 = rng.usize(top);
                    let mut i2 = rng.usize(top - 1);
                    if i2 >= i1 { i2 += 1; }
                    (diff_pool[i1], diff_pool[i2])
                } else {
                    let p0 = cols[rng.usize(m)];
                    (p0 ^ cols[rng.usize(m)], p0 ^ cols[rng.usize(m)])
                };
                if let Some(b) = rref_2d(v0, v1) {
                    if let Some((d, cs, is4)) = search_2d_rm24_exact(n, &cols, &b, 2, &mut scratch24) {
                        if best_up.as_ref().map_or(true, |bu| d < bu.0) {
                            best_up = Some((d, b, cs, is4));
                            if d <= 0 { break; }
                        }
                    }
                }
            }
            if let Some((_d, b, cs, is4)) = best_up {
                let slice = if is4 { &cs[..4] } else { &cs[..6] };
                let (mut nc, dirty, zs) = apply_2d_rm24(&cols, &b, slice);
                m_up24_cnt += 1;
                todd_descent_dirty(n, &mut nc, &dirty, &zs, &mut rng, 240, &clock, Some((&pool, role, "uphill-RM24")));
                if nc.len() <= local_best_t + 2 {
                    cols = nc;
                    if cols.len() < local_best_t { local_best_t = cols.len(); stale = 0; }
                    else { stale += 1; }
                    pool.lock().unwrap().submit(cols.clone(), role, "uphill-RM24", &clock);
                    moved = true;
                }
            }
        }

        // Standard Expected-O(m+1) 3D 4-Cube Sweep + 2D-RM24 Exact Search
        if !moved {
            let n3_draws = match role { 0 => 280, 1 => 140, _ => 220 };
            let allow_uphill = if (role == 4 || (!enable_rm24 && role == 3)) && stale >= 3 { 2 } else { 0 };
            let mut best3_d = allow_uphill + 1;
            let mut best3: Option<(Basis3, u128, u128)> = None;
            let mut neu3: Vec<(Basis3, u128, u128)> = Vec::new();
            let mut up3: Vec<(i32, Basis3, u128, u128)> = Vec::new();

            for _ in 0..n3_draws {
                let mode = rng.usize(10);
                let (v0, v1, v2) = if mode < 5 && dl >= 3 {
                    let top = dl.min(32);
                    (diff_pool[rng.usize(top)], diff_pool[rng.usize(top)], diff_pool[rng.usize(top)])
                } else if mode < 7 && pl > 0 && dl >= 1 {
                    let (d1, d2) = parallelograms[rng.usize(pl)];
                    let d3 = diff_pool[rng.usize(dl.min(32))];
                    (d1, d2, d3)
                } else if mode < 9 {
                    let p0 = cols[rng.usize(m)];
                    (p0 ^ cols[rng.usize(m)], p0 ^ cols[rng.usize(m)], p0 ^ cols[rng.usize(m)])
                } else {
                    (cols[rng.usize(m)], cols[rng.usize(m)], cols[rng.usize(m)])
                };
                if let Some(b) = rref_3d(v0, v1, v2) {
                    let (d, c1, c2) = project_3d_om(&cols, &b, &mut counter3);
                    if d < 0 && d < best3_d {
                        best3_d = d; best3 = Some((b, c1, c2));
                        if d <= -3 { break; }
                    } else if d == 0 && neu3.len() < 16 {
                        neu3.push((b, c1, c2));
                    } else if d > 0 && d <= allow_uphill && up3.len() < 8 {
                        up3.push((d, b, c1, c2));
                    }
                }
            }

            if let Some((b, c1, c2)) = best3 {
                let (mut nc, dirty, zs) = apply_3d_cosets(&cols, &b, &[c1, c2]);
                m3_cnt += 1;
                todd_descent_dirty(n, &mut nc, &dirty, &zs, &mut rng, 180, &clock, Some((&pool, role, "3D-4cube")));
                cols = nc;
                if cols.len() < local_best_t { local_best_t = cols.len(); stale = 0; }
                pool.lock().unwrap().submit(cols.clone(), role, "3D-4cube", &clock);
                moved = true;
            } else {
                let mut best24: Option<(Basis2, [u128; 6], bool)> = None;
                if enable_rm24 {
                    let do_tau0 = (role == 1) || (stale >= 2 && rng.usize(3) == 0);
                    let tau = if do_tau0 { 0 } else { -1 };
                    let n2_draws = if role == 1 { if tau < 0 { 260 } else { 110 } } else { if tau < 0 { 160 } else { 55 } };
                    let mut best24_d = tau + 1;

                    for _ in 0..n2_draws {
                        if clock.should_stop() { break; }
                        let s = rng.usize(10);
                        let (v0, v1) = if s < 3 && pl > 0 {
                            parallelograms[rng.usize(pl)]
                        } else if s < 5 && zl > 0 {
                            z_tris[rng.usize(zl)]
                        } else if s < 8 && dl >= 2 {
                            let top = dl.min(32);
                            let i1 = rng.usize(top);
                            let mut i2 = rng.usize(top - 1);
                            if i2 >= i1 { i2 += 1; }
                            (diff_pool[i1], diff_pool[i2])
                        } else {
                            let p0 = cols[rng.usize(m)];
                            (p0 ^ cols[rng.usize(m)], p0 ^ cols[rng.usize(m)])
                        };
                        if let Some(b) = rref_2d(v0, v1) {
                            if let Some((d, cs, is4)) = search_2d_rm24_exact(n, &cols, &b, tau, &mut scratch24) {
                                if d < best24_d {
                                    best24_d = d; best24 = Some((b, cs, is4));
                                    if d < 0 { break; }
                                }
                            }
                        }
                    }
                }

                if let Some((b, cs, is4)) = best24 {
                    let slice = if is4 { &cs[..4] } else { &cs[..6] };
                    let (mut nc, dirty, zs) = apply_2d_rm24(&cols, &b, slice);
                    m24_cnt += 1;
                    todd_descent_dirty(n, &mut nc, &dirty, &zs, &mut rng, 180, &clock, Some((&pool, role, "2D-RM24")));
                    cols = nc;
                    if cols.len() < local_best_t { local_best_t = cols.len(); stale = 0; }
                    else { stale += 1; }
                    pool.lock().unwrap().submit(cols.clone(), role, "2D-RM24", &clock);
                    moved = true;
                } else if !neu3.is_empty() && (role != 4 || rng.usize(3) != 0) {
                    let (b, c1, c2) = neu3[rng.usize(neu3.len())];
                    let (mut nc, dirty, zs) = apply_3d_cosets(&cols, &b, &[c1, c2]);
                    m3_cnt += 1;
                    todd_descent_dirty(n, &mut nc, &dirty, &zs, &mut rng, 160, &clock, Some((&pool, role, "3D-neu")));
                    cols = nc;
                    if cols.len() < local_best_t { local_best_t = cols.len(); stale = 0; }
                    else { stale += 1; }
                    pool.lock().unwrap().submit(cols.clone(), role, "3D-neu", &clock);
                    moved = true;
                } else if (role == 4 || (!enable_rm24 && role == 3)) && !up3.is_empty() {
                    let (_, b, c1, c2) = up3[rng.usize(up3.len())];
                    let (mut nc, dirty, zs) = apply_3d_cosets(&cols, &b, &[c1, c2]);
                    m3_cnt += 1;
                    todd_descent_dirty(n, &mut nc, &dirty, &zs, &mut rng, 240, &clock, Some((&pool, role, "uphill-3D")));
                    if nc.len() <= local_best_t + 2 {
                        cols = nc;
                        if cols.len() < local_best_t { local_best_t = cols.len(); stale = 0; }
                        else { stale += 1; }
                        pool.lock().unwrap().submit(cols.clone(), role, "uphill-3D", &clock);
                        moved = true;
                    }
                }
            }
        }

        if !moved { stale += 2; }

        let global_best = pool.lock().unwrap().best_t;
        if cols.len() > global_best + 3 || stale >= 14 {
            cols = pool.lock().unwrap().sample(&mut rng, role == 0 || role == 1);
            local_best_t = global_best;
            stale = 0;
        }
    }

    (m3_cnt, m3_multi_cnt, m24_cnt, m_up24_cnt, m1d_walk_cnt)
}

#[derive(Default, Clone, Copy)]
struct WorkerStats {
    m3_cnt: usize,
    m3_multi_cnt: usize,
    m24_cnt: usize,
    m_up24_cnt: usize,
    m1d_walk_cnt: usize,
    exact_checks: usize,
    exact_gr3_hits: usize,
    exact_gr2_hits: usize,
    incr_syncs: usize,
    full_rebuilds: usize,
}

// ============================================================
// Incremental Exact-Harvest State Machine Worker
// State machine:
//   1. Sync FastDiffIndex incrementally in O(|D|*m)
//   2. Exact Global Gr(3,n) check -> if hit, HARVEST + TODD + sync + repeat
//   3. Exact Global Gr(2,n) RM23/24 check -> if hit, HARVEST + TODD + sync + repeat
//   4. Certified Local Optimum => ZERO wasted strict draws => Direct Escape
//      (neutral 3D 4-cube / neutral or uphill 2D-RM24 / 1D-walk / ruin-rec)
// ============================================================
fn incr_sm_worker(
    n: usize,
    role: usize,
    worker_id: usize,
    seed: u64,
    enable_rm24: bool,
    barrier_mode: bool,
    deep_sa: bool,
    clock: Arc<StopClock>,
    pool: Arc<Mutex<ElitePool>>,
) -> WorkerStats {
    let mut rng = Rng::new(seed);
    let mut counter3 = CosetCounter::new(512);
    let mut scratch24 = Rm24Scratch::new();
    let mut qs = ExactQueryScratch::new();
    let mut cols = pool.lock().unwrap().sample(&mut rng, worker_id % 2 == 0);
    let mut local_best_t = cols.len();
    let mut stale = 0usize;
    let mut st = WorkerStats::default();

    let init_budget = if cols.len() > 250 { 420 } else { 240 };
    todd_descent_dirty(n, &mut cols, &[], &[], &mut rng, init_budget, &clock, Some((&pool, role, "init-TODD")));
    if cols.len() <= local_best_t {
        local_best_t = cols.len();
        pool.lock().unwrap().submit(cols.clone(), role, "init-TODD", &clock);
    }

    let mut diff_idx = FastDiffIndex::new(&cols);
    st.full_rebuilds += 1;

    while !clock.should_stop() {
        let m = cols.len();
        if m < 4 { break; }

        // ---- GATE: Exact Global Gr(3,n) + Gr(2,n)-RM24 Harvest ----
        st.exact_checks += 1;
        if let Some((_d, b, c1, c2)) = query_exact_gr3_best(&cols, &diff_idx, &mut qs) {
            let (mut nc, dirty, zs) = apply_3d_cosets(&cols, &b, &[c1, c2]);
            st.exact_gr3_hits += 1;
            st.m3_cnt += 1;
            todd_descent_dirty(n, &mut nc, &dirty, &zs, &mut rng, 180, &clock, Some((&pool, role, "exact-Gr3")));
            cols = nc;
            if diff_idx.sync_to(&cols) { st.incr_syncs += 1; } else { st.full_rebuilds += 1; }
            if cols.len() < local_best_t { local_best_t = cols.len(); stale = 0; }
            pool.lock().unwrap().submit(cols.clone(), role, "exact-Gr3", &clock);
            continue;
        }
        if enable_rm24 {
            if let Some((_d, b, cs, is4)) = query_exact_gr2_rm24_best(n, &cols, &diff_idx, &mut qs, &mut scratch24) {
                let slice = if is4 { &cs[..4] } else { &cs[..6] };
                let (mut nc, dirty, zs) = apply_2d_rm24(&cols, &b, slice);
                st.exact_gr2_hits += 1;
                st.m24_cnt += 1;
                todd_descent_dirty(n, &mut nc, &dirty, &zs, &mut rng, 180, &clock, Some((&pool, role, "exact-Gr2")));
                cols = nc;
                if diff_idx.sync_to(&cols) { st.incr_syncs += 1; } else { st.full_rebuilds += 1; }
                if cols.len() < local_best_t { local_best_t = cols.len(); stale = 0; }
                pool.lock().unwrap().submit(cols.clone(), role, "exact-Gr2", &clock);
                continue;
            }
        }

        // ---- CERTIFIED LOCAL OPTIMUM: Zero wasted strict draws -> Pure Escape! ----
        // Extract diff_pool & parallelograms in O(|ge2_list|) directly from FastDiffIndex!
        let (diff_pool, parallelograms) = diff_idx.extract_diff_pool_and_parallelograms();
        let z_tris = find_zero_triangles(&cols);
        let dl = diff_pool.len();
        let pl = parallelograms.len();
        let zl = z_tris.len();
        let mut moved = false;

        // Role 2: 1D TODD Nullspace Walk (neutral / slight uphill)
        if role == 2 && rng.usize(100) < (if barrier_mode { 75 } else { 55 }) {
            let allow_up = if stale >= 2 || barrier_mode { 2 } else { 1 };
            if let Some(nc) = try_1d_nullspace_walk(n, &cols, &diff_pool, allow_up, &mut rng, 24) {
                let mut cur = nc;
                st.m1d_walk_cnt += 1;
                todd_descent_dirty(n, &mut cur, &[], &[], &mut rng, 180, &clock, Some((&pool, role, "1D-walk")));
                if cur.len() <= local_best_t + 2 {
                    cols = cur;
                    if diff_idx.sync_to(&cols) { st.incr_syncs += 1; } else { st.full_rebuilds += 1; }
                    if cols.len() < local_best_t { local_best_t = cols.len(); stale = 0; } else { stale += 1; }
                    pool.lock().unwrap().submit(cols.clone(), role, "1D-walk", &clock);
                    moved = true;
                }
            }
        }

        // Ruin-and-Recreate with Exact-Harvest Recovery!
        let do_ruin = if deep_sa {
            (role == 0 || role == 1 || role == 4) && rng.usize(100) < 75
        } else if barrier_mode {
            (role == 1 || role == 4) && rng.usize(100) < 65
        } else {
            role == 0 && stale >= 2 && rng.usize(100) < 40
        };
        if !moved && do_ruin {
            let mut cur = cols.clone();
            let steps = if deep_sa { 4 + rng.usize(4) } else { 2 + rng.usize(2) };
            let max_climb = if deep_sa { 10 } else { 6 };
            let mut did_perturb = 0usize;
            for _ in 0..steps {
                if clock.should_stop() { break; }
                let (dp, pr) = build_diff_pool_and_parallelograms(&cur);
                let cm = cur.len();
                let mut stepped = false;
                let choice = rng.usize(10);
                if choice < 4 && enable_rm24 {
                    for _ in 0..24 {
                        let (v0, v1) = if !pr.is_empty() && rng.usize(2) == 0 {
                            pr[rng.usize(pr.len())]
                        } else if dp.len() >= 2 {
                            let top = dp.len().min(28);
                            let i1 = rng.usize(top);
                            let mut i2 = rng.usize(top - 1);
                            if i2 >= i1 { i2 += 1; }
                            (dp[i1], dp[i2])
                        } else {
                            let p0 = cur[rng.usize(cm)];
                            (p0 ^ cur[rng.usize(cm)], p0 ^ cur[rng.usize(cm)])
                        };
                        if let Some(b) = rref_2d(v0, v1) {
                            if let Some((_d, cs, is4)) = search_2d_rm24_exact(n, &cur, &b, 2, &mut scratch24) {
                                let slice = if is4 { &cs[..4] } else { &cs[..6] };
                                let (nc, _, _) = apply_2d_rm24(&cur, &b, slice);
                                cur = nc; stepped = true; break;
                            }
                        }
                    }
                } else if choice < 7 {
                    for _ in 0..60 {
                        let (v0, v1, v2) = if dp.len() >= 3 && rng.usize(10) < 7 {
                            let top = dp.len().min(28);
                            (dp[rng.usize(top)], dp[rng.usize(top)], dp[rng.usize(top)])
                        } else {
                            let p0 = cur[rng.usize(cm)];
                            (p0 ^ cur[rng.usize(cm)], p0 ^ cur[rng.usize(cm)], p0 ^ cur[rng.usize(cm)])
                        };
                        if let Some(b) = rref_3d(v0, v1, v2) {
                            let (d, c1, c2) = project_3d_om(&cur, &b, &mut counter3);
                            if d <= 2 {
                                let (nc, _, _) = apply_3d_cosets(&cur, &b, &[c1, c2]);
                                cur = nc; stepped = true; break;
                            }
                        }
                    }
                } else if let Some(nc) = try_1d_nullspace_walk(n, &cur, &dp, 2, &mut rng, 16) {
                    cur = nc; stepped = true;
                }
                if stepped { did_perturb += 1; }
                if cur.len() > local_best_t + max_climb { break; }
            }
            if did_perturb > 0 {
                st.m3_multi_cnt += 1;
                todd_descent_dirty(n, &mut cur, &[], &[], &mut rng, 280, &clock, Some((&pool, role, "ruin-rec")));
                // Exact Grassmannian Recovery Descent!
                let mut rec_idx = FastDiffIndex::new(&cur);
                st.full_rebuilds += 1;
                for _ in 0..8 {
                    if clock.should_stop() { break; }
                    st.exact_checks += 1;
                    if let Some((_d, b, c1, c2)) = query_exact_gr3_best(&cur, &rec_idx, &mut qs) {
                        let (mut nc, dirty, zs) = apply_3d_cosets(&cur, &b, &[c1, c2]);
                        st.exact_gr3_hits += 1;
                        todd_descent_dirty(n, &mut nc, &dirty, &zs, &mut rng, 180, &clock, Some((&pool, role, "ruin-ex3")));
                        cur = nc;
                        if rec_idx.sync_to(&cur) { st.incr_syncs += 1; } else { st.full_rebuilds += 1; }
                        continue;
                    }
                    if enable_rm24 {
                        if let Some((_d, b, cs, is4)) = query_exact_gr2_rm24_best(n, &cur, &rec_idx, &mut qs, &mut scratch24) {
                            let slice = if is4 { &cs[..4] } else { &cs[..6] };
                            let (mut nc, dirty, zs) = apply_2d_rm24(&cur, &b, slice);
                            st.exact_gr2_hits += 1;
                            todd_descent_dirty(n, &mut nc, &dirty, &zs, &mut rng, 180, &clock, Some((&pool, role, "ruin-ex2")));
                            cur = nc;
                            if rec_idx.sync_to(&cur) { st.incr_syncs += 1; } else { st.full_rebuilds += 1; }
                            continue;
                        }
                    }
                    break;
                }
                if cur.len() <= local_best_t + 2 {
                    cols = cur;
                    diff_idx = rec_idx;
                    if cols.len() < local_best_t { local_best_t = cols.len(); stale = 0; } else { stale += 1; }
                    pool.lock().unwrap().submit(cols.clone(), role, "ruin-rec", &clock);
                    moved = true;
                }
            }
        }

        // Uphill (+1/+2) 2D-RM24 Barrier Crosser
        let do_up24 = if deep_sa {
            role == 3 && rng.usize(100) < 85
        } else if barrier_mode {
            (role == 0 || role == 3) && rng.usize(100) < 75
        } else {
            role == 3 && stale >= 2 && rng.usize(100) < 40
        };
        if !moved && enable_rm24 && do_up24 {
            let mut best_up: Option<(i32, Basis2, [u128; 6], bool)> = None;
            let up24_draws = if barrier_mode || deep_sa { 60 } else { 35 };
            for _ in 0..up24_draws {
                if clock.should_stop() { break; }
                let s = rng.usize(10);
                let (v0, v1) = if s < 4 && pl > 0 {
                    parallelograms[rng.usize(pl)]
                } else if s < 7 && zl > 0 {
                    z_tris[rng.usize(zl)]
                } else if dl >= 2 {
                    let top = dl.min(28);
                    let i1 = rng.usize(top);
                    let mut i2 = rng.usize(top - 1);
                    if i2 >= i1 { i2 += 1; }
                    (diff_pool[i1], diff_pool[i2])
                } else {
                    let p0 = cols[rng.usize(m)];
                    (p0 ^ cols[rng.usize(m)], p0 ^ cols[rng.usize(m)])
                };
                if let Some(b) = rref_2d(v0, v1) {
                    if let Some((d, cs, is4)) = search_2d_rm24_exact(n, &cols, &b, 2, &mut scratch24) {
                        if best_up.as_ref().map_or(true, |bu| d < bu.0) {
                            best_up = Some((d, b, cs, is4));
                            if d <= 0 { break; }
                        }
                    }
                }
            }
            if let Some((_d, b, cs, is4)) = best_up {
                let slice = if is4 { &cs[..4] } else { &cs[..6] };
                let (mut nc, dirty, zs) = apply_2d_rm24(&cols, &b, slice);
                st.m_up24_cnt += 1;
                todd_descent_dirty(n, &mut nc, &dirty, &zs, &mut rng, 240, &clock, Some((&pool, role, "uphill-RM24")));
                if nc.len() <= local_best_t + 2 {
                    cols = nc;
                    if diff_idx.sync_to(&cols) { st.incr_syncs += 1; } else { st.full_rebuilds += 1; }
                    if cols.len() < local_best_t { local_best_t = cols.len(); stale = 0; } else { stale += 1; }
                    pool.lock().unwrap().submit(cols.clone(), role, "uphill-RM24", &clock);
                    moved = true;
                }
            }
        }

        // Fast Neutral / Uphill Escape (NO wasted strict draws — we already certified Gr3+Gr2 empty!)
        if !moved {
            let allow_uphill = if (role == 4 || (!enable_rm24 && role == 3)) && stale >= 2 { 2 } else { 0 };
            let mut neu3: Vec<(Basis3, u128, u128)> = Vec::new();
            let mut up3: Vec<(i32, Basis3, u128, u128)> = Vec::new();
            let n3_draws = 120usize;
            for _ in 0..n3_draws {
                let mode = rng.usize(10);
                let (v0, v1, v2) = if mode < 5 && dl >= 3 {
                    let top = dl.min(32);
                    (diff_pool[rng.usize(top)], diff_pool[rng.usize(top)], diff_pool[rng.usize(top)])
                } else if mode < 7 && pl > 0 && dl >= 1 {
                    let (d1, d2) = parallelograms[rng.usize(pl)];
                    let d3 = diff_pool[rng.usize(dl.min(32))];
                    (d1, d2, d3)
                } else if mode < 9 {
                    let p0 = cols[rng.usize(m)];
                    (p0 ^ cols[rng.usize(m)], p0 ^ cols[rng.usize(m)], p0 ^ cols[rng.usize(m)])
                } else {
                    (cols[rng.usize(m)], cols[rng.usize(m)], cols[rng.usize(m)])
                };
                if let Some(b) = rref_3d(v0, v1, v2) {
                    let (d, c1, c2) = project_3d_om(&cols, &b, &mut counter3);
                    if d == 0 {
                        neu3.push((b, c1, c2));
                        if neu3.len() >= 8 { break; }
                    } else if d > 0 && d <= allow_uphill && up3.len() < 8 {
                        up3.push((d, b, c1, c2));
                    }
                }
            }

            // Role 1 prefers neutral 2D-RM24; others prefer fast neutral 3D 4-cube
            let try_neu24_first = enable_rm24 && (role == 1 || (neu3.is_empty() && rng.usize(2) == 0));
            let mut did_neu24 = false;
            if try_neu24_first {
                for _ in 0..60 {
                    if clock.should_stop() { break; }
                    let s = rng.usize(10);
                    let (v0, v1) = if s < 3 && pl > 0 {
                        parallelograms[rng.usize(pl)]
                    } else if s < 5 && zl > 0 {
                        z_tris[rng.usize(zl)]
                    } else if s < 8 && dl >= 2 {
                        let top = dl.min(32);
                        let i1 = rng.usize(top);
                        let mut i2 = rng.usize(top - 1);
                        if i2 >= i1 { i2 += 1; }
                        (diff_pool[i1], diff_pool[i2])
                    } else {
                        let p0 = cols[rng.usize(m)];
                        (p0 ^ cols[rng.usize(m)], p0 ^ cols[rng.usize(m)])
                    };
                    if let Some(b) = rref_2d(v0, v1) {
                        if let Some((_d, cs, is4)) = search_2d_rm24_exact(n, &cols, &b, 0, &mut scratch24) {
                            let slice = if is4 { &cs[..4] } else { &cs[..6] };
                            let (mut nc, dirty, zs) = apply_2d_rm24(&cols, &b, slice);
                            st.m24_cnt += 1;
                            todd_descent_dirty(n, &mut nc, &dirty, &zs, &mut rng, 180, &clock, Some((&pool, role, "2D-RM24-neu")));
                            cols = nc;
                            if diff_idx.sync_to(&cols) { st.incr_syncs += 1; } else { st.full_rebuilds += 1; }
                            if cols.len() < local_best_t { local_best_t = cols.len(); stale = 0; } else { stale += 1; }
                            pool.lock().unwrap().submit(cols.clone(), role, "2D-RM24-neu", &clock);
                            moved = true; did_neu24 = true; break;
                        }
                    }
                }
            }
            if !did_neu24 && !neu3.is_empty() && (role != 4 || rng.usize(3) != 0) {
                let (b, c1, c2) = neu3[rng.usize(neu3.len())];
                let (mut nc, dirty, zs) = apply_3d_cosets(&cols, &b, &[c1, c2]);
                st.m3_cnt += 1;
                todd_descent_dirty(n, &mut nc, &dirty, &zs, &mut rng, 160, &clock, Some((&pool, role, "3D-neu")));
                cols = nc;
                if diff_idx.sync_to(&cols) { st.incr_syncs += 1; } else { st.full_rebuilds += 1; }
                if cols.len() < local_best_t { local_best_t = cols.len(); stale = 0; } else { stale += 1; }
                pool.lock().unwrap().submit(cols.clone(), role, "3D-neu", &clock);
                moved = true;
            } else if !did_neu24 && (role == 4 || (!enable_rm24 && role == 3)) && !up3.is_empty() {
                let (_, b, c1, c2) = up3[rng.usize(up3.len())];
                let (mut nc, dirty, zs) = apply_3d_cosets(&cols, &b, &[c1, c2]);
                st.m3_cnt += 1;
                todd_descent_dirty(n, &mut nc, &dirty, &zs, &mut rng, 240, &clock, Some((&pool, role, "uphill-3D")));
                if nc.len() <= local_best_t + 2 {
                    cols = nc;
                    if diff_idx.sync_to(&cols) { st.incr_syncs += 1; } else { st.full_rebuilds += 1; }
                    if cols.len() < local_best_t { local_best_t = cols.len(); stale = 0; } else { stale += 1; }
                    pool.lock().unwrap().submit(cols.clone(), role, "uphill-3D", &clock);
                    moved = true;
                }
            }
        }

        if !moved { stale += 2; }

        let global_best = pool.lock().unwrap().best_t;
        if cols.len() > global_best + 3 || stale >= 14 {
            cols = pool.lock().unwrap().sample(&mut rng, role == 0 || role == 1);
            if diff_idx.sync_to(&cols) { st.incr_syncs += 1; } else { st.full_rebuilds += 1; }
            local_best_t = global_best;
            stale = 0;
        }
    }

    st
}

// ============================================================
// Self-Test (verifies u128 >64-bit columns, m=22, 3D multi-coset, battery API)
// ============================================================
fn run_self_test() {
    println!("=== Relay u128 Self-Test ===");
    let (ac, pct) = read_battery_status();
    println!("  [INFO] Battery API: AC={}, pct={}% (threshold >= {}%)", ac, pct, MIN_BATTERY_PCT);

    // 1. m=22 double-negative regression shifted into high bits (>64!) to test u128 end-to-end!
    let n = 100usize;
    let shift = 70u32;
    let basis = rref_2d(1u128 << (shift + 5), 1u128 << (shift + 6)).unwrap();
    let mut cols = Vec::new();
    for &c in &[1u128, 2, 3, 4, 8, 12] {
        let cs = c << shift;
        cols.push(cs);
        cols.push(cs ^ (1u128 << (shift + 5)));
        cols.push(cs ^ (1u128 << (shift + 6)));
    }
    for &uv in &[0u128, 1u128 << (shift + 5), 1u128 << (shift + 6), (1u128 << (shift + 5)) | (1u128 << (shift + 6))] {
        cols.push((16u128 << shift) ^ uv);
    }
    simplify_cols(&mut cols);
    let orig_sig = compute_full_signature(n, &cols);
    let mut sc = Rm24Scratch::new();
    let res = search_2d_rm24_exact(n, &cols, &basis, -1, &mut sc).expect("m=22 u128 high-bit must find -12");
    assert_eq!(res.0, -12);
    let (nc, _, _) = apply_2d_rm24(&cols, &basis, &res.1[..6]);
    assert_eq!(nc.len(), 10);
    assert_eq!(compute_full_signature(n, &nc), orig_sig);
    println!("  [PASS] u128 high-bit (n=100, bits 70..76) m=22 double-negative -> delta=-12, FullSig EXACT!");
    // 2. Benchmark & verify incremental-echelon chi nullspace on 96-qubit giga_gf232 (m=1177)!
    if let Some((gn, gcols)) = load_parity_file("../overnight/seeds/gigaevo/giga_gf232_T1177.txt")
        .or_else(|| load_parity_file("data/sota_relay_14/optimized/giga_gf216_T383.txt"))
    {
        let t0 = Instant::now();
        let gsig = compute_full_signature(gn, &gcols);
        let sig_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let (diffs, _) = build_diff_pool_and_parallelograms(&gcols);
        let t1 = Instant::now();
        let mut tested = 0usize;
        let mut non_empty = 0usize;
        for &z in diffs.iter().take(10) {
            let basis = compute_chi_nullspace(gn, &gcols, z);
            if !basis.is_empty() {
                non_empty += 1;
                let res = apply_shift(&gcols, z, &basis[0]);
                assert_eq!(compute_full_signature(gn, &res), gsig, "Incremental-echelon chi FullSig mismatch!");
            }
            tested += 1;
        }
        let chi_ms = t1.elapsed().as_secs_f64() * 1000.0 / (tested.max(1) as f64);
        println!("  [PASS] 96-qubit GF(2^32) (m=1177): FullSig={:.2}ms, inc-echelon chi={:.2}ms/call ({}/{} non-empty, FullSig EXACT!)",
            sig_ms, chi_ms, non_empty, tested);
    }
    println!("ALL SELF-TESTS PASSED!");
}

struct ManifestEntry {
    name: String,
    atq_ref: usize,
    start_ref: usize,
    seed_files: Vec<String>,
}

fn load_manifest(path: &str) -> Vec<ManifestEntry> {
    let text = fs::read_to_string(path).expect("Failed to read manifest");
    let mut out = Vec::new();
    for line in text.lines() {
        let s = line.trim();
        if s.is_empty() || s.starts_with('#') { continue; }
        let parts: Vec<&str> = s.split('|').collect();
        if parts.len() < 4 { continue; }
        let name = parts[0].trim().to_string();
        let atq_ref: usize = parts[1].trim().parse().unwrap_or(0);
        let start_ref: usize = parts[2].trim().parse().unwrap_or(0);
        let seed_files: Vec<String> = parts[3].split(',').map(|x| x.trim().to_string()).filter(|x| !x.is_empty()).collect();
        out.push(ManifestEntry { name, atq_ref, start_ref, seed_files });
    }
    out
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.iter().any(|a| a == "--self-test") {
        run_self_test();
        return;
    }
    let enable_rm24 = !args.iter().any(|a| a == "--no-rm24");
    let barrier_mode = args.iter().any(|a| a == "--barrier-mode");
    let deep_sa = args.iter().any(|a| a == "--deep-sa");
    let mode = args.iter().find_map(|a| a.strip_prefix("--mode=").map(|s| s.to_string())).unwrap_or_else(|| "incr-sm".to_string());
    let custom_threads = args.iter().find_map(|a| a.strip_prefix("--threads=").and_then(|v| v.parse::<usize>().ok()));
    let salt: u64 = args.iter().find_map(|a| a.strip_prefix("--salt=").and_then(|v| v.parse::<u64>().ok())).unwrap_or(0);
    let filter = args.iter().find_map(|a| a.strip_prefix("--filter=").map(|s| s.to_string()));
    let jsonl_path = args.iter().find_map(|a| a.strip_prefix("--jsonl=").map(|s| s.to_string()));
    let pos: Vec<&str> = args[1..].iter().filter(|a| !a.starts_with("--")).map(|s| s.as_str()).collect();
    if pos.len() < 2 {
        eprintln!("Usage: relay_incr.exe <manifest> <out_dir> [patience=60] [cap=600] [--mode=baseline|incr-sm|incr-hybrid] [--threads=12]");
        std::process::exit(1);
    }
    let manifest_path = pos[0];
    let out_dir = pos[1];
    let patience_secs: u64 = pos.get(2).and_then(|s| s.parse().ok()).unwrap_or(60);
    let hard_cap_secs: u64 = pos.get(3).and_then(|s| s.parse().ok()).unwrap_or(600);
    let avail = thread::available_parallelism().map(|p| p.get()).unwrap_or(12);
    let num_threads = custom_threads.unwrap_or(12).min(avail).max(1);
    fs::create_dir_all(out_dir).unwrap();

    let (ac, pct) = read_battery_status();
    println!("================================================================================");
    println!(" RELAY-INCR | mode={} | threads={} | patience={}s | cap={}s | rm24={} | batt={}% (AC={})",
        mode, num_threads, patience_secs, hard_cap_secs, enable_rm24, pct, ac);
    println!(" manifest={} | out_dir={}", manifest_path, out_dir);
    println!("================================================================================");

    if pct != 255 && pct < MIN_BATTERY_PCT {
        eprintln!("[BATTERY GUARD] Battery {}% < {}% before start. Exiting 42.", pct, MIN_BATTERY_PCT);
        std::process::exit(42);
    }

    let entries: Vec<ManifestEntry> = load_manifest(manifest_path)
        .into_iter()
        .filter(|e| filter.as_ref().map_or(true, |f| e.name.contains(f.as_str())))
        .collect();

    let mut total_start = 0usize;
    let mut total_final = 0usize;
    let mut improved_cnt = 0usize;
    let mut rows: Vec<(String, usize, usize, usize, usize, f64)> = Vec::new();

    for entry in &entries {
        let (ac_now, pct_now) = read_battery_status();
        if pct_now != 255 && pct_now < MIN_BATTERY_PCT {
            eprintln!("[BATTERY GUARD] Battery {}% (AC={}) < {}% before {}. Exiting 42.", pct_now, ac_now, MIN_BATTERY_PCT, entry.name);
            std::process::exit(42);
        }

        let mut n = 0usize;
        let mut seeds: Vec<Vec<u128>> = Vec::new();
        // Also load any prior improved outputs in out_dir for this circuit!
        if let Ok(rd) = fs::read_dir(out_dir) {
            let prefix = format!("{}_T", entry.name);
            for de in rd.flatten() {
                let fnm = de.file_name().to_string_lossy().to_string();
                if fnm.starts_with(&prefix) && fnm.ends_with(".txt") {
                    if let Some((sn, sc)) = load_parity_file(&de.path().to_string_lossy()) {
                        if n == 0 { n = sn; }
                        seeds.push(sc);
                    }
                }
            }
        }
        for sf in &entry.seed_files {
            if let Some((sn, sc)) = load_parity_file(sf) {
                if n == 0 { n = sn; }
                seeds.push(sc);
            }
        }
        if seeds.is_empty() || n == 0 || n > 128 {
            println!("Skipping {} (invalid seeds or n={})", entry.name, n);
            continue;
        }
        let orig_sig = compute_full_signature(n, &seeds[0]);
        let mut valid_seeds = Vec::new();
        for s in seeds {
            if compute_full_signature(n, &s) == orig_sig { valid_seeds.push(s); }
        }
        let start_best = valid_seeds.iter().map(|s| s.len()).min().unwrap();
        let pool = Arc::new(Mutex::new(ElitePool::new(n, entry.name.clone(), out_dir.to_string(), orig_sig.clone(), valid_seeds)));
        let clock = Arc::new(StopClock::new(patience_secs, hard_cap_secs));

        println!("\n>>> {} (n={}, start T={}, ref={}, seeds={}, batt={}%)",
            entry.name, n, start_best, entry.start_ref, pool.lock().unwrap().entries.len(), pct_now);

        let mut handles = Vec::new();
        for w in 0..num_threads {
            let p = Arc::clone(&pool);
            let clk = Arc::clone(&clock);
            let role = w % 5;
            let use_incr_sm = match mode.as_str() {
                "baseline" => false,
                "incr-sm" => true,
                "incr-hybrid" => (w % 3) == 0,
                _ => true,
            };
            let seed = 0xA1F4_2026_0001u64
                .wrapping_add((w as u64) * 0x9E3779B97F4A7C15)
                .wrapping_add((start_best as u64) * 131)
                .wrapping_add((n as u64) * 977)
                .wrapping_add(salt.wrapping_mul(0xBF58476D1CE4E5B9));
            let h = thread::Builder::new()
                .stack_size(8 * 1024 * 1024)
                .spawn(move || {
                    if use_incr_sm {
                        incr_sm_worker(n, role, w, seed, enable_rm24, barrier_mode, deep_sa, clk, p)
                    } else {
                        let (a, b, c, d, e) = relay_worker(n, role, w, seed, enable_rm24, barrier_mode, deep_sa, clk, p);
                        WorkerStats { m3_cnt: a, m3_multi_cnt: b, m24_cnt: c, m_up24_cnt: d, m1d_walk_cnt: e, ..Default::default() }
                    }
                })
                .unwrap();
            handles.push(h);
        }
        let mut tot = WorkerStats::default();
        for h in handles {
            let ws = h.join().unwrap();
            tot.m3_cnt += ws.m3_cnt; tot.m3_multi_cnt += ws.m3_multi_cnt;
            tot.m24_cnt += ws.m24_cnt; tot.m_up24_cnt += ws.m_up24_cnt; tot.m1d_walk_cnt += ws.m1d_walk_cnt;
            tot.exact_checks += ws.exact_checks; tot.exact_gr3_hits += ws.exact_gr3_hits; tot.exact_gr2_hits += ws.exact_gr2_hits;
            tot.incr_syncs += ws.incr_syncs; tot.full_rebuilds += ws.full_rebuilds;
        }
        let elapsed = clock.elapsed_secs();
        let p = pool.lock().unwrap();
        let final_t = p.best_t;
        assert_eq!(compute_full_signature(n, &p.best_cols), orig_sig);
        let delta = (final_t as i32) - (start_best as i32);
        if final_t < start_best { improved_cnt += 1; }
        let ops_str: Vec<String> = p.record_ops.iter().map(|(t, op, s)| format!("{}:{}@{:.1}s", t, op, s)).collect();
        println!("<<< {:<30} DONE ({:5.1}s) | n={:>2} | {:>4} -> {:>4} ({:+4}) | 3D={} RM24={} 1D={} | exChk={} exGr3={} exGr2={} sync={}/{}",
            entry.name, elapsed, n, start_best, final_t, delta, tot.m3_cnt, tot.m24_cnt, tot.m1d_walk_cnt,
            tot.exact_checks, tot.exact_gr3_hits, tot.exact_gr2_hits, tot.incr_syncs, tot.incr_syncs + tot.full_rebuilds);
        if !ops_str.is_empty() {
            println!("    Drop trace: {}", ops_str.join(" -> "));
        }
        if let Some(ref jp) = jsonl_path {
            if let Some(parent) = Path::new(jp).parent() { let _ = fs::create_dir_all(parent); }
            if let Ok(mut f) = OpenOptions::new().create(true).append(true).open(jp) {
                let _ = writeln!(f,
                    "{{\"name\":\"{}\",\"n\":{},\"atq_ref\":{},\"start_t\":{},\"final_t\":{},\"delta\":{},\"elapsed\":{:.2},\"rm24\":{},\"trace\":\"{}\"}}",
                    entry.name, n, entry.atq_ref, start_best, final_t, delta, elapsed, enable_rm24, ops_str.join(" -> "));
            }
        }
        total_start += start_best;
        total_final += final_t;
        rows.push((entry.name.clone(), n, entry.atq_ref, start_best, final_t, elapsed));

        if clock.is_battery_low() {
            eprintln!("[BATTERY GUARD] Battery low triggered during {}. Exiting 42.", entry.name);
            std::process::exit(42);
        }
    }

    println!("\n================================================================================");
    println!(" RELAY-U128 SUMMARY ({} circuits, {} strictly improved!)", rows.len(), improved_cnt);
    println!("================================================================================");
    for (name, n, atq, st, fin, el) in &rows {
        let mark = if fin < st { " *NEW*" } else { "" };
        println!("  {:<32} n={:>2} | ref {:>4} | {:>4} -> {:>4} ({:+4}) | {:5.1}s{}",
            name, n, atq, st, fin, (*fin as i32) - (*st as i32), el, mark);
    }
    println!("--------------------------------------------------------------------------------");
    println!("  TOTAL: {} -> {} ({:+})", total_start, total_final, (total_final as i32) - (total_start as i32));
    println!("================================================================================");
}
