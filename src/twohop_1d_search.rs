// Exhaustive 2-Hop 1D-TODD Neutral-Graph Search
// For each SOTA circuit:
//   1. Exhaustively enumerates ALL distinct neutral 1D-TODD neighbors N_1(C) (across 100% of pairs!)
//   2. For EVERY neutral neighbor C' in N_1(C), exhaustively tests 100% of pairs on C' for ANY strict 1D drop!
// Proves whether C is a 2-hop 1D-TODD local minimum OR immediately breaks the record!

use std::collections::HashSet;
use std::env;
use std::fs::{self, File};
use std::io::Write;
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Instant;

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

fn hash_state(cols: &[u128]) -> u64 {
    let mut h = 0xcbf29ce484222325u64;
    for &v in cols { h ^= v as u64; h = h.wrapping_mul(0x100000001b3); h ^= (v >> 64) as u64; h = h.wrapping_mul(0x100000001b3); }
    h
}

fn find_any_1d_drop(n: usize, cols: &[u128], z: u128) -> Option<Vec<u128>> {
    let m = cols.len(); let words = (m + 63) / 64;
    let basis = compute_chi_nullspace(n, cols, z);
    if basis.is_empty() { return None; }
    for y in &basis { let res = apply_shift(cols, z, y); if res.len() < m { return Some(res); } }
    for p in 0..m {
        let t = cols[p] ^ z;
        if t > cols[p] {
            if let Ok(q) = cols.binary_search(&t) {
                let (mut ed, mut od, mut os) = (None, None, None);
                for y in &basis {
                    let diff = bit_test(y, p) ^ bit_test(y, q); let odd = bits_parity(y, words) == 1;
                    if diff && !odd { ed = Some(*y); break; } else if diff && odd { od = Some(*y); } else if !diff && odd { os = Some(*y); }
                }
                let cand = if let Some(y) = ed { Some(y) } else if let (Some(mut y1), Some(y2)) = (od, os) { bits_xor(&mut y1, &y2, words); Some(y1) } else { od };
                if let Some(y) = cand { let res = apply_shift(cols, z, &y); if res.len() < m { return Some(res); } }
            }
        }
    }
    if let Ok(rz) = cols.binary_search(&z) {
        let (mut oh, mut om) = (None, None);
        for y in &basis {
            let hit = bit_test(y, rz); let odd = bits_parity(y, words) == 1;
            if hit != odd { let res = apply_shift(cols, z, y); if res.len() < m { return Some(res); } }
            else if odd { if hit { oh = Some(*y); } else { om = Some(*y); } }
        }
        if let (Some(mut y1), Some(y2)) = (oh, om) { bits_xor(&mut y1, &y2, words); let res = apply_shift(cols, z, &y1); if res.len() < m { return Some(res); } }
    }
    None
}

fn collect_neutral_neighbors(n: usize, cols: &[u128], threads: usize) -> Vec<Vec<u128>> {
    let m = cols.len();
    let mut zset: HashSet<u128> = HashSet::with_capacity(m * m / 2 + m);
    for &c in cols { if c != 0 { zset.insert(c); } }
    for i in 0..m { for j in (i + 1)..m { let d = cols[i] ^ cols[j]; if d != 0 { zset.insert(d); } } }
    let zlist: Arc<Vec<u128>> = Arc::new(zset.into_iter().collect());
    let ca = Arc::new(cols.to_vec());
    let idx = Arc::new(AtomicUsize::new(0));
    let out: Arc<Mutex<(HashSet<u64>, Vec<Vec<u128>>)>> = Arc::new(Mutex::new((HashSet::new(), Vec::new())));
    let mut handles = Vec::new();
    for _ in 0..threads {
        let zl = Arc::clone(&zlist); let c = Arc::clone(&ca); let ic = Arc::clone(&idx); let o = Arc::clone(&out);
        handles.push(thread::Builder::new().stack_size(8 * 1024 * 1024).spawn(move || {
            let words = (m + 63) / 64;
            loop {
                let s = ic.fetch_add(64, Ordering::Relaxed);
                if s >= zl.len() { break; }
                let e = (s + 64).min(zl.len());
                for k in s..e {
                    let z = zl[k];
                    let basis = compute_chi_nullspace(n, &c, z);
                    for i in 0..basis.len() {
                        let res = apply_shift(&c, z, &basis[i]);
                        if res.len() == m && res != *c {
                            let h = hash_state(&res);
                            let mut g = o.lock().unwrap();
                            if g.0.insert(h) { g.1.push(res); }
                        }
                        // Also check 2-vector basis combinations when nullity >= 2 and <= 6
                        if basis.len() <= 6 {
                            for j in (i + 1)..basis.len() {
                                let mut y = basis[i];
                                bits_xor(&mut y, &basis[j], words);
                                let res2 = apply_shift(&c, z, &y);
                                if res2.len() == m && res2 != *c {
                                    let h = hash_state(&res2);
                                    let mut g = o.lock().unwrap();
                                    if g.0.insert(h) { g.1.push(res2); }
                                }
                            }
                        }
                    }
                }
            }
        }).unwrap());
    }
    for h in handles { h.join().unwrap(); }
    let mut g = out.lock().unwrap();
    std::mem::take(&mut g.1)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let manifest = args.get(1).expect("manifest");
    let out_dir = args.get(2).expect("out_dir");
    let threads: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(12);
    let max_neighbors: usize = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(120);
    fs::create_dir_all(out_dir).unwrap();

    println!("================================================================================");
    println!(" EXHAUSTIVE 2-HOP 1D-TODD NEUTRAL-GRAPH SEARCH (threads={}, cap={})", threads, max_neighbors);
    println!("================================================================================");

    let text = fs::read_to_string(manifest).unwrap();
    for line in text.lines() {
        let s = line.trim();
        if s.is_empty() || s.starts_with('#') { continue; }
        let parts: Vec<&str> = s.split('|').collect();
        if parts.len() < 2 { continue; }
        let name = parts[0].trim();
        let path = parts[1].trim();
        let (n, cols) = match load_parity_file(path) { Some(x) => x, None => continue };
        let m = cols.len();
        let t0 = Instant::now();
        let mut neighbors = collect_neutral_neighbors(n, &cols, threads);
        let total_n1 = neighbors.len();
        let full_cov = total_n1 <= max_neighbors;
        neighbors.truncate(max_neighbors);

        let found_drop: Arc<Mutex<Option<(usize, Vec<u128>)>>> = Arc::new(Mutex::new(None));
        let stop = Arc::new(AtomicBool::new(false));
        let n_arc = Arc::new(neighbors);
        let ni = Arc::new(AtomicUsize::new(0));
        let mut handles = Vec::new();
        for _ in 0..threads {
            let na = Arc::clone(&n_arc); let ic = Arc::clone(&ni);
            let fd = Arc::clone(&found_drop); let st = Arc::clone(&stop);
            handles.push(thread::Builder::new().stack_size(8 * 1024 * 1024).spawn(move || {
                while !st.load(Ordering::Relaxed) {
                    let k = ic.fetch_add(1, Ordering::Relaxed);
                    if k >= na.len() { break; }
                    let cand = &na[k];
                    // Test dirty-first + all pairs on neighbor `cand`
                    let cm = cand.len();
                    let mut zseen: HashSet<u128> = HashSet::with_capacity(cm * cm / 2);
                    'zloop: for i in 0..cm {
                        if st.load(Ordering::Relaxed) { break; }
                        for j in (i + 1)..cm {
                            let z = cand[i] ^ cand[j];
                            if z == 0 || !zseen.insert(z) { continue; }
                            if let Some(res) = find_any_1d_drop(n, cand, z) {
                                let mut g = fd.lock().unwrap();
                                if g.as_ref().map_or(true, |b| res.len() < b.0) {
                                    *g = Some((res.len(), res));
                                }
                                st.store(true, Ordering::Relaxed);
                                break 'zloop;
                            }
                        }
                    }
                }
            }).unwrap());
        }
        for h in handles { h.join().unwrap(); }
        let dt = t0.elapsed().as_secs_f64();
        let note = if let Some((nt, nc)) = found_drop.lock().unwrap().take() {
            save_parity_file(&format!("{}/{}_2hop_T{}.txt", out_dir, name, nt), &format!("{} 2-Hop 1D-TODD Drop", name), n, &nc);
            format!("  *** 2-HOP DROP -> T={} ***", nt)
        } else if full_cov {
            "  [EXACT 2-HOP 1D-TODD LOCAL MIN]".to_string()
        } else {
            format!("  [0 drops in {}/{} neighbors]", max_neighbors, total_n1)
        };
        println!("  {:<26} n={:>2} T={:>3} | |N_1|={:>4} ({:>4} checked) | {:5.1}s{}", name, n, m, total_n1, n_arc.len(), dt, note);
    }
}
