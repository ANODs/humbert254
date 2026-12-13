//! Module 5 — `dudect`-Style Fisher–Yates Interleaved Welch $t$-Test Timing Leakage Harness.
//!
//! Design:
//! - Generates an exact balanced class schedule (`N` class-0 + `N` class-1) shuffled via
//!   deterministic Fisher–Yates permutation BEFORE any timing begins.
//! - Pre-populates uniform input buffers for all `2*N` trials BEFORE the measurement loop so
//!   ZERO RNG or class-branching asymmetry contaminates the timed window.
//! - Runs a warmup pass before recording timestamps (`std::time::Instant`).
//! - Computes BOTH raw Welch's $t$-statistic (`t_raw`) AND 95th-percentile top-tail cropped
//!   Welch's $t$-statistic (`t_crop95`, standard `dudect` OS-jitter filter), plus class means,
//!   overall median latency, and pass/fail status against `|t_crop95| < 4.5`.

use core::hint::black_box;
use std::time::Instant;

pub const DUDECT_THRESHOLD: f64 = 4.5;

#[derive(Clone, Debug)]
pub struct DudectReport {
    pub name: String,
    pub samples_per_class: usize,
    pub batch: usize,
    pub t_raw: f64,
    pub t_crop95: f64,
    pub mean_class0_ns: f64,
    pub mean_class1_ns: f64,
    pub median_op_ns: f64,
}

impl DudectReport {
    pub fn passed_ct(&self) -> bool {
        self.t_crop95.abs() < DUDECT_THRESHOLD
    }

    pub fn format_row(&self, expected_ct: bool) -> String {
        let verdict = if expected_ct {
            if self.passed_ct() { "PASS (CT)" } else { "FAIL (LEAK!)" }
        } else if self.t_crop95.abs() >= DUDECT_THRESHOLD {
            "DETECTED LEAK (VT)"
        } else {
            "INCONCLUSIVE (VT)"
        };
        let lat_str = if self.median_op_ns >= 1_000_000.0 {
            format!("{:8.3} ms", self.median_op_ns / 1e6)
        } else if self.median_op_ns >= 1_000.0 {
            format!("{:8.2} us", self.median_op_ns / 1e3)
        } else {
            format!("{:8.1} ns", self.median_op_ns)
        };
        format!(
            "{:<36} | N={:<5} b={:<3} | t_raw={:+8.2} | t_crop95={:+8.2} | med={} | {}",
            self.name,
            self.samples_per_class,
            self.batch,
            self.t_raw,
            self.t_crop95,
            lat_str,
            verdict
        )
    }
}

fn welch_t_slice(sa: &[f64], sb: &[f64]) -> f64 {
    let na = sa.len() as f64;
    let nb = sb.len() as f64;
    if na < 2.0 || nb < 2.0 {
        return 0.0;
    }
    let ma = sa.iter().sum::<f64>() / na;
    let mb = sb.iter().sum::<f64>() / nb;
    let va = sa.iter().map(|x| (x - ma) * (x - ma)).sum::<f64>() / (na - 1.0);
    let vb = sb.iter().map(|x| (x - mb) * (x - mb)).sum::<f64>() / (nb - 1.0);
    let denom = (va / na + vb / nb).sqrt();
    if denom == 0.0 {
        0.0
    } else {
        (ma - mb) / denom
    }
}

fn median_f64(vals: &[f64]) -> f64 {
    let mut s = vals.to_vec();
    s.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let n = s.len();
    if n % 2 == 1 {
        s[n / 2]
    } else {
        0.5 * (s[n / 2 - 1] + s[n / 2])
    }
}

/// Deterministic Fisher–Yates balanced schedule of `samples_per_class` zeros and `samples_per_class` ones.
pub fn fisher_yates_classes(samples_per_class: usize, seed: u64) -> Vec<u8> {
    let n_total = 2 * samples_per_class;
    let mut classes = Vec::with_capacity(n_total);
    for i in 0..n_total {
        classes.push((i & 1) as u8);
    }
    let mut st = seed ^ 0x9e37_79b9_7f4a_7c15;
    for i in (1..n_total).rev() {
        st = st
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        let j = ((st ^ (st >> 33)) as usize) % (i + 1);
        classes.swap(i, j);
    }
    classes
}

/// Run a Fisher–Yates interleaved `dudect` Welch $t$-test over pre-built uniform input buffer `inputs`
/// paired with balanced `classes` (`0` = fixed/skewed class, `1` = random/dense class).
///
/// `exec_fn` executes ONE invocation on `&T` and returns a `u64` sink value to prevent dead-code elimination.
pub fn run_dudect_interleaved<T, F>(
    name: &str,
    classes: &[u8],
    inputs: &[T],
    batch: usize,
    warmup: usize,
    mut exec_fn: F,
) -> DudectReport
where
    F: FnMut(&T) -> u64,
{
    assert_eq!(classes.len(), inputs.len());
    let n_total = classes.len();
    let samples_per_class = n_total / 2;

    let mut sink = 0u64;
    for i in 0..warmup.min(n_total) {
        sink ^= exec_fn(black_box(&inputs[i]));
    }
    black_box(sink);

    let mut t0_vec = Vec::with_capacity(samples_per_class);
    let mut t1_vec = Vec::with_capacity(samples_per_class);
    let mut all_per_op = Vec::with_capacity(n_total);

    for i in 0..n_total {
        let inp = black_box(&inputs[i]);
        let start = Instant::now();
        let mut acc = 0u64;
        for _ in 0..batch {
            acc ^= exec_fn(black_box(inp));
        }
        let elapsed = start.elapsed().as_nanos() as f64;
        sink ^= acc;
        all_per_op.push(elapsed / (batch as f64));
        if classes[i] == 0 {
            t0_vec.push(elapsed);
        } else {
            t1_vec.push(elapsed);
        }
    }
    black_box(sink);

    let t_raw = welch_t_slice(&t0_vec, &t1_vec);

    let mut a_sorted = t0_vec.clone();
    let mut b_sorted = t1_vec.clone();
    a_sorted.sort_by(|x, y| x.partial_cmp(y).unwrap());
    b_sorted.sort_by(|x, y| x.partial_cmp(y).unwrap());
    let trim_a = ((a_sorted.len() * 95) / 100).max(2);
    let trim_b = ((b_sorted.len() * 95) / 100).max(2);
    let sa = &a_sorted[..trim_a];
    let sb = &b_sorted[..trim_b];
    let t_crop95 = welch_t_slice(sa, sb);

    let mean_class0_ns = (sa.iter().sum::<f64>() / (sa.len() as f64)) / (batch as f64);
    let mean_class1_ns = (sb.iter().sum::<f64>() / (sb.len() as f64)) / (batch as f64);
    let median_op_ns = median_f64(&all_per_op);

    DudectReport {
        name: name.to_string(),
        samples_per_class,
        batch,
        t_raw,
        t_crop95,
        mean_class0_ns,
        mean_class1_ns,
        median_op_ns,
    }
}
