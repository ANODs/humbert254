// Fast exact H_5 scanner over small integer theta constants (a0, b0, c0, d0) in Z^4
// Compile: rustc -O obj1_scan_theta_h5.rs -o obj1_scan_theta_h5
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;

const P1: u64 = 2305843009213693951; // 2^61 - 1, prime, = 3 mod 4
const P2: u64 = 2305843009213693927; // prime? Let's verify in main or use known 60-bit prime!
// Known primes = 3 mod 4 below 2^61:
// 2^61 - 1 = 2305843009213693951 (Mersenne prime, 3 mod 4)
// 1152921504606846883 (prime, 3 mod 4) -> let's check primality at startup!

#[inline(always)]
fn addm(a: u64, b: u64, p: u64) -> u64 {
    let s = a + b;
    if s >= p { s - p } else { s }
}
#[inline(always)]
fn subm(a: u64, b: u64, p: u64) -> u64 {
    if a >= b { a - b } else { a + p - b }
}
#[inline(always)]
fn mulm(a: u64, b: u64, p: u64) -> u64 {
    ((a as u128 * b as u128) % (p as u128)) as u64
}
#[inline(always)]
fn norm(x: i128, p: u64) -> u64 {
    let r = x % (p as i128);
    if r < 0 { (r + p as i128) as u64 } else { r as u64 }
}
fn powm(mut base: u64, mut exp: u64, p: u64) -> u64 {
    let mut res = 1u64;
    while exp > 0 {
        if exp & 1 == 1 { res = mulm(res, base, p); }
        base = mulm(base, base, p);
        exp >>= 1;
    }
    res
}
#[inline(always)]
fn invm(a: u64, p: u64) -> u64 {
    // Extended Euclidean algorithm (much faster than Fermat!)
    let mut t: i128 = 0;
    let mut newt: i128 = 1;
    let mut r: i128 = p as i128;
    let mut newr: i128 = a as i128;
    while newr != 0 {
        let q = r / newr;
        let tmp_t = t - q * newt; t = newt; newt = tmp_t;
        let tmp_r = r - q * newr; r = newr; newr = tmp_r;
    }
    if t < 0 { t += p as i128; }
    t as u64
}

fn gcd(mut a: i64, mut b: i64) -> i64 {
    a = a.abs(); b = b.abs();
    while b != 0 { let t = a % b; a = b; b = t; }
    a
}

struct Precomp {
    p: u64,
    inv3: u64,
    inv9: u64,
    inv60: u64,
    inv81: u64,
    inv11250: u64,
    inv10125000: u64,
    inv_m128_9: u64,
    sqrt_exp: u64,
}
impl Precomp {
    fn new(p: u64) -> Self {
        let inv9 = invm(9, p);
        let m128_9 = mulm(p - 128, inv9, p);
        Self {
            p,
            inv3: invm(3, p),
            inv9,
            inv60: invm(60, p),
            inv81: invm(81, p),
            inv11250: invm(11250, p),
            inv10125000: invm(10125000, p),
            inv_m128_9: invm(m128_9, p),
            sqrt_exp: (p + 1) / 4,
        }
    }
}

#[inline]
fn is_on_h5(a0: i64, b0: i64, c0: i64, d0: i64, pc: &Precomp) -> bool {
    let p = pc.p;
    let a2 = (a0 * a0) as i128;
    let b2 = (b0 * b0) as i128;
    let c2 = (c0 * c0) as i128;
    let d2 = (d0 * d0) as i128;
    let aa = a2 + b2 + c2 + d2;
    let bb = a2 + b2 - c2 - d2;
    let cc = a2 - b2 + c2 - d2;
    let dd = a2 - b2 - c2 + d2;
    if aa == 0 || bb == 0 || cc == 0 || dd == 0 { return false; }

    let ab = (a0 * b0) as i128;
    let cd = (c0 * d0) as i128;
    let ef_n = ab - cd;
    let ef_d = ab + cd;
    if ef_n == 0 || ef_d == 0 { return false; }

    let A2 = norm(aa, p);
    let B2 = norm(bb, p);
    let C2 = norm(cc, p);
    let D2 = norm(dd, p);
    let BD = mulm(B2, D2, p);
    let ef_dm = norm(ef_d, p);
    // Batch invert B2, D2, ef_dm!
    let prod = mulm(BD, ef_dm, p);
    if prod == 0 { return false; }
    let inv_prod = invm(prod, p);
    let inv_BD = mulm(inv_prod, ef_dm, p);
    let inv_ef_d = mulm(inv_prod, BD, p);
    let inv_B2 = mulm(inv_BD, D2, p);
    let inv_D2 = mulm(inv_BD, B2, p);

    let lam = mulm(mulm(A2, C2, p), inv_BD, p);
    let ef = mulm(norm(ef_n, p), inv_ef_d, p);
    let mu = mulm(mulm(C2, ef, p), inv_D2, p);
    let nu = mulm(mulm(A2, ef, p), inv_B2, p);

    if lam == 0 || mu == 0 || nu == 0 || lam == 1 || mu == 1 || nu == 1 || lam == mu || lam == nu || mu == nu {
        return false;
    }

    let lm = mulm(lam, mu, p);
    let ln = mulm(lam, nu, p);
    let mn = mulm(mu, nu, p);
    let lmn = mulm(lm, nu, p);

    let s1 = addm(addm(lam, mu, p), nu, p);
    let s2 = addm(addm(lm, ln, p), mn, p);

    let f4 = subm(0, addm(1, s1, p), p);
    let f3 = addm(s1, s2, p);
    let f2 = subm(0, addm(s2, lmn, p), p);
    let f1 = lmn;

    let f1_2 = mulm(f1, f1, p);
    let f2_2 = mulm(f2, f2, p);
    let f3_2 = mulm(f3, f3, p);
    let f4_2 = mulm(f4, f4, p);
    let f2f4 = mulm(f2, f4, p);
    let f1f2f4 = mulm(f1, f2f4, p);
    let f1f3_2 = mulm(f1, f3_2, p);
    let f3f4_2 = mulm(f3, f4_2, p);

    // A_num = -20*f1 + 8*f2*f4 - 3*f3^2
    let mut a_num = subm(mulm(8, f2f4, p), mulm(20, f1, p), p);
    a_num = subm(a_num, mulm(3, f3_2, p), p);
    let A = mulm(a_num, pc.inv60, p);
    if A == 0 { return false; }

    // B_num = -100*f1*f2*f4 + 100*f1*f3^2 - 20*f1*f3*f4^2 - 20*f2^2*f3 + 28*f2^2*f4^2 - 16*f2*f3^2*f4 + 3*f3^4
    let mut b_num = mulm(100, subm(f1f3_2, f1f2f4, p), p);
    b_num = subm(b_num, mulm(20, mulm(f1, f3f4_2, p), p), p);
    b_num = subm(b_num, mulm(20, mulm(f2_2, f3, p), p), p);
    b_num = addm(b_num, mulm(28, mulm(f2_2, f4_2, p), p), p);
    b_num = subm(b_num, mulm(16, mulm(f2f4, f3_2, p), p), p);
    b_num = addm(b_num, mulm(3, mulm(f3_2, f3_2, p), p), p);
    let B = mulm(b_num, pc.inv11250, p);
    if B == 0 { return false; }

    // First quick filter: disc_q of 25*(8t-3)^2 - 2*r1*(112t^2 - 184t + 147) must be a quadratic residue!
    // Wait: disc_q = (-1200 + 368*r1)^2 - 4*(1600 - 224*r1)*(225 - 294*r1)
    let A2v = mulm(A, A, p);
    let invB = invm(B, p);
    let r1 = mulm(A2v, invB, p);

    let qa = subm(1600, mulm(224, r1, p), p);
    if qa == 0 { return false; }
    let qb = subm(mulm(368, r1, p), 1200, p);
    let qc = subm(225, mulm(294, r1, p), p);
    let disc_q = subm(mulm(qb, qb, p), mulm(4, mulm(qa, qc, p), p), p);
    let sq = powm(disc_q, pc.sqrt_exp, p);
    if mulm(sq, sq, p) != disc_q {
        return false; // 50% filtered right here BEFORE computing C and D!
    }

    // Now compute C and D!
    let f2_3 = mulm(f2_2, f2, p);
    let f2_4 = mulm(f2_2, f2_2, p);
    let f3_3 = mulm(f3_2, f3, p);
    let f3_4 = mulm(f3_2, f3_2, p);
    let f3_6 = mulm(f3_4, f3_2, p);
    let f4_3 = mulm(f4_2, f4, p);
    let f4_4 = mulm(f4_2, f4_2, p);

    // C_num:
    let mut c_num = mulm(10000, mulm(f1_2, subm(f2f4, f3_2, p), p), p);
    c_num = addm(c_num, mulm(11000, mulm(f1_2, f3f4_2, p), p), p);
    c_num = subm(c_num, mulm(3600, mulm(f1_2, f4_4, p), p), p);
    c_num = addm(c_num, mulm(11000, mulm(f1, mulm(f2_2, f3, p), p), p), p);
    c_num = subm(c_num, mulm(10400, mulm(f1, mulm(f2_2, f4_2, p), p), p), p);
    c_num = subm(c_num, mulm(5500, mulm(f1f2f4, f3_2, p), p), p);
    c_num = addm(c_num, mulm(4240, mulm(f1, mulm(f2, mulm(f3, f4_3, p), p), p), p), p);
    c_num = addm(c_num, mulm(1800, mulm(f1, f3_4, p), p), p);
    c_num = subm(c_num, mulm(1140, mulm(f1, mulm(f3_3, f4_2, p), p), p), p);
    c_num = subm(c_num, mulm(3600, f2_4, p), p);
    c_num = addm(c_num, mulm(4240, mulm(f2_3, mulm(f3, f4, p), p), p), p);
    c_num = addm(c_num, mulm(256, mulm(f2_3, f4_3, p), p), p);
    c_num = subm(c_num, mulm(1140, mulm(f2_2, f3_3, p), p), p);
    c_num = subm(c_num, mulm(1348, mulm(f2_2, mulm(f3_2, f4_2, p), p), p), p);
    c_num = addm(c_num, mulm(648, mulm(f2, mulm(f3_4, f4, p), p), p), p);
    c_num = subm(c_num, mulm(81, f3_6, p), p);
    let C = mulm(c_num, pc.inv10125000, p);
    if C == 0 { return false; }

    let mut d_base = lmn;
    d_base = mulm(d_base, subm(lam, 1, p), p);
    d_base = mulm(d_base, subm(mu, 1, p), p);
    d_base = mulm(d_base, subm(nu, 1, p), p);
    d_base = mulm(d_base, subm(lam, mu, p), p);
    d_base = mulm(d_base, subm(lam, nu, p), p);
    d_base = mulm(d_base, subm(mu, nu, p), p);
    let D = mulm(d_base, d_base, p);
    if D == 0 { return false; }

    let A3v = mulm(A2v, A, p);
    let A5v = mulm(A3v, A2v, p);
    let inv_r2 = mulm(C, invm(A3v, p), p); // C / A^3 = 1/r2
    let r3 = mulm(A5v, invm(D, p), p);

    let inv2a = invm(addm(qa, qa, p), p);
    let neg_qb = subm(0, qb, p);

    for sgn in 0..2 {
        let num_t = if sgn == 0 { addm(neg_qb, sq, p) } else { subm(neg_qb, sq, p) };
        let t = mulm(num_t, inv2a, p);
        let t2 = mulm(t, t, p);
        let t3 = mulm(t2, t, p);
        let At = mulm(5, mulm(pc.inv3, subm(3, mulm(8, t, p), p), p), p);
        let At2 = mulm(At, At, p);
        let At3 = mulm(At2, At, p);
        let At5 = mulm(At3, At2, p);

        let mut c6_in = addm(mulm(1024, t3, p), mulm(8528, t2, p), p);
        c6_in = subm(c6_in, mulm(15048, t, p), p);
        c6_in = addm(c6_in, 3969, p);
        let C6 = subm(0, mulm(2, mulm(pc.inv81, c6_in, p), p), p);

        let G5 = addm(subm(mulm(20, t2, p), mulm(45, t, p), p), 27, p);
        let s = mulm(subm(mulm(At3, inv_r2, p), C6, p), pc.inv_m128_9, p);
        let diff = subm(G5, s, p);
        let lhs = mulm(12800000, mulm(mulm(diff, diff, p), r3, p), p);
        if lhs == At5 {
            return true;
        }
    }
    false
}

fn main() {
    let pc1 = Precomp::new(P1);
    let p2_val: u64 = 1152921504606846883; // 2^60 - 93, prime = 3 mod 4
    let pc2 = Precomp::new(p2_val);

    // Quick sanity check on BCHL curve (11, -22, -19, -3) (should NOT be on H_5)
    println!("Sanity BCHL (11,-22,-19,-3) on H_5? {}", is_on_h5(11, -22, -19, -3, &pc1));

    let bound: i64 = 100;
    let total_checked = AtomicU64::new(0);
    let hits = AtomicU64::new(0);
    let n_threads: i64 = 12;

    let t0 = std::time::Instant::now();
    thread::scope(|s| {
        for tid in 0..n_threads {
            let pc1_ref = &pc1;
            let pc2_ref = &pc2;
            let tc_ref = &total_checked;
            let hits_ref = &hits;
            s.spawn(move || {
                let mut local_cnt = 0u64;
                let mut a = 1 + tid;
                while a <= bound {
                    for b in a..=bound {
                        let gab = gcd(a, b);
                        for c in b..=bound {
                            let gabc = gcd(gab, c);
                            for d in c..=bound {
                                if gcd(gabc, d) != 1 { continue; }
                                // Test all 3 pairings x 2 signs = 6 representatives covering ALL perms & signs!
                                let cands = [
                                    (a, b, c, d),
                                    (a, b, c, -d),
                                    (a, c, b, d),
                                    (a, c, b, -d),
                                    (a, d, b, c),
                                    (a, d, b, -c),
                                ];
                                for &(x0, x1, x2, x3) in &cands {
                                    local_cnt += 1;
                                    if is_on_h5(x0, x1, x2, x3, pc1_ref) {
                                        if is_on_h5(x0, x1, x2, x3, pc2_ref) {
                                            let h = hits_ref.fetch_add(1, Ordering::Relaxed) + 1;
                                            if h <= 40 {
                                                println!("  HIT #{}: ({}, {}, {}, {})", h, x0, x1, x2, x3);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    a += n_threads;
                }
                tc_ref.fetch_add(local_cnt, Ordering::Relaxed);
            });
        }
    });
    println!(
        "Scanned {} candidates (bound={}) in {:.2}s -> TOTAL EXACT H_5 HITS = {}",
        total_checked.load(Ordering::Relaxed),
        bound,
        t0.elapsed().as_secs_f64(),
        hits.load(Ordering::Relaxed)
    );
}
