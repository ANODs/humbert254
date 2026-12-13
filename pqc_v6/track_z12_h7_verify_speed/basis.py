"""Public basis only. Keep the unoptimized operations available for comparison."""
from pathlib import Path
z = Path('pqc_v6/track_z10_humbert7sign_rust_e2e')
src = z / 'src'
with (z / 'Cargo.toml').open('a') as f:
    f.write('fast-basis = ["prune-ladders"]\nbasis-check = ["ladder-check", "fast-basis"]\n')
theta = src / 'theta_h7.rs'
s = theta.read_text()
start = s.index('pub fn step_h7_push_fast<')
end = s.index('\n}', start) + 2
raw = s[start:end].replace('pub fn step_h7_push_fast', 'pub(crate) fn step_h7_push_raw_checked')
raw = raw.replace('norm_p8_checked(out)', 'out.iter().any(|x| !x.is_zero()).then_some(out)')
theta.write_text(s[:end] + '\n\n// Homogeneous degree two. Keep zero rejection at each step.\n#[inline]\n' + raw + s[end:])
basis = src / 'o7_basis.rs'
s = basis.read_text()
def replace(old, new):
    global s
    assert s.count(old) == 1, old
    s = s.replace(old,new)

helpers = '''
#[inline]
fn public_basis_fast() -> bool {
    cfg!(feature = "fast-basis") && crate::ladder_plan::enabled()
}

// Linear twists and WHT, followed by squaring and a linear map.
// Scale factors propagate by lambda -> lambda^2. Normalize once at the end.
fn push_segment<F: FieldExt2>(
    pt: [F; 8], steps: &[usize], inv_us: &[[F; 8]],
) -> Option<[F; 8]> {
    let ordinary = || -> Option<[F; 8]> {
        let mut cur = pt;
        for (i, &b) in steps.iter().enumerate() {
            cur = step_h7_push_fast(&cur, b, &inv_us[i + 1])?;
        }
        Some(cur)
    };
    if !public_basis_fast() || steps.is_empty() { return ordinary(); }
    let fast = || -> Option<[F; 8]> {
        let mut cur = pt;
        for (i, &b) in steps.iter().enumerate() {
            cur = crate::theta_h7::step_h7_push_raw_checked(&cur, b, &inv_us[i + 1])?;
        }
        norm_p8_checked(cur)
    };
    let ans = fast();
    #[cfg(feature = "basis-check")]
    assert_eq!(ans, ordinary(), "push mismatch");
    ans
}

// Batch the first nonzero projective denominators, with exact normalization.
fn double_rows<F: FieldExt2, const N: usize>(
    input: &[[F; 8]; N], output: &mut [[F; 8]; N], ids: &[usize],
    inv_u: &[F; 8], inv_a: &[F; 8],
) -> Option<()> {
    if !public_basis_fast() {
        for &idx in ids { output[idx] = theta3_dbl(inv_u, inv_a, input[idx]); }
        return Some(());
    }
    let mut leading = Vec::with_capacity(ids.len());
    for &idx in ids {
        let v = theta3_dbl_raw(inv_u, inv_a, input[idx]);
        leading.push(*v.iter().find(|x| !x.is_zero())?);
        output[idx] = v;
    }
    let invs = F::batch_inv(&leading);
    for (&idx, scale) in ids.iter().zip(invs) {
        for x in &mut output[idx] { *x = x.mul(scale); }
        #[cfg(feature = "basis-check")]
        assert_eq!(output[idx], theta3_dbl(inv_u, inv_a, input[idx]), "doubling mismatch");
    }
    Some(())
}

fn sqrt_tuple<F: FieldExt2>(v: &[F; 8]) -> Option<[F; 8]> {
    let ordinary = || -> Option<[F; 8]> {
        let lead = v.iter().find(|x| !x.is_zero())?;
        let scale = if *lead == F::ONE { F::ONE } else { lead.inv() };
        let mut roots = [F::ZERO; 8];
        for i in 0..8 { roots[i] = v[i].mul(scale).sqrt()?; }
        Some(roots)
    };
    if !public_basis_fast() { return ordinary(); }
    let ans = F::batch_sqrt_p7(v);
    #[cfg(feature = "basis-check")]
    assert_eq!(ans, ordinary(), "square root mismatch");
    ans
}
'''
k = s.index('fn precompute_inv_lvl_3')
s = s[:k]+helpers+'\n'+s[k:]
replace('''                let mut r_pt = q;
                for s in 0..j {
                    r_pt = step_h7_push_fast(&r_pt, b9s[s], &inv_us[s + 1])?;
                }''','''                let r_pt = push_segment(q, &b9s[..j], inv_us)?;''')
replace('''        let push_w = |mut cur: [F; 8]| -> Option<[F; 8]> {
            for s in 0..k_exp {
                cur = step_h7_push_fast(&cur, b9s[s], &inv_us[s + 1])?;
            }
            Some(cur)
        };''','''        let push_w = |cur: [F; 8]| push_segment(cur, &b9s[..k_exp], inv_us);''')
replace('''                for m in 1..8 {
                    nxt[m] = theta3_dbl(&inv_ue, &inv_ae, cur[m]);
                }''','''                double_rows(&cur, &mut nxt, &[1,2,3,4,5,6,7], &inv_ue, &inv_ae)?;''')
replace('''    lvl_sums[k_exp - 1] = s_top;
    for lvl''','''    lvl_sums[k_exp - 1] = s_top;
    let mixed: [usize; 49] = std::array::from_fn(|i| (1 + i % 7) | ((1 + i / 7) << 3));
    for lvl''')
replace('''        for m0 in 1..8 {
            for m1 in 1..8 {
                let idx = m0 | (m1 << 3);
                cur_lvl[idx] = theta3_dbl(&inv_u, &inv_a, lvl_sums[lvl + 1][idx]);
            }
        }''','''        double_rows(&lvl_sums[lvl + 1], &mut cur_lvl, &mixed, &inv_u, &inv_a)?;''')
replace('''    let lead_r = (0..8).find(|&i| !ah[i].is_zero())?;
    let inv_r0 = ah[lead_r].inv();
    let mut roots = [F::ZERO; 8];
    let mut nz_r = Vec::with_capacity(8);
    for i in 0..8 {
        roots[i] = ah[i].mul(inv_r0).sqrt()?;''','''    let roots = sqrt_tuple(&ah)?;
    let mut nz_r = Vec::with_capacity(8);
    for i in 0..8 {''')
replace('''        let mut r_cands = [F::ZERO; 8];
        let mut ok = true;
        for x in 0..8 {
            if let Some(rt) = norm_hy[x].sqrt() {
                r_cands[x] = rt;
            } else {
                ok = false;
                break;
            }
        }
        if !ok {
            continue;
        }''','''        let Some(r_cands) = sqrt_tuple(&norm_hy) else { continue };''')
basis.write_text(s)
