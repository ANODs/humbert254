"""Generate a separate two-factor adapter from Z10's verifier. Keep its checks intact."""
from pathlib import Path
from textwrap import indent
p = Path('pqc_v6/track_z10_humbert7sign_rust_e2e/src/protocol.rs')
s = p.read_text()
assert 'fn verify_z11_expanded<' not in s
a = s.index('pub fn verify_full<')
b = s.index('\n}',a)
src = s[a:b]
k = src.index('    let u_ch_aligned = kres.u_ch_aligned.ok_or(')
prefix = src[:k].replace('pub fn verify_full<','pub fn verify_z11_expanded<').replace('-> Result<VerifyOutcome<F>, VerifyError>', '-> Result<(VerifyOutcome<F>, u8), VerifyError>')
suffix = src[k:].replace('let u_ch_aligned = kres.u_ch_aligned.ok_or(', 'let u_ch_aligned = candidate.ok_or(')
assert 'check_full10' in suffix and 'fiat_shamir_challenge_sha256' in suffix
f = '''
/// Internal experiment. The wire adapter always expands the missing factor to 0.
/// Share the entire prefix through the split. Run all remaining checks per candidate.
''' + prefix + '''
    if ch_factor != 0 { return Err(VerifyError::Wire(WireError::InvalidHeaderField)); }
    let finish = |candidate: Option<[F; 8]>, mut timings: VerifyTimings|
        -> Result<VerifyOutcome<F>, VerifyError> {
''' + indent(suffix,'    ') + '''
    };
    if let Ok(result) = finish(kres.u_ch_aligned, timings.clone()) {
        return Ok((result, 0));
    }
    let t_second = Instant::now();
    let pts: &[[F; 8]; 6] = kres.p_c2.get(..6)
        .and_then(|v| v.try_into().ok()).ok_or(VerifyError::AlignmentNotOnH7)?;
    let candidate = crate::kani6d::align_h7_from_pushed_6(&kres.th_c2, pts);
    timings.align_ms += t_second.elapsed().as_secs_f64()*1000.0;
    finish(candidate, timings).map(|result| (result, 1))
}
'''
p.write_text(s+f)
