"""Install a test-only Z9 adapter into an isolated copy of the Z10 benchmark."""
from pathlib import Path
base=Path("pqc_v6")
z10=base/"track_z10_humbert7sign_rust_e2e"
z9=base/"track_z9_fast_h7_decompression"
src=z10/"src"
lib=src/"lib.rs"
assert "mod decompressor;" not in lib.read_text()
for module in ("decompressor","wide_fp2","poly64"):
    s=(z9/"rust_z9_decompressor/src"/(module+".rs")).read_text().replace("use libh7::","use crate::").replace("../../output/z9_133x197_table.bin","../../track_z9_fast_h7_decompression/output/z9_133x197_table.bin")
    (src/(module+".rs")).write_text(s)
    with lib.open("a") as out:
        print(f"pub mod {module};",file=out)
i10=src/"i10_compress.rs"
s=i10.read_text()
offset=s.index("    let tab = tier3_table();",s.index("pub fn decompress_tier3_candidates"))
adapter="""
    use crate::field::{Fp2P130C11, Fp2P194C19, SpecP130C11, SpecP194C19};
    if F::prime_limbs_vec()==Fp2P130C11::prime_limbs_vec() {
        return z9_adapter::<F, SpecP130C11, 3>(coords3);
    }
    if F::prime_limbs_vec()==Fp2P194C19::prime_limbs_vec() {
        return z9_adapter::<F, SpecP194C19, 4>(coords3);
    }
"""
s=s[:offset]+adapter+s[offset:]
s+="""
// Benchmark only. Use strict canonical field conversions and keep Z10's candidate order.
fn z9_adapter<F:FieldExt2,S:crate::field::PrimeSpec<N>+Send+Sync,const N:usize>(
    input: &[F;3],
)->Option<(Vec<[F;8]>,Tier3Stats)> {
    use crate::field::Fp2Mont;
    use crate::decompressor::{Z9Table,decompress_3coord};
    static TABLE:OnceLock<Z9Table>=OnceLock::new();
    let mut x=[Fp2Mont::<S,N>::ZERO;3];
    for i in 0..3 {
        let v=input[i].to_le_bytes();
        let (a,b)=v.split_at(F::BYTE_LEN);
        x[i]=Fp2Mont::<S,N>::from_le_bytes_strict(a,b)?;
    }
    let (p,t)=decompress_3coord::<S,N>(TABLE.get_or_init(Z9Table::load_embedded),x,1,false);
    let mut pts=Vec::with_capacity(p.len());
    for r in p {
        let mut y=[F::ZERO;8];
        for i in 0..8 {
            let v=r[i].to_le_bytes();
            let (a,b)=v.split_at(F::BYTE_LEN);
            y[i]=F::from_le_bytes_strict(a,b)?;
        }
        pts.push(y);
    }
    pts.sort_by(|a,b|cmp_pt8(a,b));
    pts.dedup();
    let stats=Tier3Stats{elim_backsub_muls:t.elim_fp2_muls as usize,elim_invs:t.elim_fp2_invs as usize,
        fallback_pivs:0,n_rat_roots:t.n_rat_roots,n_valid_h7_pts:pts.len()};
    Some((pts,stats))
}
"""
i10.write_text(s)
path=z10/"examples/bench_z10_e2e.rs"
s=path.read_text()
for name in ("t4_cold","t4_warm","t3_cold","t3_warm"):
    old=name+".push(r.timings);"
    assert s.count(old)==1
    s=s.replace(old, 'println!("SAMPLE {} '+name+' {:.6}",profile_name, r.timings.total_ms);\n        '+old)
path.write_text(s)
