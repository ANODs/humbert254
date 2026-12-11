/// Explicit (2,2)-isogeny Kummer point pushforward Phi_t : K_{a,b} -> K_{a',b'} on H_5
/// in Cassels-Flynn coordinates (k1 : k2 : k3 : k4) over F_{p^2} (p = 2^128 - 237).

use crate::fp2s::{Fp2S, FpS, ferrari_sorted_branches_ssp};

pub type KPoint2 = [Fp2S; 4];

/// Precomputed single-step (2,2)-isogeny pushforward operator Phi_t : K_{a,b} -> K_{a',b'}.
/// Exploits the exact H_5 symmetry reducing 40 quadratic entries to 20 distinct polynomials + 3 output scales!
#[derive(Copy, Clone, Debug)]
pub struct PhiStep {
    pub c: [Fp2S; 20],
    pub s1: Fp2S, // -4 * r
    pub s2: Fp2S, // 16 * r^2
    pub s3: Fp2S, // -256 * r^3 * D_pol * inv_h5
}

impl PhiStep {
    /// Simultaneously compute the codomain (a', b'), dual backtracking root t_back,
    /// AND the full Kummer pushforward operator PhiStep in a SINGLE F_{p^2} inversion!
    #[inline]
    pub fn from_step(a: Fp2S, b: Fp2S, t: Fp2S) -> Option<(Fp2S, Fp2S, Fp2S, PhiStep)> {
        // 14 shared (a, b)-monomials: 11M + 3S
        let a2 = a.sqr();
        let ab = a.mul(b);
        let b2 = b.sqr();
        let a3 = a2.mul(a);
        let a2b = a2.mul(b);
        let ab2 = a.mul(b2);
        let b3 = b2.mul(b);
        let a4 = a2.sqr();
        let a3b = a3.mul(b);
        let a2b2 = a2.mul(b2);
        let ab3 = a.mul(b3);
        let a5 = a4.mul(a);
        let a4b = a4.mul(b);
        let a3b2 = a3.mul(b2);

        // Codomain h1, h3, h5, h6 and dual backtrack numerator nb
        let h1_4 = a2.mul_i64(-60).add(ab.mul_i64(96)).add(b.mul_i64(64));
        let h1_3 = a2.mul_i64(120).add(ab.mul_i64(-352)).add(b2.mul_i64(128)).add(b.mul_i64(-96));
        let h1_2 = a3.mul_i64(1200).add(a2b.mul_i64(-2880)).add(ab.mul_i64(-896)).add(b2.mul_i64(-1024));
        let h1_1 = a4.mul_i64(2400).add(a3b.mul_i64(-17280)).add(a3.mul_i64(960)).add(a2b.mul_i64(-11520))
            .add(ab2.mul_i64(5120)).add(ab.mul_i64(-768)).add(b2.mul_i64(12288));
        let h1_0 = a4.mul_i64(38400).add(a3b.mul_i64(-26880)).add(a2b2.mul_i64(-27648)).add(a2b.mul_i64(-82432))
            .add(ab2.mul_i64(34816)).add(b3.mul_i64(16384)).add(b2.mul_i64(40960));

        let h3_4 = a2.mul_i64(90).add(a.mul_i64(-80)).add(b.mul_i64(-160));
        let h3_3 = a2.mul_i64(620).add(ab.mul_i64(-640)).add(b.mul_i64(320));
        let h3_2 = a3.mul_i64(-3600).add(a2.mul_i64(1960)).add(ab.mul_i64(8480)).add(b2.mul_i64(-640)).add(b.mul_i64(-800));
        let h3_1 = a4.mul_i64(-28800).add(a3.mul_i64(29200)).add(a2b.mul_i64(68480)).add(a2.mul_i64(-3200))
            .add(ab.mul_i64(-34560)).add(b2.mul_i64(-20480)).add(b.mul_i64(2560));
        let h3_0 = a4.mul_i64(-115200).add(a3b.mul_i64(46080)).add(a3.mul_i64(62720)).add(a2b.mul_i64(179840))
            .add(ab2.mul_i64(-20480)).add(ab.mul_i64(-51200)).add(b2.mul_i64(-92160));

        let h5_4 = a.mul_i64(54).add(Fp2S::from_fp(FpS::new(16)));
        let h5_3 = a.mul_i64(-268).add(b.mul_i64(128));
        let h5_2 = a2.mul_i64(-3000).add(ab.mul_i64(672)).add(a.mul_i64(64)).add(b.mul_i64(-256));
        let h5_1 = a3.mul_i64(-17280).add(a2.mul_i64(240)).add(ab.mul_i64(6848)).add(b2.mul_i64(768)).add(b.mul_i64(3264));
        let h5_0 = a2b.mul_i64(-27648).add(a2.mul_i64(-17152)).add(ab.mul_i64(10624)).add(b2.mul_i64(16384)).add(b.mul_i64(13312));

        let h6_4 = Fp2S::from_fp(FpS::new(9)).sub(a.mul_i64(9));
        let h6_3 = a.mul_i64(8).add(b.mul_i64(8)).sub(Fp2S::from_fp(FpS::new(16)));
        let h6_2 = a2.mul_i64(360).add(a.mul_i64(-216)).add(b.mul_i64(-144));
        let h6_1 = a3.mul_i64(2880).add(a2.mul_i64(-800)).add(ab.mul_i64(-3680)).add(a.mul_i64(-128)).add(b.mul_i64(1728));
        let h6_0 = a3.mul_i64(11520).add(a2b.mul_i64(-4608)).add(a2.mul_i64(-6912)).add(ab.mul_i64(-4864)).add(b2.mul_i64(-256)).add(b.mul_i64(5120));

        let nb_4 = a.mul_i64(-4).sub(b);
        let nb_3 = nb_4.double().neg();
        let nb_2 = a2.mul_i64(80).add(ab.mul_i64(104)).sub(b.mul_i64(4));
        let nb_1 = a3.mul_i64(1140).add(a2b.mul_i64(432)).add(a2.mul_i64(-132)).add(ab.mul_i64(-888))
            .add(b2.mul_i64(-128)).add(b.mul_i64(16));
        let nb_0 = a3.mul_i64(960).add(a2b.mul_i64(1920)).add(a2.mul_i64(320)).add(ab.mul_i64(-1024))
            .add(b2.mul_i64(-1600)).add(b.mul_i64(-256));

        let h1 = h1_4.mul(t).add(h1_3).mul(t).add(h1_2).mul(t).add(h1_1).mul(t).add(h1_0);
        let h3 = h3_4.mul(t).add(h3_3).mul(t).add(h3_2).mul(t).add(h3_1).mul(t).add(h3_0);
        let h5 = h5_4.mul(t).add(h5_3).mul(t).add(h5_2).mul(t).add(h5_1).mul(t).add(h5_0);
        let h6 = h6_4.mul(t).add(h6_3).mul(t).add(h6_2).mul(t).add(h6_1).mul(t).add(h6_0);
        let nb = nb_4.mul(t).add(nb_3).mul(t).add(nb_2).mul(t).add(nb_1).mul(t).add(nb_0);

        if h5.is_zero() || h6.is_zero() {
            return None;
        }
        let inv_5h5 = h5.mul_i64(5).inv();
        let inv_h5 = inv_5h5.mul_i64(5);
        let r = h6.mul(inv_h5);
        let r2 = r.sqr();
        let r4 = r2.sqr();
        let a_prime = h3.mul(r2).mul(inv_5h5).mul_i64(-32);
        let b_prime = h1.mul(r4).mul(inv_h5).mul_i64(256);
        let t_back = r.mul(inv_h5).mul(nb).mul_i64(256);

    // Auto-generated exact 20 distinct degree-4-in-t polynomials of Phi_t (zero inversions!)
    // c[00]: +kt1[k1**2], +kt2[k1*k2], +kt4[k1*k4]
    let c00_4 = a2.mul_i64(-42).add(b.mul_i64(-8));
    let c00_3 = a2.mul_i64(84).add(b.mul_i64(16));
    let c00_2 = a3.mul_i64(840).add(a2b.mul_i64(672)).add(ab.mul_i64(160)).add(b2.mul_i64(128));
    let c00_1 = a4.mul_i64(13440).add(a3.mul_i64(-1680)).add(a2b.mul_i64(-8704)).add(ab2.mul_i64(2560)).add(ab.mul_i64(320)).add(b2.mul_i64(-1536));
    let c00_0 = a4.mul_i64(7680).add(a3b.mul_i64(15360)).add(a3.mul_i64(3840)).add(a2b.mul_i64(-3712)).add(ab2.mul_i64(-14848)).add(b3.mul_i64(2048)).add(ab.mul_i64(-3072)).add(b2.mul_i64(-4096));
    let c00 = c00_4.mul(t).add(c00_3).mul(t).add(c00_2).mul(t).add(c00_1).mul(t).add(c00_0);
    // c[01]: +kt1[k1*k2], +kt3[k2*k3], +kt4[k2*k4]
    let c01_4 = a2.mul_i64(54).add(a.mul_i64(-12)).add(b.mul_i64(-32));
    let c01_3 = a2.mul_i64(12).add(ab.mul_i64(-96)).add(b.mul_i64(64));
    let c01_2 = a3.mul_i64(-2160).add(a2.mul_i64(456)).add(ab.mul_i64(1632)).add(b2.mul_i64(-128)).add(b.mul_i64(-160));
    let c01_1 = a4.mul_i64(-17280).add(a3.mul_i64(6800)).add(a2b.mul_i64(19968)).add(a2.mul_i64(-640)).add(ab.mul_i64(-6144)).add(b2.mul_i64(-4096)).add(b.mul_i64(512));
    let c01_0 = a4.mul_i64(-34560).add(a3.mul_i64(7680)).add(a2b.mul_i64(47744)).add(ab2.mul_i64(3072)).add(ab.mul_i64(-6144)).add(b2.mul_i64(-18432));
    let c01 = c01_4.mul(t).add(c01_3).mul(t).add(c01_2).mul(t).add(c01_1).mul(t).add(c01_0);
    // c[02]: +kt1[k1*k3]
    let c02_4 = a.mul_i64(-24).add(b.mul_i64(-16));
    let c02_3 = a.mul_i64(48).add(b.mul_i64(32));
    let c02_2 = a2.mul_i64(480).add(ab.mul_i64(1024)).add(b.mul_i64(-64));
    let c02_1 = a3.mul_i64(8800).add(a2b.mul_i64(4224)).add(a2.mul_i64(-1184)).add(ab.mul_i64(-5888)).add(b2.mul_i64(-2560)).add(b.mul_i64(128));
    let c02_0 = a3.mul_i64(2560).add(a2b.mul_i64(24320)).add(ab2.mul_i64(-3072)).add(a2.mul_i64(2560)).add(ab.mul_i64(-4352)).add(b2.mul_i64(-17408)).add(b.mul_i64(-2048));
    let c02 = c02_4.mul(t).add(c02_3).mul(t).add(c02_2).mul(t).add(c02_1).mul(t).add(c02_0);
    // c[03]: +kt1[k1*k4], +kt2[k2*k4], +kt3[k3*k4], +kt4[k4**2]
    let c03_4 = a.mul_i64(9).add(Fp2S::from_fp(FpS::new(1)));
    let c03_3 = a.mul_i64(-28).add(b.mul_i64(8));
    let c03_2 = a2.mul_i64(-360).add(a.mul_i64(16)).add(b.mul_i64(-16));
    let c03_1 = a3.mul_i64(-2880).add(a2.mul_i64(240)).add(ab.mul_i64(1568)).add(b.mul_i64(192));
    let c03_0 = a3.mul_i64(-2880).add(a2b.mul_i64(-2304)).add(a2.mul_i64(-1216)).add(ab.mul_i64(2944)).add(b2.mul_i64(1792)).add(b.mul_i64(1024));
    let c03 = c03_4.mul(t).add(c03_3).mul(t).add(c03_2).mul(t).add(c03_1).mul(t).add(c03_0);
    // c[04]: +kt1[k2**2]
    let c04_4 = a.mul_i64(-4).add(b.mul_i64(4));
    let c04_3 = a.mul_i64(8).add(b.mul_i64(-8));
    let c04_2 = a2.mul_i64(80).add(ab.mul_i64(-96)).add(b.mul_i64(16));
    let c04_1 = a3.mul_i64(160).add(a2b.mul_i64(-384)).add(a2.mul_i64(64)).add(ab.mul_i64(-608)).add(b2.mul_i64(768));
    let c04_0 = a3.mul_i64(2560).add(a2b.mul_i64(-4480)).add(ab2.mul_i64(1536)).add(ab.mul_i64(-1920)).add(b2.mul_i64(2304));
    let c04 = c04_4.mul(t).add(c04_3).mul(t).add(c04_2).mul(t).add(c04_1).mul(t).add(c04_0);
    // c[05]: +kt1[k2*k3], -kt2[k3**2]
    let c05_4 = a.mul_i64(6).add(Fp2S::from_fp(FpS::new(4)));
    let c05_3 = a.mul_i64(-52).add(b.mul_i64(32));
    let c05_2 = a2.mul_i64(-520).add(ab.mul_i64(224)).add(b.mul_i64(-64));
    let c05_1 = a3.mul_i64(-1920).add(a2.mul_i64(-240)).add(ab.mul_i64(192)).add(b2.mul_i64(256)).add(b.mul_i64(832));
    let c05_0 = a3.mul_i64(3840).add(a2b.mul_i64(-6144)).add(a2.mul_i64(-4096)).add(ab.mul_i64(-384)).add(b2.mul_i64(3072)).add(b.mul_i64(3072));
    let c05 = c05_4.mul(t).add(c05_3).mul(t).add(c05_2).mul(t).add(c05_1).mul(t).add(c05_0);
    // c[06]: +kt1[k3**2]
    let c06_4 = Fp2S::from_fp(FpS::new(10));
    let c06_3 = a.mul_i64(-20).add(b.mul_i64(16)).add(Fp2S::from_fp(FpS::new(16)).neg());
    let c06_2 = a.mul_i64(-200).add(b.mul_i64(-160));
    let c06_1 = a2.mul_i64(-560).add(ab.mul_i64(-2112)).add(a.mul_i64(-128)).add(b.mul_i64(1920));
    let c06_0 = a3.mul_i64(8640).add(a2b.mul_i64(-6912)).add(a2.mul_i64(-8128)).add(ab.mul_i64(-1920)).add(b2.mul_i64(1536)).add(b.mul_i64(6144));
    let c06 = c06_4.mul(t).add(c06_3).mul(t).add(c06_2).mul(t).add(c06_1).mul(t).add(c06_0);
    // c[07]: +kt2[k1**2], -kt3[k1*k2]
    let c07_4 = a2.mul_i64(20).add(ab.mul_i64(-20)).add(b.mul_i64(-20));
    let c07_3 = a2.mul_i64(-40).add(ab.mul_i64(80)).add(b2.mul_i64(-32)).add(b.mul_i64(32));
    let c07_2 = a3.mul_i64(-400).add(a2b.mul_i64(480)).add(ab.mul_i64(320)).add(b2.mul_i64(320));
    let c07_1 = a4.mul_i64(-800).add(a3b.mul_i64(1920)).add(a3.mul_i64(-320)).add(a2b.mul_i64(4160)).add(ab2.mul_i64(384)).add(ab.mul_i64(256)).add(b2.mul_i64(-3840));
    let c07_0 = a4.mul_i64(-12800).add(a3b.mul_i64(5120)).add(a2b2.mul_i64(6144)).add(a2b.mul_i64(25856)).add(ab2.mul_i64(-7680)).add(b3.mul_i64(-3072)).add(b2.mul_i64(-12288));
    let c07 = c07_4.mul(t).add(c07_3).mul(t).add(c07_2).mul(t).add(c07_1).mul(t).add(c07_0);
    // c[08]: +kt2[k1*k3]
    let c08_4 = a2.mul_i64(-36).add(a.mul_i64(6));
    let c08_3 = a2.mul_i64(12).add(ab.mul_i64(48));
    let c08_2 = a3.mul_i64(1440).add(a2.mul_i64(-264)).add(ab.mul_i64(-256)).add(b2.mul_i64(128)).add(b.mul_i64(32));
    let c08_1 = a4.mul_i64(11520).add(a3.mul_i64(-5360)).add(a2b.mul_i64(-5312)).add(a2.mul_i64(640)).add(ab.mul_i64(3712)).add(b2.mul_i64(-2048)).add(b.mul_i64(-512));
    let c08_0 = a4.mul_i64(-5760).add(a3b.mul_i64(23040)).add(a3.mul_i64(1920)).add(a2b.mul_i64(1664)).add(ab2.mul_i64(-17920)).add(ab.mul_i64(-1024));
    let c08 = c08_4.mul(t).add(c08_3).mul(t).add(c08_2).mul(t).add(c08_1).mul(t).add(c08_0);
    // c[09]: +kt2[k2**2]
    let c09_4 = a2.mul_i64(18).add(a.mul_i64(4)).add(b.mul_i64(8));
    let c09_3 = a2.mul_i64(-76).add(ab.mul_i64(32)).add(b.mul_i64(-16));
    let c09_2 = a3.mul_i64(-720).add(a2.mul_i64(-8)).add(ab.mul_i64(-384)).add(b.mul_i64(32));
    let c09_1 = a4.mul_i64(-5760).add(a3.mul_i64(240)).add(a2b.mul_i64(256)).add(ab.mul_i64(1088)).add(b2.mul_i64(1536));
    let c09_0 = a4.mul_i64(2880).add(a3b.mul_i64(-11520)).add(a3.mul_i64(-5440)).add(a2b.mul_i64(-4992)).add(ab2.mul_i64(8192)).add(ab.mul_i64(4352)).add(b2.mul_i64(4608));
    let c09 = c09_4.mul(t).add(c09_3).mul(t).add(c09_2).mul(t).add(c09_1).mul(t).add(c09_0);
    // c[10]: +kt2[k2*k3], +kt3[k3**2], +kt4[k3*k4]
    let c10_4 = a.mul_i64(-40);
    let c10_3 = a.mul_i64(80);
    let c10_2 = a2.mul_i64(800).add(ab.mul_i64(640));
    let c10_1 = a3.mul_i64(9440).add(a2b.mul_i64(2688)).add(a2.mul_i64(-928)).add(ab.mul_i64(-8320)).add(b2.mul_i64(512)).add(b.mul_i64(128));
    let c10_0 = a3.mul_i64(12800).add(a2b.mul_i64(6400)).add(ab2.mul_i64(3072)).add(a2.mul_i64(2560)).add(ab.mul_i64(-12032)).add(b2.mul_i64(-8192)).add(b.mul_i64(-2048));
    let c10 = c10_4.mul(t).add(c10_3).mul(t).add(c10_2).mul(t).add(c10_1).mul(t).add(c10_0);
    // c[11]: +kt3[k1**2]
    let c11_4 = a2.mul_i64(10).add(ab.mul_i64(28)).add(b.mul_i64(-8));
    let c11_3 = a3.mul_i64(-100).add(a2b.mul_i64(80)).add(ab.mul_i64(24)).add(b2.mul_i64(-64));
    let c11_2 = a3.mul_i64(-200).add(a2b.mul_i64(-720)).add(ab2.mul_i64(-448)).add(ab.mul_i64(160)).add(b2.mul_i64(128));
    let c11_1 = a4.mul_i64(-1200).add(a3b.mul_i64(-10560)).add(a2b.mul_i64(4000)).add(ab2.mul_i64(7296)).add(b3.mul_i64(-512)).add(b2.mul_i64(-1664));
    let c11_0 = a5.mul_i64(43200).add(a4b.mul_i64(-34560)).add(a4.mul_i64(-15040)).add(a3b.mul_i64(-62080)).add(a2b2.mul_i64(35328)).add(a2b.mul_i64(19712)).add(ab2.mul_i64(23808)).add(b3.mul_i64(-6144)).add(b2.mul_i64(-6144));
    let c11 = c11_4.mul(t).add(c11_3).mul(t).add(c11_2).mul(t).add(c11_1).mul(t).add(c11_0);
    // c[12]: +kt3[k1*k3]
    let c12_4 = a2.mul_i64(-66).add(b.mul_i64(56));
    let c12_3 = a2.mul_i64(132).add(b.mul_i64(-112));
    let c12_2 = a3.mul_i64(2920).add(a2b.mul_i64(-224)).add(a2.mul_i64(-320)).add(ab.mul_i64(-2400)).add(b2.mul_i64(128)).add(b.mul_i64(256));
    let c12_1 = a4.mul_i64(21120).add(a3.mul_i64(-2640)).add(a2b.mul_i64(-32512)).add(ab2.mul_i64(1536)).add(ab.mul_i64(2624)).add(b2.mul_i64(10752));
    let c12_0 = a4.mul_i64(61440).add(a3b.mul_i64(-15360)).add(a3.mul_i64(-3840)).add(a2b.mul_i64(-89216)).add(ab2.mul_i64(9728)).add(b3.mul_i64(2048)).add(ab.mul_i64(3072)).add(b2.mul_i64(32768));
    let c12 = c12_4.mul(t).add(c12_3).mul(t).add(c12_2).mul(t).add(c12_1).mul(t).add(c12_0);
    // c[13]: +kt3[k2**2]
    let c13_4 = a2.mul_i64(6).add(b.mul_i64(-16));
    let c13_3 = a2.mul_i64(-12).add(b.mul_i64(32));
    let c13_2 = a3.mul_i64(-520).add(a2b.mul_i64(224)).add(a2.mul_i64(80)).add(ab.mul_i64(640)).add(b.mul_i64(-64));
    let c13_1 = a4.mul_i64(-1920).add(a3.mul_i64(240)).add(a2b.mul_i64(5952)).add(ab2.mul_i64(256)).add(ab.mul_i64(-576)).add(b2.mul_i64(-3072));
    let c13_0 = a4.mul_i64(-13440).add(a3b.mul_i64(7680)).add(a3.mul_i64(1920)).add(a2b.mul_i64(21376)).add(ab2.mul_i64(-6144)).add(ab.mul_i64(-1536)).add(b2.mul_i64(-9216));
    let c13 = c13_4.mul(t).add(c13_3).mul(t).add(c13_2).mul(t).add(c13_1).mul(t).add(c13_0);
    // c[14]: +kt4[k1**2]
    let c14_4 = a3.mul_i64(-800).add(a2b.mul_i64(104)).add(ab.mul_i64(792)).add(b2.mul_i64(64));
    let c14_3 = a3.mul_i64(1600).add(a2b.mul_i64(-1728)).add(ab2.mul_i64(1216)).add(ab.mul_i64(-1280)).add(b2.mul_i64(-128));
    let c14_2 = a4.mul_i64(16000).add(a3b.mul_i64(8640)).add(a2b.mul_i64(-15424)).add(ab2.mul_i64(-17792)).add(b3.mul_i64(2048)).add(b2.mul_i64(768));
    let c14_1 = a5.mul_i64(94400).add(a4b.mul_i64(96000)).add(a4.mul_i64(320)).add(a3b.mul_i64(-236800)).add(a2b2.mul_i64(-133376)).add(a2b.mul_i64(-1536)).add(ab2.mul_i64(149504)).add(b3.mul_i64(16384)).add(b2.mul_i64(1024));
    let c14_0 = a5.mul_i64(128000).add(a4b.mul_i64(202240)).add(a3b2.mul_i64(30720)).add(a4.mul_i64(76800)).add(a3b.mul_i64(-345600)).add(a2b2.mul_i64(-382976)).add(ab3.mul_i64(-71680)).add(a2b.mul_i64(-122880)).add(ab2.mul_i64(192512)).add(b3.mul_i64(233472)).add(b2.mul_i64(49152));
    let c14 = c14_4.mul(t).add(c14_3).mul(t).add(c14_2).mul(t).add(c14_1).mul(t).add(c14_0);
    // c[15]: +kt4[k1*k2]
    let c15_4 = a3.mul_i64(-480).add(a2.mul_i64(80)).add(ab.mul_i64(672)).add(b2.mul_i64(-128)).add(b.mul_i64(-64));
    let c15_3 = a3.mul_i64(160).add(a2b.mul_i64(640)).add(ab.mul_i64(-704)).add(b2.mul_i64(-256));
    let c15_2 = a4.mul_i64(27200).add(a3b.mul_i64(-6400)).add(a3.mul_i64(-5120)).add(a2b.mul_i64(-28800)).add(ab2.mul_i64(5632)).add(ab.mul_i64(4096)).add(b2.mul_i64(512));
    let c15_1 = a5.mul_i64(153600).add(a4.mul_i64(-28800)).add(a3b.mul_i64(-275840)).add(a2b2.mul_i64(5632)).add(a2b.mul_i64(41088)).add(ab2.mul_i64(116224)).add(b3.mul_i64(-10240)).add(b2.mul_i64(-8704));
    let c15_0 = a5.mul_i64(384000).add(a4b.mul_i64(-61440)).add(a4.mul_i64(-66560)).add(a3b.mul_i64(-691200)).add(a2b2.mul_i64(84992)).add(ab3.mul_i64(-12288)).add(a2b.mul_i64(83968)).add(ab2.mul_i64(322560)).add(b3.mul_i64(-24576)).add(b2.mul_i64(-24576));
    let c15 = c15_4.mul(t).add(c15_3).mul(t).add(c15_2).mul(t).add(c15_1).mul(t).add(c15_0);
    // c[16]: +kt4[k1*k3]
    let c16_4 = a3.mul_i64(-1080).add(a2.mul_i64(452)).add(ab.mul_i64(1088)).add(b.mul_i64(-240));
    let c16_3 = a3.mul_i64(2440).add(a2b.mul_i64(-224)).add(a2.mul_i64(-960)).add(ab.mul_i64(-3616)).add(b2.mul_i64(1152)).add(b.mul_i64(768));
    let c16_2 = a4.mul_i64(43200).add(a3.mul_i64(-13360)).add(a2b.mul_i64(-50752)).add(ab.mul_i64(9152)).add(b2.mul_i64(3840));
    let c16_1 = a5.mul_i64(345600).add(a4.mul_i64(-193440)).add(a3b.mul_i64(-551040)).add(a3.mul_i64(19200)).add(a2b.mul_i64(235904)).add(ab2.mul_i64(193536)).add(b3.mul_i64(-6144)).add(ab.mul_i64(-15360)).add(b2.mul_i64(-47616));
    let c16_0 = a5.mul_i64(691200).add(a4.mul_i64(-289280)).add(a3b.mul_i64(-1153280)).add(a2b2.mul_i64(-132096)).add(a2b.mul_i64(380928)).add(ab2.mul_i64(549888)).add(b3.mul_i64(61440)).add(b2.mul_i64(-122880));
    let c16 = c16_4.mul(t).add(c16_3).mul(t).add(c16_2).mul(t).add(c16_1).mul(t).add(c16_0);
    // c[17]: +kt4[k2**2]
    let c17_4 = a2.mul_i64(-128).add(ab.mul_i64(-96)).add(b.mul_i64(144));
    let c17_3 = a3.mul_i64(-320).add(a2b.mul_i64(256)).add(a2.mul_i64(320)).add(ab.mul_i64(32)).add(b2.mul_i64(128)).add(b.mul_i64(-256));
    let c17_2 = a3.mul_i64(2560).add(a2b.mul_i64(3648)).add(ab2.mul_i64(1792)).add(ab.mul_i64(-2816)).add(b2.mul_i64(-2304));
    let c17_1 = a4.mul_i64(2560).add(a3b.mul_i64(61440)).add(a3.mul_i64(2560)).add(a2b.mul_i64(-35456)).add(ab2.mul_i64(-52224)).add(b3.mul_i64(2048)).add(ab.mul_i64(-2048)).add(b2.mul_i64(28160));
    let c17_0 = a5.mul_i64(-172800).add(a4b.mul_i64(138240)).add(a4.mul_i64(116480)).add(a3b.mul_i64(230400)).add(a2b2.mul_i64(-135168)).add(a2b.mul_i64(-199680)).add(ab2.mul_i64(-70656)).add(b3.mul_i64(12288)).add(b2.mul_i64(86016));
    let c17 = c17_4.mul(t).add(c17_3).mul(t).add(c17_2).mul(t).add(c17_1).mul(t).add(c17_0);
    // c[18]: +kt4[k2*k3]
    let c18_4 = a2.mul_i64(-88).add(ab.mul_i64(-176)).add(b.mul_i64(304));
    let c18_3 = a2.mul_i64(176).add(ab.mul_i64(192)).add(b2.mul_i64(128)).add(b.mul_i64(-576));
    let c18_2 = a3.mul_i64(14560).add(a2b.mul_i64(-1792)).add(a2.mul_i64(-2560)).add(ab.mul_i64(-17024)).add(b2.mul_i64(3328)).add(b.mul_i64(2048));
    let c18_1 = a4.mul_i64(60160).add(a3b.mul_i64(30720)).add(a3.mul_i64(-9920)).add(a2b.mul_i64(-120576)).add(ab2.mul_i64(-34304)).add(ab.mul_i64(12032)).add(b2.mul_i64(58368));
    let c18_0 = a4.mul_i64(133120).add(a3b.mul_i64(66560)).add(a2b2.mul_i64(-12288)).add(a3.mul_i64(-15360)).add(a2b.mul_i64(-309760)).add(ab2.mul_i64(-36864)).add(b3.mul_i64(-12288)).add(ab.mul_i64(12288)).add(b2.mul_i64(172032));
    let c18 = c18_4.mul(t).add(c18_3).mul(t).add(c18_2).mul(t).add(c18_1).mul(t).add(c18_0);
    // c[19]: +kt4[k3**2]
    let c19_4 = a2.mul_i64(-300).add(a.mul_i64(152)).add(b.mul_i64(208));
    let c19_3 = a2.mul_i64(-920).add(ab.mul_i64(1216)).add(b.mul_i64(-416));
    let c19_2 = a3.mul_i64(3920).add(a2b.mul_i64(6464)).add(a2.mul_i64(-2624)).add(ab.mul_i64(-10432)).add(b2.mul_i64(-256)).add(b.mul_i64(768));
    let c19_1 = a4.mul_i64(96000).add(a3.mul_i64(-81440)).add(a2b.mul_i64(-120320)).add(ab2.mul_i64(10240)).add(a2.mul_i64(10240)).add(ab.mul_i64(81024)).add(b2.mul_i64(7168)).add(b.mul_i64(-8192));
    let c19_0 = a4.mul_i64(153600).add(a3b.mul_i64(30720)).add(a3.mul_i64(-89600)).add(a2b.mul_i64(-216320)).add(ab2.mul_i64(-87040)).add(b3.mul_i64(12288)).add(ab.mul_i64(69632)).add(b2.mul_i64(122880));
    let c19 = c19_4.mul(t).add(c19_3).mul(t).add(c19_2).mul(t).add(c19_1).mul(t).add(c19_0);

        // Output canonical H_5 rescaling:
        //   k1' = K1
        //   k2' = (-4 * r) * K2
        //   k3' = (16 * r^2) * K3
        //   k4' = (-256 * r^3 * D_pol * inv_h5) * K4   where D_pol = c03
        let s1 = r.mul4().neg();
        let s2 = r2.mul_i64(16);
        let s3 = r.mul(r2).mul(c03).mul(inv_h5).mul_i64(-256);

        let step = PhiStep {
            c: [
                c00, c01, c02, c03, c04, c05, c06, c07, c08, c09,
                c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
            ],
            s1,
            s2,
            s3,
        };
        Some((a_prime, b_prime, t_back, step))
    }

    /// Evaluate the (2,2)-isogeny pushforward Phi_t(k) in Cassels-Flynn coordinates!
    /// Exact cost: 3S + 39M + 0I in F_{p^2}!
    #[inline(always)]
    pub fn eval_cf(&self, k: KPoint2) -> KPoint2 {
        let [k1, k2, k3, k4] = k;
        let c = &self.c;

        // 3S + 3M for quadratic monomials of (k1, k2, k3)
        let m11 = k1.sqr();
        let m22 = k2.sqr();
        let m33 = k3.sqr();
        let m12 = k1.mul(k2);
        let m13 = k1.mul(k3);
        let m23 = k2.mul(k3);

        // Shared c03 * k4 term (5M) + L4(k1, k2, k3) * k4 (4M)
        let d_k4 = c[3].mul(k4);
        let k1_t4 = d_k4.mul(k1);
        let k2_t4 = d_k4.mul(k2);
        let k3_t4 = d_k4.mul(k3);
        let k4_t4 = d_k4.mul(k4);
        let l4_k4 = c[0].mul(k1).add(c[1].mul(k2)).add(c[10].mul(k3)).mul(k4);

        // 4 quadratic forms (24M)
        let raw1 = c[0].mul(m11)
            .add(c[1].mul(m12))
            .add(c[2].mul(m13))
            .add(c[4].mul(m22))
            .add(c[5].mul(m23))
            .add(c[6].mul(m33))
            .add(k1_t4);

        let raw2 = c[7].mul(m11)
            .add(c[0].mul(m12))
            .add(c[8].mul(m13))
            .add(c[9].mul(m22))
            .add(c[10].mul(m23))
            .sub(c[5].mul(m33))
            .add(k2_t4);

        let raw3 = c[11].mul(m11)
            .sub(c[7].mul(m12))
            .add(c[12].mul(m13))
            .add(c[13].mul(m22))
            .add(c[1].mul(m23))
            .add(c[10].mul(m33))
            .add(k3_t4);

        let raw4 = c[14].mul(m11)
            .add(c[15].mul(m12))
            .add(c[16].mul(m13))
            .add(c[17].mul(m22))
            .add(c[18].mul(m23))
            .add(c[19].mul(m33))
            .add(l4_k4)
            .add(k4_t4);

        // 3M canonical H_5 rescaling
        [raw1, raw2.mul(self.s1), raw3.mul(self.s2), raw4.mul(self.s3)]
    }
}

/// Standalone single-step (2,2)-isogeny codomain + Kummer point pushforward.
#[inline]
pub fn phi_t_eval_cf(a: Fp2S, b: Fp2S, t: Fp2S, k: KPoint2) -> Option<(Fp2S, Fp2S, Fp2S, KPoint2)> {
    let (ap, bp, tb, step) = PhiStep::from_step(a, b, t)?;
    Some((ap, bp, tb, step.eval_cf(k)))
}

/// Codomain-only T_2 step (for m = 0 point baseline in 128-step chain).
#[inline]
pub fn t2_codomain_only(a: Fp2S, b: Fp2S, t: Fp2S) -> Option<(Fp2S, Fp2S, Fp2S)> {
    let a2 = a.sqr();
    let ab = a.mul(b);
    let b2 = b.sqr();
    let a3 = a2.mul(a);
    let a2b = a2.mul(b);
    let ab2 = a.mul(b2);
    let b3 = b2.mul(b);
    let a4 = a2.sqr();
    let a3b = a3.mul(b);
    let a2b2 = a2.mul(b2);

    let h1_4 = a2.mul_i64(-60).add(ab.mul_i64(96)).add(b.mul_i64(64));
    let h1_3 = a2.mul_i64(120).add(ab.mul_i64(-352)).add(b2.mul_i64(128)).add(b.mul_i64(-96));
    let h1_2 = a3.mul_i64(1200).add(a2b.mul_i64(-2880)).add(ab.mul_i64(-896)).add(b2.mul_i64(-1024));
    let h1_1 = a4.mul_i64(2400).add(a3b.mul_i64(-17280)).add(a3.mul_i64(960)).add(a2b.mul_i64(-11520))
        .add(ab2.mul_i64(5120)).add(ab.mul_i64(-768)).add(b2.mul_i64(12288));
    let h1_0 = a4.mul_i64(38400).add(a3b.mul_i64(-26880)).add(a2b2.mul_i64(-27648)).add(a2b.mul_i64(-82432))
        .add(ab2.mul_i64(34816)).add(b3.mul_i64(16384)).add(b2.mul_i64(40960));

    let h3_4 = a2.mul_i64(90).add(a.mul_i64(-80)).add(b.mul_i64(-160));
    let h3_3 = a2.mul_i64(620).add(ab.mul_i64(-640)).add(b.mul_i64(320));
    let h3_2 = a3.mul_i64(-3600).add(a2.mul_i64(1960)).add(ab.mul_i64(8480)).add(b2.mul_i64(-640)).add(b.mul_i64(-800));
    let h3_1 = a4.mul_i64(-28800).add(a3.mul_i64(29200)).add(a2b.mul_i64(68480)).add(a2.mul_i64(-3200))
        .add(ab.mul_i64(-34560)).add(b2.mul_i64(-20480)).add(b.mul_i64(2560));
    let h3_0 = a4.mul_i64(-115200).add(a3b.mul_i64(46080)).add(a3.mul_i64(62720)).add(a2b.mul_i64(179840))
        .add(ab2.mul_i64(-20480)).add(ab.mul_i64(-51200)).add(b2.mul_i64(-92160));

    let h5_4 = a.mul_i64(54).add(Fp2S::from_fp(FpS::new(16)));
    let h5_3 = a.mul_i64(-268).add(b.mul_i64(128));
    let h5_2 = a2.mul_i64(-3000).add(ab.mul_i64(672)).add(a.mul_i64(64)).add(b.mul_i64(-256));
    let h5_1 = a3.mul_i64(-17280).add(a2.mul_i64(240)).add(ab.mul_i64(6848)).add(b2.mul_i64(768)).add(b.mul_i64(3264));
    let h5_0 = a2b.mul_i64(-27648).add(a2.mul_i64(-17152)).add(ab.mul_i64(10624)).add(b2.mul_i64(16384)).add(b.mul_i64(13312));

    let h6_4 = Fp2S::from_fp(FpS::new(9)).sub(a.mul_i64(9));
    let h6_3 = a.mul_i64(8).add(b.mul_i64(8)).sub(Fp2S::from_fp(FpS::new(16)));
    let h6_2 = a2.mul_i64(360).add(a.mul_i64(-216)).add(b.mul_i64(-144));
    let h6_1 = a3.mul_i64(2880).add(a2.mul_i64(-800)).add(ab.mul_i64(-3680)).add(a.mul_i64(-128)).add(b.mul_i64(1728));
    let h6_0 = a3.mul_i64(11520).add(a2b.mul_i64(-4608)).add(a2.mul_i64(-6912)).add(ab.mul_i64(-4864)).add(b2.mul_i64(-256)).add(b.mul_i64(5120));

    let nb_4 = a.mul_i64(-4).sub(b);
    let nb_3 = nb_4.double().neg();
    let nb_2 = a2.mul_i64(80).add(ab.mul_i64(104)).sub(b.mul_i64(4));
    let nb_1 = a3.mul_i64(1140).add(a2b.mul_i64(432)).add(a2.mul_i64(-132)).add(ab.mul_i64(-888))
        .add(b2.mul_i64(-128)).add(b.mul_i64(16));
    let nb_0 = a3.mul_i64(960).add(a2b.mul_i64(1920)).add(a2.mul_i64(320)).add(ab.mul_i64(-1024))
        .add(b2.mul_i64(-1600)).add(b.mul_i64(-256));

    let h1 = h1_4.mul(t).add(h1_3).mul(t).add(h1_2).mul(t).add(h1_1).mul(t).add(h1_0);
    let h3 = h3_4.mul(t).add(h3_3).mul(t).add(h3_2).mul(t).add(h3_1).mul(t).add(h3_0);
    let h5 = h5_4.mul(t).add(h5_3).mul(t).add(h5_2).mul(t).add(h5_1).mul(t).add(h5_0);
    let h6 = h6_4.mul(t).add(h6_3).mul(t).add(h6_2).mul(t).add(h6_1).mul(t).add(h6_0);
    let nb = nb_4.mul(t).add(nb_3).mul(t).add(nb_2).mul(t).add(nb_1).mul(t).add(nb_0);

    if h5.is_zero() || h6.is_zero() { return None; }
    let inv_5h5 = h5.mul_i64(5).inv();
    let inv_h5 = inv_5h5.mul_i64(5);
    let r = h6.mul(inv_h5);
    let r2 = r.sqr();
    let r4 = r2.sqr();
    let a_prime = h3.mul(r2).mul(inv_5h5).mul_i64(-32);
    let b_prime = h1.mul(r4).mul(inv_h5).mul_i64(256);
    let t_back = r.mul(inv_h5).mul(nb).mul_i64(256);
    Some((a_prime, b_prime, t_back))
}

/// Evaluate a (2^e, 2^e)-isogeny chain given explicit per-step roots `roots`
/// while simultaneously pushing `pts` (0, 1, 2, or 3 points)!
pub fn eval_2e_chain_roots(
    mut a: Fp2S,
    mut b: Fp2S,
    roots: &[Fp2S],
    pts: &mut [KPoint2],
) -> Option<(Fp2S, Fp2S)> {
    if pts.is_empty() {
        for &t in roots {
            let (ap, bp, _) = t2_codomain_only(a, b, t)?;
            a = ap;
            b = bp;
        }
        return Some((a, b));
    }
    for &t in roots {
        let (ap, bp, _, step) = PhiStep::from_step(a, b, t)?;
        for p in pts.iter_mut() {
            *p = step.eval_cf(*p);
        }
        a = ap;
        b = bp;
    }
    Some((a, b))
}

/// Evaluate a (2^e, 2^e)-isogeny chain from compressed 2-bit branch indices via Ferrari's quartic solver
/// while simultaneously pushing `pts` (0, 1, 2, or 3 points)!
pub fn eval_2e_chain_compressed(
    mut a: Fp2S,
    mut b: Fp2S,
    mut t_back: Fp2S,
    branches: &[u8],
    pts: &mut [KPoint2],
) -> Option<(Fp2S, Fp2S, Fp2S)> {
    if pts.is_empty() {
        for &br in branches {
            let roots = ferrari_sorted_branches_ssp(a, b, t_back)?;
            let (ap, bp, tb) = t2_codomain_only(a, b, roots[(br & 3) as usize])?;
            a = ap;
            b = bp;
            t_back = tb;
        }
        return Some((a, b, t_back));
    }
    for &br in branches {
        let roots = ferrari_sorted_branches_ssp(a, b, t_back)?;
        let (ap, bp, tb, step) = PhiStep::from_step(a, b, roots[(br & 3) as usize])?;
        for p in pts.iter_mut() {
            *p = step.eval_cf(*p);
        }
        a = ap;
        b = bp;
        t_back = tb;
    }
    Some((a, b, t_back))
}

/// Verify Cassels-Flynn Kummer quartic K_{a,b}(k1, k2, k3, k4) == 0 over F_{p^2}.
pub fn on_kummer_cf_fp2(a: Fp2S, b: Fp2S, k: KPoint2) -> bool {
    let [k1, k2, k3, k4] = k;
    if k1.is_zero() && k2.is_zero() && k3.is_zero() && k4.is_zero() {
        return false;
    }
    let f6 = Fp2S::ONE;
    let f5 = Fp2S::from_i64(-4);
    let f3 = a.mul_i64(10);
    let f1 = b.mul_i64(-4);
    let f0 = a.sqr().mul_i64(5).sub(b.mul_i64(4));

    let k1_2 = k1.sqr();
    let k2_2 = k2.sqr();
    let k3_2 = k3.sqr();
    let k1_3 = k1_2.mul(k1);
    let k2_3 = k2_2.mul(k2);
    let k3_3 = k3_2.mul(k3);
    let k1_4 = k1_2.sqr();
    let k2_4 = k2_2.sqr();
    let k3_4 = k3_2.sqr();

    let k2_c = k2_2.sub(k1.mul(k3).mul4());
    let k1_c = f0.double().mul(k1_3)
        .add(f1.mul(k1_2).mul(k2))
        .add(f3.mul(k1).mul(k2).mul(k3))
        .add(f5.mul(k2).mul(k3_2))
        .add(f6.double().mul(k3_3))
        .double()
        .neg();

    let k0_c = f1.sqr().mul(k1_4)
        .sub(f0.mul(f3).mul4().mul(k1_3).mul(k2))
        .sub(f1.mul(f3).double().mul(k1_3).mul(k3))
        .add(f0.mul(f5).mul4().mul(k1_2).mul(k2).mul(k3))
        .add(f3.sqr().add(f1.mul(f5).double()).sub(f0.mul(f6).mul4()).mul(k1_2).mul(k3_2))
        .sub(f0.mul(f5).mul4().mul(k1).mul(k2_3))
        .add(f0.mul(f6).mul_i64(8).sub(f1.mul(f5).mul4()).mul(k1).mul(k2_2).mul(k3))
        .add(f1.mul(f6).mul4().mul(k1).mul(k2).mul(k3_2))
        .sub(f3.mul(f5).double().mul(k1).mul(k3_3))
        .sub(f0.mul(f6).mul4().mul(k2_4))
        .sub(f1.mul(f6).mul4().mul(k2_3).mul(k3))
        .sub(f3.mul(f6).mul4().mul(k2).mul(k3_3))
        .add(f5.sqr().mul(k3_4));

    k2_c.mul(k4.sqr()).add(k1_c.mul(k4)).add(k0_c).is_zero()
}

/// Exact cubic RM endomorphism phi_cf(k) over F_{p^2} (for verifying O_5-linearity).
pub fn phi_rm_cf_fp2(a: Fp2S, b: Fp2S, phi: Fp2S, k: KPoint2) -> KPoint2 {
    let [k1, k2, k3, k4] = k;
    let a2 = a.sqr();
    let ab = a.mul(b);
    let phip1 = phi.add(Fp2S::ONE);
    let phim1 = phi.sub(Fp2S::ONE);
    let phip2 = phip1.add(Fp2S::ONE);
    let phip3 = phip2.add(Fp2S::ONE);
    let phim2 = phim1.sub(Fp2S::ONE);
    let two_phip1 = phi.double().add(Fp2S::ONE);
    let three_phi_m1 = phi.mul_i64(3).sub(Fp2S::ONE);
    let seven_phi_p6 = phi.mul_i64(7).add(Fp2S::from_u64(6));
    let three_phi_p4 = phi.mul_i64(3).add(Fp2S::from_u64(4));

    let c_10a = a.mul_i64(10);
    let c_m4b = b.mul4().neg();
    let c_01_13 = a.mul(phip3).mul4().neg();
    let c_01_22 = a.mul(three_phi_m1).double();
    let c_01_33 = phip2.mul4().neg();
    let c_4phip1 = phip1.mul4();
    let c_02_11 = b.mul(phip1).mul4().neg();
    let c_02_c = a.mul(phim2).double().neg();
    let c_03_11 = ab.mul(two_phip1).mul_i64(8);
    let c_03_13 = a2.mul(phip1).mul_i64(5).add(b.mul(phi).double()).mul_i64(8);
    let c_03_22 = a2.mul(phi).mul_i64(5).sub(b.double()).mul_i64(-8);
    let c_16b = b.mul_i64(16);
    let c_03_24 = a.mul(phim1).mul_i64(-10);
    let c_03_33 = a.mul(seven_phi_p6).mul_i64(8);
    let c_03_b22 = a.mul(three_phi_p4).mul_i64(-8);
    let c_03_b23 = a.mul(two_phip1).mul_i64(-16);

    let s1 = k1.sqr();
    let s2 = k2.sqr();
    let s3 = k3.sqr();
    let s4 = k4.sqr();
    let p13 = k1.mul(k3);
    let p23 = k2.mul(k3);
    let p24 = k2.mul(k4);
    let p34 = k3.mul(k4);

    let t_4pp1_s3 = c_4phip1.mul(s3);
    let t_phim1_p24 = phim1.mul(p24);
    let t_4pp1_p34 = c_4phip1.mul(p34);
    let t_phi_p24 = t_phim1_p24.add(p24);

    let m00 = s1.mul(k4.add(c_10a.mul(k2))).add(k2.mul(p13.sub(s2).sub(p23)).mul4());
    let in01 = c_m4b.mul(s1).add(c_01_13.mul(p13)).add(c_01_22.mul(s2)).add(t_phim1_p24).add(c_01_33.mul(s3));
    let m01 = k1.mul(in01).add(c_4phip1.mul(p23.mul(k2.add(k3))));
    let in02 = c_02_11.mul(s1).add(c_02_c.mul(p13.add(s2))).sub(t_phi_p24).sub(t_4pp1_s3);
    let m02 = k2.mul(in02).add(phip2.mul(k1.mul(p34)));
    let in03_a = c_03_11.mul(s1).add(c_03_13.mul(p13)).add(c_03_22.mul(s2))
        .add(c_16b.mul(p23)).add(c_03_24.mul(p24)).add(c_03_33.mul(s3)).sub(phim1.mul(s4));
    let in03_b = c_03_b22.mul(s2).add(c_03_b23.mul(p23)).sub(p24.mul4())
        .add(t_4pp1_s3.mul4()).sub(t_4pp1_p34);
    let m03 = k1.mul(in03_a).add(k3.mul(in03_b));
    [m00, m01, m02, m03]
}

pub fn proj_eq(p1: KPoint2, p2: KPoint2) -> bool {
    if p1.iter().all(|x| x.is_zero()) || p2.iter().all(|x| x.is_zero()) {
        return false;
    }
    for i in 0..4 {
        for j in (i + 1)..4 {
            if !p1[i].mul(p2[j]).sub(p1[j].mul(p2[i])).is_zero() {
                return false;
            }
        }
    }
    true
}

pub fn is_origin(p: KPoint2) -> bool {
    p[0].is_zero() && p[1].is_zero() && p[2].is_zero() && !p[3].is_zero()
}
