// Exact BigInt Humbert254 Cryptography Engine + Real n=7 Smooth Plane Quartic & Phi_7 Geometry
// Runs the ACTUAL certified 127-bit prime field F_{2^127 - 14420319}, 251-bit prime subgroup q,
// degree-3 cubic Kummer RM endomorphism M(k), Babai 2D GLV, X-Humbert254 DH, and qDSA-Humbert254!

import { HUMBERT254_PARAMS } from './data.js';

const P = BigInt(HUMBERT254_PARAMS.prime.p);
const Q = BigInt(HUMBERT254_PARAMS.group_order.q);
const LAM = BigInt(HUMBERT254_PARAMS.glv.lambda);
const A_CURVE = BigInt(HUMBERT254_PARAMS.curve_ab.a);
const B_CURVE = BigInt(HUMBERT254_PARAMS.curve_ab.b);
const PHI = BigInt(HUMBERT254_PARAMS.curve_ab.phi);
const O_CAN = HUMBERT254_PARAMS.kummer_can.O_can.map(BigInt);
const DUAL_SQ = HUMBERT254_PARAMS.kummer_can.dual_sq.map(BigInt);
const T_MAT = HUMBERT254_PARAMS.kummer_can.T_mat.map(r => r.map(BigInt));
const T_INV = HUMBERT254_PARAMS.kummer_can.T_inv.map(r => r.map(BigInt));
const G_CAN = HUMBERT254_PARAMS.base_point.G_can.map(BigInt);

const BABAI = {
  a1: BigInt(HUMBERT254_PARAMS.glv.babai_b1[0]),
  b1: BigInt(HUMBERT254_PARAMS.glv.babai_b1[1]),
  a2: BigInt(HUMBERT254_PARAMS.glv.babai_b2[0]),
  b2: BigInt(HUMBERT254_PARAMS.glv.babai_b2[1]),
  c1: BigInt(HUMBERT254_PARAMS.glv.c1),
  c1_neg: HUMBERT254_PARAMS.glv.c1_neg,
  c2: BigInt(HUMBERT254_PARAMS.glv.c2),
  c2_neg: HUMBERT254_PARAMS.glv.c2_neg,
};

const mod = (x, m = P) => {
  const r = x % m;
  return r >= 0n ? r : r + m;
};
const add = (a, b) => { const s = a + b; return s >= P ? s - P : s; };
const sub = (a, b) => { const d = a - b; return d < 0n ? d + P : d; };
const mul = (a, b) => (a * b) % P;
const sqr = (a) => (a * a) % P;

function modPow(base, exp, m = P) {
  let res = 1n, b = mod(base, m), e = exp;
  while (e > 0n) {
    if (e & 1n) res = (res * b) % m;
    e >>= 1n;
    if (e > 0n) b = (b * b) % m;
  }
  return res;
}

function modInv(a, m = P) {
  let t = 0n, newt = 1n;
  let r = m, newr = mod(a, m);
  while (newr !== 0n) {
    const q = r / newr;
    [t, newt] = [newt, t - q * newt];
    [r, newr] = [newr, r - q * newr];
  }
  return t < 0n ? t + m : t;
}

function modSqrt(n) {
  n = mod(n);
  if (n === 0n) return 0n;
  if (modPow(n, (P - 1n) >> 1n) !== 1n) return null;
  let q = P - 1n, s = 0n;
  while ((q & 1n) === 0n) { q >>= 1n; s++; }
  let z = 2n;
  while (modPow(z, (P - 1n) >> 1n) !== P - 1n) z++;
  let m = s, c = modPow(z, q), t = modPow(n, q), r = modPow(n, (q + 1n) >> 1n);
  while (t !== 1n) {
    let i = 1n, tmp = sqr(t);
    while (tmp !== 1n) { tmp = sqr(tmp); i++; }
    let b = modPow(c, 1n << (m - i - 1n));
    m = i; c = sqr(b); t = mul(t, c); r = mul(r, b);
  }
  return r;
}

function hadamard(v) {
  const t1 = add(v[0], v[1]), t2 = sub(v[0], v[1]);
  const t3 = add(v[2], v[3]), t4 = sub(v[2], v[3]);
  return [add(t1, t3), sub(t1, t3), add(t2, t4), sub(t2, t4)];
}

function matVec(M, v) {
  return M.map(row =>
    add(add(mul(row[0], v[0]), mul(row[1], v[1])), add(mul(row[2], v[2]), mul(row[3], v[3])))
  );
}

function normInv4(pt) {
  return [1n, mul(pt[0], modInv(pt[1])), mul(pt[0], modInv(pt[2])), mul(pt[0], modInv(pt[3]))];
}

const INV_O = normInv4(O_CAN);
const INV_DUAL = normInv4(DUAL_SQ);

function scale4(inv, v) {
  return [v[0], mul(v[1], inv[1]), mul(v[2], inv[2]), mul(v[3], inv[3])];
}

function projEq(p, q) {
  for (let i = 0; i < 4; i++) {
    for (let j = i + 1; j < 4; j++) {
      if (mul(p[i], q[j]) !== mul(p[j], q[i])) return false;
    }
  }
  return true;
}

// Precompute Row 0 of degree-3 cubic M(k) for phi and phi^{-1}
function makePhiConsts(phi) {
  const a = A_CURVE, b = B_CURVE;
  const a2 = sqr(a), ab = mul(a, b);
  const phip1 = add(phi, 1n), phim1 = sub(phi, 1n), phip2 = add(phip1, 1n), phip3 = add(phip2, 1n), phim2 = sub(phim1, 1n);
  const twoPhip1 = add(mul(phi, 2n), 1n);
  const threePhiM1 = sub(mul(phi, 3n), 1n);
  const sevenPhiP6 = add(mul(phi, 7n), 6n);
  const threePhiP4 = add(mul(phi, 3n), 4n);
  return {
    c_10a: mul(a, 10n),
    c_m4b: mod(-4n * b),
    c_01_13: mod(-4n * mul(a, phip3)),
    c_01_22: mul(2n, mul(a, threePhiM1)),
    c_phim1: phim1,
    c_01_33: mod(-4n * phip2),
    c_4phip1: mul(4n, phip1),
    c_02_11: mod(-4n * mul(b, phip1)),
    c_02_c: mod(-2n * mul(a, phim2)),
    c_phip2: phip2,
    c_03_11: mul(8n, mul(ab, twoPhip1)),
    c_03_13: mul(8n, add(mul(5n, mul(a2, phip1)), mul(2n, mul(b, phi)))),
    c_03_22: mod(-8n * sub(mul(5n, mul(a2, phi)), mul(2n, b))),
    c_16b: mul(16n, b),
    c_03_24: mod(-10n * mul(a, phim1)),
    c_03_33: mul(8n, mul(a, sevenPhiP6)),
    c_03_b22: mod(-8n * mul(a, threePhiP4)),
    c_03_b23: mod(-16n * mul(a, twoPhip1)),
  };
}

const PHI_C = makePhiConsts(PHI);
const PHI_INV_C = makePhiConsts(mod(-1n - PHI));

function evalPhiRow0(c, k) {
  const [k1, k2, k3, k4] = k;
  const s1 = sqr(k1), s2 = sqr(k2), s3 = sqr(k3), s4 = sqr(k4);
  const p13 = mul(k1, k3), p23 = mul(k2, k3), p24 = mul(k2, k4), p34 = mul(k3, k4);
  const t4pp1s3 = mul(c.c_4phip1, s3);
  const tphim1p24 = mul(c.c_phim1, p24);
  const t4pp1p34 = mul(c.c_4phip1, p34);
  const tphip24 = add(tphim1p24, p24);

  const m00 = add(mul(s1, add(k4, mul(c.c_10a, k2))), mul(4n, mul(k2, sub(sub(p13, s2), p23))));
  const in01 = add(add(add(mul(c.c_m4b, s1), mul(c.c_01_13, p13)), add(mul(c.c_01_22, s2), tphim1p24)), mul(c.c_01_33, s3));
  const m01 = add(mul(k1, in01), mul(c.c_4phip1, mul(p23, add(k2, k3))));
  const in02 = sub(sub(add(mul(c.c_02_11, s1), mul(c.c_02_c, add(p13, s2))), tphip24), t4pp1s3);
  const m02 = add(mul(k2, in02), mul(c.c_phip2, mul(k1, p34)));
  const in03a = sub(
    add(add(add(mul(c.c_03_11, s1), mul(c.c_03_13, p13)), add(mul(c.c_03_22, s2), mul(c.c_16b, p23))),
        add(mul(c.c_03_24, p24), mul(c.c_03_33, s3))),
    mul(c.c_phim1, s4)
  );
  const in03b = sub(add(sub(add(mul(c.c_03_b22, s2), mul(c.c_03_b23, p23)), mul(4n, p24)), mul(4n, t4pp1s3)), t4pp1p34);
  const m03 = add(mul(k1, in03a), mul(k3, in03b));
  return [m00, m01, m02, m03];
}

export function phiCan(pCan) {
  const k = matVec(T_INV, pCan);
  return matVec(T_MAT, evalPhiRow0(PHI_C, k));
}

export function phiInvCan(pCan) {
  const k = matVec(T_INV, pCan);
  return matVec(T_MAT, evalPhiRow0(PHI_INV_C, k));
}

function dbladd1d(r0, r1, pInv) {
  const u0 = hadamard(r0.map(sqr));
  const u1 = hadamard(r1.map(sqr));
  const v0 = scale4(INV_DUAL, u0);
  const dp = [mul(v0[0], u0[0]), mul(v0[1], u0[1]), mul(v0[2], u0[2]), mul(v0[3], u0[3])];
  const ap = [mul(v0[0], u1[0]), mul(v0[1], u1[1]), mul(v0[2], u1[2]), mul(v0[3], u1[3])];
  return [scale4(INV_O, hadamard(dp)), scale4(pInv, hadamard(ap))];
}

export function ladder1d(pCan, k) {
  k = mod(k, Q);
  if (k === 0n) return O_CAN;
  const pInv = normInv4(pCan);
  let r0 = O_CAN, r1 = pCan;
  const bits = k.toString(2);
  for (let i = 0; i < bits.length; i++) {
    if (bits[i] === '0') {
      [r0, r1] = dbladd1d(r0, r1, pInv);
    } else {
      const [d, a] = dbladd1d(r1, r0, pInv);
      r0 = a; r1 = d;
    }
  }
  return r0;
}

export function babaiDecompose(k) {
  k = mod(k, Q);
  const q1Mag = (k * BABAI.c1 + (1n << 255n)) >> 256n;
  const q2Mag = (k * BABAI.c2 + (1n << 255n)) >> 256n;
  const q1 = BABAI.c1_neg ? -q1Mag : q1Mag;
  const q2 = BABAI.c2_neg ? -q2Mag : q2Mag;
  const k0 = k - q1 * BABAI.a1 - q2 * BABAI.a2;
  const k1 = -q1 * BABAI.b1 - q2 * BABAI.b2;
  return { k0, k1, bits0: (k0 < 0n ? -k0 : k0).toString(2).length, bits1: (k1 < 0n ? -k1 : k1).toString(2).length };
}

// 4-state 2D GLV differential addition ladder
const STAY_OPS = {
  '0,0': [0, [[0,-1],[1,0],[2,1]]], '0,1': [1, [[0,0],[1,-1],[2,3]]], '0,2': [2, [[0,1],[1,3],[2,-1]]],
  '1,0': [0, [[0,-1],[1,0],[2,2]]], '1,1': [1, [[0,0],[1,-1],[2,1]]], '1,3': [2, [[0,2],[1,1],[2,-1]]],
  '2,0': [0, [[0,-1],[1,1],[2,2]]], '2,2': [1, [[0,1],[1,-1],[2,0]]], '2,3': [2, [[0,2],[1,0],[2,-1]]],
  '3,1': [0, [[0,-1],[1,3],[2,1]]], '3,2': [1, [[0,3],[1,-1],[2,0]]], '3,3': [2, [[0,1],[1,0],[2,-1]]],
};
const SWITCH_OPS = {
  '0,1': [[0,0,-1],[0,1,0],[1,2,3]], '0,2': [[0,0,-1],[0,2,1],[1,2,3]], '0,3': [[0,1,0],[0,2,1],[1,2,3]],
  '1,0': [[0,1,0],[1,1,-1],[0,2,2]], '1,2': [[0,1,0],[0,2,2],[1,2,1]], '1,3': [[1,1,-1],[0,2,2],[1,2,1]],
  '2,0': [[0,1,1],[0,2,2],[1,1,-1]], '2,1': [[0,1,1],[0,2,2],[1,2,0]], '2,3': [[0,2,2],[1,1,-1],[1,2,0]],
  '3,0': [[0,1,3],[0,2,1],[1,2,0]], '3,1': [[0,1,3],[0,2,1],[2,2,-1]], '3,2': [[0,1,3],[1,2,0],[2,2,-1]],
};

export function glv2dScalarMul(pCan, k) {
  const { k0, k1, bits0, bits1 } = babaiDecompose(k);
  const a = k0 < 0n ? -k0 : k0;
  const b = k1 < 0n ? -k1 : k1;
  if (a === 0n && b === 0n) return { point: O_CAN, k0, k1, bits0, bits1 };

  const kP = matVec(T_INV, pCan);
  const kQ = evalPhiRow0(PHI_C, kP);
  const kPPQ = evalPhiRow0(PHI_INV_C, kP);
  const kPMQ = evalPhiRow0(PHI_C, kQ);
  const qCan = matVec(T_MAT, kQ);
  const ppqCan = matVec(T_MAT, kPPQ);
  const pmqCan = matVec(T_MAT, kPMQ);

  const oppSign = (k0 < 0n) !== (k1 < 0n);
  const ppqPt = oppSign ? pmqCan : ppqCan;
  const invTable = [
    normInv4(pCan),
    normInv4(qCan),
    normInv4(oppSign ? pmqCan : ppqCan),
    normInv4(oppSign ? ppqCan : pmqCan),
  ];

  const nbits = Math.max(bits0, bits1, 1);
  const bitCodes = new Array(nbits);
  for (let i = 0; i < nbits; i++) {
    const sh = BigInt(nbits - 1 - i);
    bitCodes[i] = Number(((a >> sh) & 1n) | (((b >> sh) & 1n) << 1n));
  }
  const states = new Array(nbits + 1);
  states[nbits] = 0;
  for (let i = nbits - 1; i >= 0; i--) {
    const bc = bitCodes[i], sn = states[i + 1];
    states[i] = (sn !== 3 - bc) ? sn : bc;
  }

  let r = [
    [O_CAN, pCan, qCan],
    [O_CAN, pCan, ppqPt],
    [O_CAN, qCan, ppqPt],
    [pCan, qCan, ppqPt],
  ][states[0]];

  for (let idx = 0; idx < nbits; idx++) {
    const s = states[idx], bc = bitCodes[idx], sn = states[idx + 1];
    const u = [hadamard(r[0].map(sqr)), hadamard(r[1].map(sqr)), hadamard(r[2].map(sqr))];
    if (s === sn) {
      const [base, ops] = STAY_OPS[`${s},${bc}`];
      const vb = scale4(INV_DUAL, u[base]);
      r = ops.map(([other, dc]) => {
        const uo = u[other];
        const w = hadamard([mul(vb[0], uo[0]), mul(vb[1], uo[1]), mul(vb[2], uo[2]), mul(vb[3], uo[3])]);
        return scale4(dc < 0 ? INV_O : invTable[dc], w);
      });
    } else {
      const ops = SWITCH_OPS[`${s},${sn}`];
      const v0 = scale4(INV_DUAL, u[0]);
      const extraIdx = (s === 3 && (sn === 1 || sn === 2)) ? 2 : 1;
      const ve = scale4(INV_DUAL, u[extraIdx]);
      r = ops.map(([i, j, dc]) => {
        const [va, ub] = i === 0 ? [v0, u[j]] : (i === extraIdx ? [ve, u[j]] : [ve, u[i]]);
        const w = hadamard([mul(va[0], ub[0]), mul(va[1], ub[1]), mul(va[2], ub[2]), mul(va[3], ub[3])]);
        return scale4(dc < 0 ? INV_O : invTable[dc], w);
      });
    }
  }
  return { point: r[0], k0, k1, bits0, bits1 };
}

// Renes-Smith exact Kummer biquadratic verification: R in {P+Q, P-Q} (0 inversions!)
const INV_4A = modInv(mul(4n, DUAL_SQ[0]));
const BIQUAD_PAIRS = [[[0,1],[2,3]], [[0,2],[1,3]], [[0,3],[1,2]]];
const BIQUAD_C = BIQUAD_PAIRS.map(([[i,j],[k,l]]) => {
  const oij = mul(O_CAN[i], O_CAN[j]), okl = mul(O_CAN[k], O_CAN[l]);
  const invDen2 = mul(2n, modInv(sub(sqr(oij), sqr(okl))));
  return {
    ps: mul(oij, invDen2), pc: mul(okl, invDen2),
    cs: mod(-mul(okl, invDen2)), cc: mod(-mul(oij, invDen2)),
  };
});

export function verifySumOrDiff(p, q, r) {
  const up = hadamard(p.map(sqr)), uq = hadamard(q.map(sqr));
  const v = scale4(INV_DUAL, up);
  const w = hadamard([mul(v[0], uq[0]), mul(v[1], uq[1]), mul(v[2], uq[2]), mul(v[3], uq[3])]);
  const bDiag = w.map(x => mul(x, INV_4A));
  const r2 = r.map(sqr);
  for (let idx = 0; idx < 3; idx++) {
    const [[i,j],[k,l]] = BIQUAD_PAIRS[idx];
    const c = BIQUAD_C[idx];
    const pij = mul(p[i], p[j]), pkl = mul(p[k], p[l]);
    const qij = mul(q[i], q[j]), qkl = mul(q[k], q[l]);
    const same = add(mul(pij, qij), mul(pkl, qkl));
    const cross = add(mul(pij, qkl), mul(pkl, qij));
    const bij = sub(mul(c.ps, same), mul(c.pc, cross));
    const bkl = sub(mul(c.cs, same), mul(c.cc, cross));
    if (add(mul(r2[i], bDiag[j]), mul(r2[j], bDiag[i])) !== mul(mul(r[i], r[j]), bij)) return false;
    if (add(mul(r2[k], bDiag[l]), mul(r2[l], bDiag[k])) !== mul(mul(r[k], r[l]), bkl)) return false;
  }
  return true;
}

function cfQuadCoeffs(u, v) {
  const f6 = 1n, f5 = mod(-4n), f3 = mul(10n, A_CURVE), f1 = mod(-4n * B_CURVE);
  const f0 = sub(mul(5n, sqr(A_CURVE)), mul(4n, B_CURVE));
  const u2 = sqr(u), v2 = sqr(v), u3 = mul(u2, u), v3 = mul(v2, v), u4 = sqr(u2), v4 = sqr(v2);
  const k2 = sub(u2, mul(4n, v));
  const k1 = mod(-2n * add(add(add(mul(2n, f0), mul(f1, u)), add(mul(f3, mul(u, v)), mul(f5, mul(u, v2)))), mul(2n, mul(f6, v3))));
  const k0 = mod(
    sqr(f1) - 4n*f0*f3*u - 2n*f1*f3*v + 4n*f0*f5*u*v + (sqr(f3) + 2n*f1*f5 - 4n*f0*f6)*v2
    - 4n*f0*f5*u3 + (8n*f0*f6 - 4n*f1*f5)*u2*v + 4n*f1*f6*u*v2 - 2n*f3*f5*v3
    - 4n*f0*f6*u4 - 4n*f1*f6*u3*v - 4n*f3*f6*u*v3 + sqr(f5)*v4
  );
  return [k2, k1, k0];
}

export function compressPoint(pCan) {
  const k = matVec(T_INV, pCan);
  if (k[0] === 0n) return '00'.repeat(15) + '80' + '00'.repeat(16);
  const inv1 = modInv(k[0]);
  const u = mul(k[1], inv1), v = mul(k[2], inv1), k4 = mul(k[3], inv1);
  const [k2c, k1c] = cfQuadCoeffs(u, v);
  const discRoot = add(mul(mul(2n, k2c), k4), k1c);
  const signBit = discRoot & 1n;
  const vPacked = v | (signBit << 127n);
  return u.toString(16).padStart(32, '0') + vPacked.toString(16).padStart(32, '0');
}

export function decompressPoint(hex) {
  if (!/^[0-9a-fA-F]{64}$/.test(hex)) return null;
  const u = BigInt('0x' + hex.slice(0, 32));
  const vPacked = BigInt('0x' + hex.slice(32, 64));
  const signBit = (vPacked >> 127n) & 1n;
  const v = vPacked & ((1n << 127n) - 1n);
  if (u >= P || v >= P) return null;
  const [k2c, k1c, k0c] = cfQuadCoeffs(u, v);
  if (k2c === 0n) return null;
  const disc = sub(sqr(k1c), mul(4n, mul(k2c, k0c)));
  let s = modSqrt(disc);
  if (s === null) return null;
  if ((s & 1n) !== signBit) s = sub(0n, s);
  const k4 = mul(sub(s, k1c), modInv(mul(2n, k2c)));
  return matVec(T_MAT, [1n, u, v, k4]);
}

async function sha256Hex(str) {
  const data = new TextEncoder().encode(str);
  const buf = await crypto.subtle.digest('SHA-256', data);
  return Array.from(new Uint8Array(buf)).map(b => b.toString(16).padStart(2, '0')).join('');
}

export async function runLiveDH(aliceSeedStr, bobSeedStr) {
  const t0 = performance.now();
  const hA = await sha256Hex('Humbert254-sk:' + aliceSeedStr);
  const hB = await sha256Hex('Humbert254-sk:' + bobSeedStr);
  const skA = mod(BigInt('0x' + hA), Q - 1n) + 1n;
  const skB = mod(BigInt('0x' + hB), Q - 1n) + 1n;

  const resA = glv2dScalarMul(G_CAN, skA);
  const resB = glv2dScalarMul(G_CAN, skB);
  const pkA = compressPoint(resA.point);
  const pkB = compressPoint(resB.point);

  const ptB = decompressPoint(pkB);
  const ptA = decompressPoint(pkA);
  const ssABPt = glv2dScalarMul(ptB, skA).point;
  const ssBAPt = glv2dScalarMul(ptA, skB).point;

  const ssAB = await sha256Hex('X-Humbert254-DH-v1:' + compressPoint(ssABPt));
  const ssBA = await sha256Hex('X-Humbert254-DH-v1:' + compressPoint(ssBAPt));
  const elapsedMs = (performance.now() - t0).toFixed(1);

  return {
    skA: skA.toString(16), skB: skB.toString(16),
    pkA, pkB, ssAB, ssBA,
    match: ssAB === ssBA && projEq(ssABPt, ssBAPt),
    babaiA: { k0: resA.k0.toString(), k1: resA.k1.toString(), bits0: resA.bits0, bits1: resA.bits1 },
    elapsedMs,
  };
}

export async function runLiveQdsaSign(seedStr, message) {
  const t0 = performance.now();
  const sk = mod(BigInt('0x' + await sha256Hex('Humbert254-sk:' + seedStr)), Q - 1n) + 1n;
  const pkPt = glv2dScalarMul(G_CAN, sk).point;
  const pkHex = compressPoint(pkPt);

  const r = mod(BigInt('0x' + await sha256Hex('qDSA-nonce:' + seedStr + ':' + message)), Q - 1n) + 1n;
  const Rpt = glv2dScalarMul(G_CAN, r).point;
  const rHex = compressPoint(Rpt);

  const h = mod(BigInt('0x' + await sha256Hex('qDSA-chal:' + rHex + ':' + pkHex + ':' + message)), Q);
  const s = mod(r - h * sk, Q);
  const sHex = s.toString(16).padStart(64, '0');
  const elapsedMs = (performance.now() - t0).toFixed(1);
  return { pkHex, rHex, sHex, sigHex: rHex + sHex, hHex: h.toString(16), elapsedMs };
}

export async function runLiveQdsaVerify(pkHex, message, sigHex) {
  const t0 = performance.now();
  if (!/^[0-9a-fA-F]{128}$/.test(sigHex) || !/^[0-9a-fA-F]{64}$/.test(pkHex)) {
    return { valid: false, reason: 'Invalid hex length', elapsedMs: '0.1' };
  }
  const rHex = sigHex.slice(0, 64);
  const s = BigInt('0x' + sigHex.slice(64, 128));
  if (s >= Q) return { valid: false, reason: 'Scalar s >= q', elapsedMs: '0.1' };
  const qPt = decompressPoint(pkHex);
  const rPt = decompressPoint(rHex);
  if (!qPt || !rPt) return { valid: false, reason: 'Point not on Kummer quartic K_{E,T}', elapsedMs: (performance.now() - t0).toFixed(1) };

  const h = mod(BigInt('0x' + await sha256Hex('qDSA-chal:' + rHex + ':' + pkHex + ':' + message)), Q);
  const p1 = glv2dScalarMul(G_CAN, s).point;
  const p2 = glv2dScalarMul(qPt, h).point;
  const valid = verifySumOrDiff(p1, p2, rPt);
  return {
    valid,
    reason: valid ? 'Biquadratic check R_i^2 B_jj + R_j^2 B_ii == R_i R_j B_ij PASSED (0 Jacobian lifts!)' : 'Biquadratic check FAILED (R not in { [s]G +/- [h]Q })',
    elapsedMs: (performance.now() - t0).toFixed(1),
  };
}

export function runQuickCertify() {
  const t0 = performance.now();
  const qG = ladder1d(G_CAN, Q);
  const phiG = phiCan(G_CAN);
  const lamG = glv2dScalarMul(G_CAN, LAM).point;
  const phiInvG = phiInvCan(G_CAN);
  const lamP1G = glv2dScalarMul(G_CAN, LAM + 1n).point;
  return {
    qG_is_O: projEq(qG, O_CAN),
    phiG_eq_lamG: projEq(phiG, lamG),
    phiInvG_eq_lamP1G: projEq(phiInvG, lamP1G),
    elapsedMs: (performance.now() - t0).toFixed(1),
  };
}

// ============================================================================
// n = 7 Smooth Plane Quartic Q_{E,T}(Z1, Z2, Z3) = 0 & Explicit Phi_7(Z; W)
// ============================================================================
export const ALPHA7 = 2 * Math.cos((2 * Math.PI) / 7); // 1.246979603717467

export function evalP3Q_n7(u, p3, p4h, x, y) {
  // Affine chart Z3 = 1, Z1 = x, Z2 = y
  const Z1 = x, Z2 = y, Z3 = 1;
  const p5 = u * u * p4h - p3 * p3 * p3;
  const q1 = -u * Z1**3 * Z3 + u * u * Z1**2 * Z3**2 - 2 * u * p4h * Z1 * Z3**3 + p5 * Z3**4;
  const q2 = -p3 * Z1**2 * Z2**2 - p4h * Z1 * Z2**3 + p3 * p3 * Z2**4 + 2 * u * p3 * Z1 * Z2**2 * Z3;
  const q3 = -2 * p3 * p3 * Z1 * Z2 * Z3**2 - 2 * u * p4h * Z2**3 * Z3 - p3 * p4h * Z2**2 * Z3**2;
  return p3 * (q1 + q2 + q3) + u * (p4h * p4h + p5) * Z2 * Z3**3;
}

// Exact 9-term bidegree-(2,1) correspondence Phi_7(Z; W) = c1*W1 + c2*W2 + c3*W3
export function phi7LineCoeffs(u, p3, p4h, Z1, Z2, Z3) {
  const a = ALPHA7, a2 = a * a;
  const p5 = u * u * p4h - p3 * p3 * p3;
  const c1 = u * p3 * (a2 + a - 1) * Z1 * Z3 + p3 * p3 * (a2 - 1) * Z2 * Z2 - u * p4h * a * Z2 * Z3;
  const c2 = p3 * p3 * a2 * Z1 * Z2 + u * p4h * (a2 - 1) * Z1 * Z3 - p5 * Z3 * Z3;
  const c3 = u * p3 * a * Z1 * Z1 - u * p4h * Z1 * Z2 + p5 * (a - 1) * Z2 * Z3;
  return [c1, c2, c3];
}

// Conic C_P(W) = Phi_7(W; P) = q11*W1^2 + q22*W2^2 + q33*W3^2 + q12*W1*W2 + q13*W1*W3 + q23*W2*W3
export function phi7ConicCoeffs(u, p3, p4h, P1, P2, P3) {
  const a = ALPHA7, a2 = a * a;
  const p5 = u * u * p4h - p3 * p3 * p3;
  const q11 = u * p3 * a * P3;
  const q22 = p3 * p3 * (a2 - 1) * P1;
  const q33 = -p5 * P2;
  const q12 = p3 * p3 * a2 * P2 - u * p4h * P3;
  const q13 = u * p3 * (a2 + a - 1) * P1 + u * p4h * (a2 - 1) * P2;
  const q23 = -u * p4h * a * P1 + p5 * (a - 1) * P3;
  return { q11, q22, q33, q12, q13, q23 };
}

export function evalConic(C, x, y) {
  return C.q11*x*x + C.q22*y*y + C.q33 + C.q12*x*y + C.q13*x + C.q23*y;
}

// Analytically intersect Line L_P (c1*x + c2*y + c3 = 0) with Conic C_P(x, y) = 0 -> exact 2 points P', P''!
export function intersectLineConic(L, C) {
  const [c1, c2, c3] = L;
  let pts = [];
  if (Math.abs(c2) >= Math.abs(c1) && Math.abs(c2) > 1e-12) {
    // y = -(c1*x + c3) / c2 = m*x + k
    const m = -c1 / c2, k = -c3 / c2;
    const A = C.q11 + C.q12 * m + C.q22 * m * m;
    const B = C.q12 * k + 2 * C.q22 * m * k + C.q13 + C.q23 * m;
    const D = C.q22 * k * k + C.q23 * k + C.q33;
    const disc = B * B - 4 * A * D;
    if (Math.abs(A) > 1e-12 && disc >= -1e-7) {
      const sd = Math.sqrt(Math.max(0, disc));
      const x1 = (-B + sd) / (2 * A), x2 = (-B - sd) / (2 * A);
      pts = [[x1, m * x1 + k], [x2, m * x2 + k]];
    }
  } else if (Math.abs(c1) > 1e-12) {
    // x = -(c2*y + c3) / c1 = m*y + k
    const m = -c2 / c1, k = -c3 / c1;
    const A = C.q22 + C.q12 * m + C.q11 * m * m;
    const B = C.q12 * k + 2 * C.q11 * m * k + C.q23 + C.q13 * m;
    const D = C.q11 * k * k + C.q13 * k + C.q33;
    const disc = B * B - 4 * A * D;
    if (Math.abs(A) > 1e-12 && disc >= -1e-7) {
      const sd = Math.sqrt(Math.max(0, disc));
      const y1 = (-B + sd) / (2 * A), y2 = (-B - sd) / (2 * A);
      pts = [[m * y1 + k, y1], [m * y2 + k, y2]];
    }
  }
  return pts;
}
