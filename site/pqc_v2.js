// Exact PQC v2 Mathematical Engines for Humbert254 Interactive Lab (Zero Dependencies)
// 1. HumbertSign Dual-Compressed Signature (0 field elements in sig!) on real SSP_GRAPHS
// 2. Exact 20-polynomial H_5 Kummer Pushforward Phi_t : K_{a,b} -> K_{a',b'} (3S + 39M + 0I)
// 3. Exact Genus-3 F_8-Symplectic Geometry (9 lines <-> 36 even thetas, 28 odd bitangents) + Scaling

import { SSP_GRAPHS } from './data.js';

// ============================================================================
// SHA-256 helper (works in both browser WebCrypto and Node.js 20+)
// ============================================================================
async function sha256Bytes(str) {
  const data = new TextEncoder().encode(str);
  const buf = await globalThis.crypto.subtle.digest('SHA-256', data);
  return new Uint8Array(buf);
}

// ============================================================================
// 1. HUMBERTSIGN DUAL-COMPRESSED SIGNATURE ENGINE (ZERO FIELD ELEMENTS IN SIG!)
// ============================================================================
const HS_GRAPH_CACHE = {};

export function getHumbertSignGraph(pKey = '59') {
  if (HS_GRAPH_CACHE[pKey]) return HS_GRAPH_CACHE[pKey];
  const raw = SSP_GRAPHS[pKey];
  if (!raw) throw new Error(`Unknown SSP graph prime: ${pKey}`);
  const n = raw.numVertices;
  // Build canonical symmetric simple adjacency (unique neighbors v != u, sorted)
  const nbrs = Array.from({ length: n }, (_, u) => {
    const set = new Set();
    for (const v of raw.adj[u]) {
      if (v !== u) set.add(v);
    }
    return Array.from(set).sort((a, b) => a - b);
  });
  const seedId = pKey === '29' ? 1 : 0; // v1=(1,16) for p=29, v0=(1,31) for p=59 -> both X_{1, 3/2}!
  const g = {
    p: raw.p,
    pKey,
    kind: raw.kind,
    lambda2: raw.lambda2,
    numVertices: n,
    vertices: raw.vertices,
    nbrs,
    seedId,
    lSk: 10,
    lCom: 10,
    lCh: 8,
    lResp: pKey === '29' ? 10 : 12,
  };
  HS_GRAPH_CACHE[pKey] = g;
  return g;
}

function nonBackCands(g, u, prev) {
  const list = g.nbrs[u];
  const filtered = prev === -1 ? list : list.filter(v => v !== prev);
  return filtered.length > 0 ? filtered : list;
}

function randomNonBackWalk(g, start, len) {
  const path = [start];
  let prev = -1;
  let curr = start;
  for (let i = 0; i < len; i++) {
    const cands = nonBackCands(g, curr, prev);
    const next = cands[Math.floor(Math.random() * cands.length)];
    prev = curr;
    curr = next;
    path.push(curr);
  }
  return path;
}

// Exact backward-DP uniform ZK rerouting:
// Count & uniformly sample non-backtracking walk of length L from startU to targetU
// whose final step arrives from prev != forbiddenPrevAtTarget (preventing backtrack into dual challenge!).
function uniformZkReroute(g, startU, targetU, forbiddenPrevAtTarget, L) {
  const n = g.numVertices;
  // State: (curr, prevIdx) where prevIdx in 0..n (n represents prev = -1)
  // dp[step][u][prev] = BigInt count of valid walks from (u, prev) of remaining length (L - step)
  const stride = n + 1;
  const dp = Array.from({ length: L + 1 }, () =>
    Array.from({ length: n }, () => new Array(stride).fill(0n))
  );

  // Base case at step = L: must be at targetU with prev != forbiddenPrevAtTarget
  for (let prev = 0; prev < n; prev++) {
    if (prev !== forbiddenPrevAtTarget) {
      dp[L][targetU][prev] = 1n;
    }
  }

  for (let step = L - 1; step >= 0; step--) {
    for (let u = 0; u < n; u++) {
      const prevChoices = step === 0 ? [n] : g.nbrs[u];
      for (const prev of prevChoices) {
        const realPrev = prev === n ? -1 : prev;
        const cands = nonBackCands(g, u, realPrev);
        let sum = 0n;
        for (const v of cands) {
          sum += dp[step + 1][v][u];
        }
        dp[step][u][prev] = sum;
      }
    }
  }

  const totalPaths = dp[0][startU][n];
  if (totalPaths === 0n) return null;

  // Sample uniformly in [0, totalPaths - 1]
  // Use random 48-bit chunks for uniform BigInt sampling
  let r = 0n;
  const bits = totalPaths.toString(2).length + 16;
  for (let b = 0; b < bits; b += 30) {
    r = (r << 30n) | BigInt(Math.floor(Math.random() * (1 << 30)));
  }
  r = r % totalPaths;

  const path = [startU];
  let curr = startU;
  let prev = n;
  for (let step = 0; step < L; step++) {
    const realPrev = prev === n ? -1 : prev;
    const cands = nonBackCands(g, curr, realPrev);
    let chosen = cands[0];
    for (const v of cands) {
      const cnt = dp[step + 1][v][curr];
      if (r < cnt) {
        chosen = v;
        break;
      }
      r -= cnt;
    }
    prev = curr;
    curr = chosen;
    path.push(curr);
  }
  return { path, totalPaths };
}

function packBranchesToHex(respBranches, dualChBranches) {
  // Bit layout: 3 bits for respBranches[0] (deg <= 5), 2 bits for each remaining respBranch,
  // 2 bits for each dualChBranch -> ZERO field elements!
  const bits = [];
  const pushBits = (val, width) => {
    for (let i = width - 1; i >= 0; i--) bits.push((val >> i) & 1);
  };
  pushBits(respBranches[0], 3);
  for (let i = 1; i < respBranches.length; i++) pushBits(respBranches[i], 2);
  for (let i = 0; i < dualChBranches.length; i++) pushBits(dualChBranches[i], 2);

  const bitLen = bits.length;
  const byteLen = Math.ceil(bitLen / 8);
  const bytes = new Uint8Array(byteLen);
  for (let i = 0; i < bitLen; i++) {
    if (bits[i]) bytes[i >> 3] |= 1 << (7 - (i & 7));
  }
  const hex = Array.from(bytes).map(b => b.toString(16).padStart(2, '0')).join('');
  return { hex, bitLen, byteLen };
}

function unpackBranchesFromHex(hex, lResp, lCh) {
  const expectedBits = 3 + 2 * (lResp - 1) + 2 * lCh;
  const expectedBytes = Math.ceil(expectedBits / 8);
  if (!/^[0-9a-fA-F]+$/.test(hex) || hex.length !== expectedBytes * 2) return null;
  const bytes = new Uint8Array(expectedBytes);
  for (let i = 0; i < expectedBytes; i++) {
    bytes[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  }
  let pos = 0;
  const readBits = (width) => {
    let val = 0;
    for (let i = 0; i < width; i++) {
      const bit = (bytes[pos >> 3] >> (7 - (pos & 7))) & 1;
      val = (val << 1) | bit;
      pos++;
    }
    return val;
  };
  const respBranches = [readBits(3)];
  for (let i = 1; i < lResp; i++) respBranches.push(readBits(2));
  const dualChBranches = [];
  for (let i = 0; i < lCh; i++) dualChBranches.push(readBits(2));
  return { respBranches, dualChBranches, bitLen: expectedBits, byteLen: expectedBytes };
}

async function computeChallengeWalk(g, pkId, comId, msg) {
  const pkV = g.vertices[pkId];
  const comV = g.vertices[comId];
  const preimage = `HumbertSign-v1|p=${g.p}|pk=${pkV.a},${pkV.b}|com=${comV.a},${comV.b}|msg=${msg}`;
  const hash = await sha256Bytes(preimage);
  const path = [comId];
  const branches = [];
  let prev = -1;
  let curr = comId;
  for (let step = 0; step < g.lCh; step++) {
    const cands = nonBackCands(g, curr, prev);
    // Deterministic 2-bit-derived choice from SHA-256 bytes
    const bIdx = hash[step] % cands.length;
    branches.push(bIdx);
    const next = cands[bIdx];
    prev = curr;
    curr = next;
    path.push(curr);
  }
  const hashHex = Array.from(hash).map(b => b.toString(16).padStart(2, '0')).join('');
  return { path, branches, hashHex };
}

export function hsKeyGen(pKey = '59') {
  const g = getHumbertSignGraph(pKey);
  // Ensure pkId != seedId for clean visual demo
  let skPath = randomNonBackWalk(g, g.seedId, g.lSk);
  let tries = 0;
  while (skPath[skPath.length - 1] === g.seedId && tries++ < 10) {
    skPath = randomNonBackWalk(g, g.seedId, g.lSk);
  }
  const pkId = skPath[skPath.length - 1];
  const pkV = g.vertices[pkId];
  return {
    pKey,
    p: g.p,
    seedId: g.seedId,
    pkId,
    pkVertex: pkV,
    skPath,
  };
}

export async function hsSignDualCompressed(keypair, msg) {
  const t0 = performance.now();
  const g = getHumbertSignGraph(keypair.pKey);
  const pkId = keypair.pkId;

  // Retry commitment if rerouting finds 0 paths (rare on small graphs)
  for (let attempt = 0; attempt < 24; attempt++) {
    const comPath = randomNonBackWalk(g, g.seedId, g.lCom);
    const comId = comPath[comPath.length - 1];
    const ch = await computeChallengeWalk(g, pkId, comId, msg);
    const chId = ch.path[ch.path.length - 1];
    const chLastPrev = ch.path[ch.path.length - 2];

    const reroute = uniformZkReroute(g, pkId, chId, chLastPrev, g.lResp);
    if (!reroute) continue;

    const respPath = reroute.path;
    // Encode response path X_pk -> X_ch
    const respBranches = [];
    let prev = -1;
    let curr = pkId;
    for (let i = 1; i < respPath.length; i++) {
      const cands = nonBackCands(g, curr, prev);
      const bIdx = cands.indexOf(respPath[i]);
      if (bIdx < 0) throw new Error('Internal resp encoding error');
      respBranches.push(bIdx);
      prev = curr;
      curr = respPath[i];
    }

    // Encode dual challenge path X_ch -> X_com (non-backtracking from respPath[L_resp - 1]!)
    const dualChBranches = [];
    let dPrev = respPath[respPath.length - 2];
    let dCurr = chId;
    let okDual = true;
    for (let i = ch.path.length - 2; i >= 0; i--) {
      const target = ch.path[i];
      const cands = nonBackCands(g, dCurr, dPrev);
      const bIdx = cands.indexOf(target);
      if (bIdx < 0) { okDual = false; break; }
      dualChBranches.push(bIdx);
      dPrev = dCurr;
      dCurr = target;
    }
    if (!okDual || dCurr !== comId) continue;

    const packed = packBranchesToHex(respBranches, dualChBranches);
    const elapsedMs = (performance.now() - t0).toFixed(2);
    return {
      pKey: keypair.pKey,
      pkId,
      comId,
      chId,
      comVertex: g.vertices[comId],
      chVertex: g.vertices[chId],
      comPath,
      chPath: ch.path,
      respPath,
      respBranches,
      dualChBranches,
      totalZkPaths: reroute.totalPaths.toString(),
      challengeHashHex: ch.hashHex,
      sigHex: packed.hex,
      bitLen: packed.bitLen,
      byteLen: packed.byteLen,
      lResp: g.lResp,
      lCh: g.lCh,
      elapsedMs,
    };
  }
  throw new Error('Failed to sample rerouted commitment');
}

export async function hsVerifyDualCompressed(pKey, pkId, msg, sigHex) {
  const t0 = performance.now();
  const g = getHumbertSignGraph(pKey);
  const unpacked = unpackBranchesFromHex(sigHex.trim(), g.lResp, g.lCh);
  if (!unpacked) {
    return {
      valid: false,
      reason: 'Invalid dual-compressed signature hex length',
      elapsedMs: (performance.now() - t0).toFixed(2),
    };
  }
  const { respBranches, dualChBranches } = unpacked;

  // Step 1: Replay X_pk --(respBranches)--> X_ch
  let prev = -1;
  let curr = pkId;
  const respPath = [curr];
  for (let step = 0; step < respBranches.length; step++) {
    const cands = nonBackCands(g, curr, prev);
    const bIdx = respBranches[step];
    if (bIdx >= cands.length) {
      return {
        valid: false,
        reason: `Out-of-range response branch ${bIdx} >= ${cands.length} at step ${step}`,
        respPath,
        elapsedMs: (performance.now() - t0).toFixed(2),
      };
    }
    const next = cands[bIdx];
    prev = curr;
    curr = next;
    respPath.push(curr);
  }
  const chId = curr;
  const respLastPrev = prev;

  // Step 2: Replay X_ch --(dualChBranches, non-backtracking from respLastPrev)--> X_com
  const dualPath = [chId];
  prev = respLastPrev;
  curr = chId;
  for (let step = 0; step < dualChBranches.length; step++) {
    const cands = nonBackCands(g, curr, prev);
    const bIdx = dualChBranches[step];
    if (bIdx >= cands.length) {
      return {
        valid: false,
        reason: `Out-of-range dual-challenge branch ${bIdx} >= ${cands.length} at step ${step}`,
        respPath,
        dualPath,
        elapsedMs: (performance.now() - t0).toFixed(2),
      };
    }
    const next = cands[bIdx];
    prev = curr;
    curr = next;
    dualPath.push(curr);
  }
  const recoveredComId = curr;
  const expectedForwardChPath = dualPath.slice().reverse();

  // Step 3: Recompute SHA-256 Fiat-Shamir challenge from recovered X_com & msg
  const ch = await computeChallengeWalk(g, pkId, recoveredComId, msg);

  // Step 4: Check exact step-by-step match of forward challenge walk against reversed dual walk
  let mismatchStep = -1;
  for (let i = 0; i < expectedForwardChPath.length; i++) {
    if (ch.path[i] !== expectedForwardChPath[i]) {
      mismatchStep = i;
      break;
    }
  }
  const valid = mismatchStep === -1 && ch.path[ch.path.length - 1] === chId;
  return {
    valid,
    reason: valid
      ? `EXACT MATCH: recovered X_com = v${recoveredComId} (${g.vertices[recoveredComId].a}, ${g.vertices[recoveredComId].b}) & SHA-256 forward walk === reverse(dual_ch)! (0 field elements in sig)`
      : `MISMATCH at challenge step ${mismatchStep}: recovered X_com = v${recoveredComId} gave forward v${ch.path[mismatchStep]} != expected v${expectedForwardChPath[mismatchStep]}`,
    recoveredComId,
    recoveredComVertex: g.vertices[recoveredComId],
    chId,
    chVertex: g.vertices[chId],
    respPath,
    dualPath,
    recomputedChPath: ch.path,
    challengeHashHex: ch.hashHex,
    elapsedMs: (performance.now() - t0).toFixed(2),
  };
}

export function hsTamperOneBit(sigHex) {
  const s = sigHex.trim();
  if (!s || s.length < 2) return s;
  // Flip LSB of the last non-padding payload byte (inside dual_ch_branches) so X_com always shifts!
  const byteIdx = Math.max(0, Math.floor(s.length / 2) - 2);
  const val = parseInt(s.slice(byteIdx * 2, byteIdx * 2 + 2), 16);
  const flipped = (val ^ 0x01).toString(16).padStart(2, '0');
  return s.slice(0, byteIdx * 2) + flipped + s.slice(byteIdx * 2 + 2);
}

// ============================================================================
// 2. EXACT 20-POLYNOMIAL H_5 KUMMER PUSHFORWARD Phi_t : K_{a,b} -> K_{a',b'}
//    Cost: 3S + 39M + 0I per point (exact match with phi_push.rs & Lean 4!)
// ============================================================================
function fpMod(x, p) {
  const r = x % p;
  return r >= 0 ? r : r + p;
}
function fpAdd(a, b, p) { const s = a + b; return s >= p ? s - p : s; }
function fpSub(a, b, p) { const d = a - b; return d < 0 ? d + p : d; }
function fpMul(a, b, p) { return (a * b) % p; }
function fpScale(a, c, p) { return fpMod(a * c, p); }
function fpPow(base, exp, p) {
  let r = 1, b = fpMod(base, p), e = exp;
  while (e > 0) {
    if (e & 1) r = (r * b) % p;
    e >>= 1;
    if (e > 0) b = (b * b) % p;
  }
  return r;
}
function fpInv(a, p) {
  return fpPow(a, p - 2, p);
}
function fpSqrt(a, p) {
  a = fpMod(a, p);
  if (a === 0) return 0;
  if (fpPow(a, (p - 1) >> 1, p) !== 1) return null;
  if (p % 4 === 3) return fpPow(a, (p + 1) >> 2, p);
  // Tonelli-Shanks for small primes (p = 101)
  let q = p - 1, s = 0;
  while ((q & 1) === 0) { q >>= 1; s++; }
  let z = 2;
  while (fpPow(z, (p - 1) >> 1, p) !== p - 1) z++;
  let m = s, c = fpPow(z, q, p), t = fpPow(a, q, p), r = fpPow(a, (q + 1) >> 1, p);
  while (t !== 1) {
    let i = 1, tt = (t * t) % p;
    while (tt !== 1) { tt = (tt * tt) % p; i++; }
    const b = fpPow(c, 1 << (m - i - 1), p);
    m = i; c = (b * b) % p; t = (t * c) % p; r = (r * b) % p;
  }
  return r;
}

export function evalCurveFFp(p, a, b, z) {
  const f0 = fpMod(5 * a * a - 4 * b, p);
  return fpMod((((((z - 4) * z) % p * z + 10 * a) % p * z) % p * z - 4 * b) % p * z + f0, p);
}

function evalCurveFDerivFp(p, a, b, z) {
  return fpMod(((((6 * z - 20) * z) % p * z + 30 * a) % p * z) % p * z - 4 * b, p);
}

export function evalR5Fp(p, a, b, t) {
  const a2 = fpMul(a, a, p), ab = fpMul(a, b, p), b2 = fpMul(b, b, p);
  const c0 = fpMod(-128 * (10 * a2 - 5 * ab + 4 * b2 - 8 * b), p);
  const c1 = fpMod(-80 * (11 * a2 + 4 * ab - 12 * b), p);
  const c2 = fpMod(-160 * (2 * a2 - b), p);
  const c3 = fpMod(-40 * a, p);
  const t2 = fpMul(t, t, p);
  return fpMod((((t2 + c3) % p * t + c2) % p * t + c1) % p * t + c0, p);
}

// Exact 20-polynomial PhiStep::from_step translated verbatim from rust_h5_push/src/phi_push.rs
export function phiStepFromFp(p, a, b, t) {
  const m = (x) => fpMod(x, p);
  const add = (x, y) => fpAdd(x, y, p);
  const mul = (x, y) => fpMul(x, y, p);
  const sc = (x, c) => fpScale(x, c, p);
  const horner4 = (k4, k3, k2, k1, k0) =>
    add(mul(add(mul(add(mul(add(mul(k4, t), k3), t), k2), t), k1), t), k0);

  const a2 = mul(a, a), ab = mul(a, b), b2 = mul(b, b);
  const a3 = mul(a2, a), a2b = mul(a2, b), ab2 = mul(a, b2), b3 = mul(b2, b);
  const a4 = mul(a2, a2), a3b = mul(a3, b), a2b2 = mul(a2, b2), ab3 = mul(a, b3);
  const a5 = mul(a4, a), a4b = mul(a4, b), a3b2 = mul(a3, b2);

  const h1 = horner4(
    m(-60 * a2 + 96 * ab + 64 * b),
    m(120 * a2 - 352 * ab + 128 * b2 - 96 * b),
    m(1200 * a3 - 2880 * a2b - 896 * ab - 1024 * b2),
    m(2400 * a4 - 17280 * a3b + 960 * a3 - 11520 * a2b + 5120 * ab2 - 768 * ab + 12288 * b2),
    m(38400 * a4 - 26880 * a3b - 27648 * a2b2 - 82432 * a2b + 34816 * ab2 + 16384 * b3 + 40960 * b2)
  );
  const h3 = horner4(
    m(90 * a2 - 80 * a - 160 * b),
    m(620 * a2 - 640 * ab + 320 * b),
    m(-3600 * a3 + 1960 * a2 + 8480 * ab - 640 * b2 - 800 * b),
    m(-28800 * a4 + 29200 * a3 + 68480 * a2b - 3200 * a2 - 34560 * ab - 20480 * b2 + 2560 * b),
    m(-115200 * a4 + 46080 * a3b + 62720 * a3 + 179840 * a2b - 20480 * ab2 - 51200 * ab - 92160 * b2)
  );
  const h5 = horner4(
    m(54 * a + 16),
    m(-268 * a + 128 * b),
    m(-3000 * a2 + 672 * ab + 64 * a - 256 * b),
    m(-17280 * a3 + 240 * a2 + 6848 * ab + 768 * b2 + 3264 * b),
    m(-27648 * a2b - 17152 * a2 + 10624 * ab + 16384 * b2 + 13312 * b)
  );
  const h6 = horner4(
    m(9 - 9 * a),
    m(8 * a + 8 * b - 16),
    m(360 * a2 - 216 * a - 144 * b),
    m(2880 * a3 - 800 * a2 - 3680 * ab - 128 * a + 1728 * b),
    m(11520 * a3 - 4608 * a2b - 6912 * a2 - 4864 * ab - 256 * b2 + 5120 * b)
  );
  const nb4 = m(-4 * a - b);
  const nb = horner4(
    nb4,
    m(-2 * nb4),
    m(80 * a2 + 104 * ab - 4 * b),
    m(1140 * a3 + 432 * a2b - 132 * a2 - 888 * ab - 128 * b2 + 16 * b),
    m(960 * a3 + 1920 * a2b + 320 * a2 - 1024 * ab - 1600 * b2 - 256 * b)
  );

  if (h5 === 0 || h6 === 0) return null;
  const inv5h5 = fpInv(sc(h5, 5), p);
  const invH5 = sc(inv5h5, 5);
  const r = mul(h6, invH5);
  const r2 = mul(r, r);
  const r4 = mul(r2, r2);
  const aPrime = sc(mul(mul(h3, r2), inv5h5), -32);
  const bPrime = sc(mul(mul(h1, r4), invH5), 256);
  const tBack = sc(mul(mul(r, invH5), nb), 256);

  // 20 distinct polynomials c[0..19]
  const c00 = horner4(
    m(-42 * a2 - 8 * b),
    m(84 * a2 + 16 * b),
    m(840 * a3 + 672 * a2b + 160 * ab + 128 * b2),
    m(13440 * a4 - 1680 * a3 - 8704 * a2b + 2560 * ab2 + 320 * ab - 1536 * b2),
    m(7680 * a4 + 15360 * a3b + 3840 * a3 - 3712 * a2b - 14848 * ab2 + 2048 * b3 - 3072 * ab - 4096 * b2)
  );
  const c01 = horner4(
    m(54 * a2 - 12 * a - 32 * b),
    m(12 * a2 - 96 * ab + 64 * b),
    m(-2160 * a3 + 456 * a2 + 1632 * ab - 128 * b2 - 160 * b),
    m(-17280 * a4 + 6800 * a3 + 19968 * a2b - 640 * a2 - 6144 * ab - 4096 * b2 + 512 * b),
    m(-34560 * a4 + 7680 * a3 + 47744 * a2b + 3072 * ab2 - 6144 * ab - 18432 * b2)
  );
  const c02 = horner4(
    m(-24 * a - 16 * b),
    m(48 * a + 32 * b),
    m(480 * a2 + 1024 * ab - 64 * b),
    m(8800 * a3 + 4224 * a2b - 1184 * a2 - 5888 * ab - 2560 * b2 + 128 * b),
    m(2560 * a3 + 24320 * a2b - 3072 * ab2 + 2560 * a2 - 4352 * ab - 17408 * b2 - 2048 * b)
  );
  const c03 = horner4(
    m(9 * a + 1),
    m(-28 * a + 8 * b),
    m(-360 * a2 + 16 * a - 16 * b),
    m(-2880 * a3 + 240 * a2 + 1568 * ab + 192 * b),
    m(-2880 * a3 - 2304 * a2b - 1216 * a2 + 2944 * ab + 1792 * b2 + 1024 * b)
  );
  const c04 = horner4(
    m(-4 * a + 4 * b),
    m(8 * a - 8 * b),
    m(80 * a2 - 96 * ab + 16 * b),
    m(160 * a3 - 384 * a2b + 64 * a2 - 608 * ab + 768 * b2),
    m(2560 * a3 - 4480 * a2b + 1536 * ab2 - 1920 * ab + 2304 * b2)
  );
  const c05 = horner4(
    m(6 * a + 4),
    m(-52 * a + 32 * b),
    m(-520 * a2 + 224 * ab - 64 * b),
    m(-1920 * a3 - 240 * a2 + 192 * ab + 256 * b2 + 832 * b),
    m(3840 * a3 - 6144 * a2b - 4096 * a2 - 384 * ab + 3072 * b2 + 3072 * b)
  );
  const c06 = horner4(
    m(10),
    m(-20 * a + 16 * b - 16),
    m(-200 * a - 160 * b),
    m(-560 * a2 - 2112 * ab - 128 * a + 1920 * b),
    m(8640 * a3 - 6912 * a2b - 8128 * a2 - 1920 * ab + 1536 * b2 + 6144 * b)
  );
  const c07 = horner4(
    m(20 * a2 - 20 * ab - 20 * b),
    m(-40 * a2 + 80 * ab - 32 * b2 + 32 * b),
    m(-400 * a3 + 480 * a2b + 320 * ab + 320 * b2),
    m(-800 * a4 + 1920 * a3b - 320 * a3 + 4160 * a2b + 384 * ab2 + 256 * ab - 3840 * b2),
    m(-12800 * a4 + 5120 * a3b + 6144 * a2b2 + 25856 * a2b - 7680 * ab2 - 3072 * b3 - 12288 * b2)
  );
  const c08 = horner4(
    m(-36 * a2 + 6 * a),
    m(12 * a2 + 48 * ab),
    m(1440 * a3 - 264 * a2 - 256 * ab + 128 * b2 + 32 * b),
    m(11520 * a4 - 5360 * a3 - 5312 * a2b + 640 * a2 + 3712 * ab - 2048 * b2 - 512 * b),
    m(-5760 * a4 + 23040 * a3b + 1920 * a3 + 1664 * a2b - 17920 * ab2 - 1024 * ab)
  );
  const c09 = horner4(
    m(18 * a2 + 4 * a + 8 * b),
    m(-76 * a2 + 32 * ab - 16 * b),
    m(-720 * a3 - 8 * a2 - 384 * ab + 32 * b),
    m(-5760 * a4 + 240 * a3 + 256 * a2b + 1088 * ab + 1536 * b2),
    m(2880 * a4 - 11520 * a3b - 5440 * a3 - 4992 * a2b + 8192 * ab2 + 4352 * ab + 4608 * b2)
  );
  const c10 = horner4(
    m(-40 * a),
    m(80 * a),
    m(800 * a2 + 640 * ab),
    m(9440 * a3 + 2688 * a2b - 928 * a2 - 8320 * ab + 512 * b2 + 128 * b),
    m(12800 * a3 + 6400 * a2b + 3072 * ab2 + 2560 * a2 - 12032 * ab - 8192 * b2 - 2048 * b)
  );
  const c11 = horner4(
    m(10 * a2 + 28 * ab - 8 * b),
    m(-100 * a3 + 80 * a2b + 24 * ab - 64 * b2),
    m(-200 * a3 - 720 * a2b - 448 * ab2 + 160 * ab + 128 * b2),
    m(-1200 * a4 - 10560 * a3b + 4000 * a2b + 7296 * ab2 - 512 * b3 - 1664 * b2),
    m(43200 * a5 - 34560 * a4b - 15040 * a4 - 62080 * a3b + 35328 * a2b2 + 19712 * a2b + 23808 * ab2 - 6144 * b3 - 6144 * b2)
  );
  const c12 = horner4(
    m(-66 * a2 + 56 * b),
    m(132 * a2 - 112 * b),
    m(2920 * a3 - 224 * a2b - 320 * a2 - 2400 * ab + 128 * b2 + 256 * b),
    m(21120 * a4 - 2640 * a3 - 32512 * a2b + 1536 * ab2 + 2624 * ab + 10752 * b2),
    m(61440 * a4 - 15360 * a3b - 3840 * a3 - 89216 * a2b + 9728 * ab2 + 2048 * b3 + 3072 * ab + 32768 * b2)
  );
  const c13 = horner4(
    m(6 * a2 - 16 * b),
    m(-12 * a2 + 32 * b),
    m(-520 * a3 + 224 * a2b + 80 * a2 + 640 * ab - 64 * b),
    m(-1920 * a4 + 240 * a3 + 5952 * a2b + 256 * ab2 - 576 * ab - 3072 * b2),
    m(-13440 * a4 + 7680 * a3b + 1920 * a3 + 21376 * a2b - 6144 * ab2 - 1536 * ab - 9216 * b2)
  );
  const c14 = horner4(
    m(-800 * a3 + 104 * a2b + 792 * ab + 64 * b2),
    m(1600 * a3 - 1728 * a2b + 1216 * ab2 - 1280 * ab - 128 * b2),
    m(16000 * a4 + 8640 * a3b - 15424 * a2b - 17792 * ab2 + 2048 * b3 + 768 * b2),
    m(94400 * a5 + 96000 * a4b + 320 * a4 - 236800 * a3b - 133376 * a2b2 - 1536 * a2b + 149504 * ab2 + 16384 * b3 + 1024 * b2),
    m(128000 * a5 + 202240 * a4b + 30720 * a3b2 + 76800 * a4 - 345600 * a3b - 382976 * a2b2 - 71680 * ab3 - 122880 * a2b + 192512 * ab2 + 233472 * b3 + 49152 * b2)
  );
  const c15 = horner4(
    m(-480 * a3 + 80 * a2 + 672 * ab - 128 * b2 - 64 * b),
    m(160 * a3 + 640 * a2b - 704 * ab - 256 * b2),
    m(27200 * a4 - 6400 * a3b - 5120 * a3 - 28800 * a2b + 5632 * ab2 + 4096 * ab + 512 * b2),
    m(153600 * a5 - 28800 * a4 - 275840 * a3b + 5632 * a2b2 + 41088 * a2b + 116224 * ab2 - 10240 * b3 - 8704 * b2),
    m(384000 * a5 - 61440 * a4b - 66560 * a4 - 691200 * a3b + 84992 * a2b2 - 12288 * ab3 + 83968 * a2b + 322560 * ab2 - 24576 * b3 - 24576 * b2)
  );
  const c16 = horner4(
    m(-1080 * a3 + 452 * a2 + 1088 * ab - 240 * b),
    m(2440 * a3 - 224 * a2b - 960 * a2 - 3616 * ab + 1152 * b2 + 768 * b),
    m(43200 * a4 - 13360 * a3 - 50752 * a2b + 9152 * ab + 3840 * b2),
    m(345600 * a5 - 193440 * a4 - 551040 * a3b + 19200 * a3 + 235904 * a2b + 193536 * ab2 - 6144 * b3 - 15360 * ab - 47616 * b2),
    m(691200 * a5 - 289280 * a4 - 1153280 * a3b - 132096 * a2b2 + 380928 * a2b + 549888 * ab2 + 61440 * b3 - 122880 * b2)
  );
  const c17 = horner4(
    m(-128 * a2 - 96 * ab + 144 * b),
    m(-320 * a3 + 256 * a2b + 320 * a2 + 32 * ab + 128 * b2 - 256 * b),
    m(2560 * a3 + 3648 * a2b + 1792 * ab2 - 2816 * ab - 2304 * b2),
    m(2560 * a4 + 61440 * a3b + 2560 * a3 - 35456 * a2b - 52224 * ab2 + 2048 * b3 - 2048 * ab + 28160 * b2),
    m(-172800 * a5 + 138240 * a4b + 116480 * a4 + 230400 * a3b - 135168 * a2b2 - 199680 * a2b - 70656 * ab2 + 12288 * b3 + 86016 * b2)
  );
  const c18 = horner4(
    m(-88 * a2 - 176 * ab + 304 * b),
    m(176 * a2 + 192 * ab + 128 * b2 - 576 * b),
    m(14560 * a3 - 1792 * a2b - 2560 * a2 - 17024 * ab + 3328 * b2 + 2048 * b),
    m(60160 * a4 + 30720 * a3b - 9920 * a3 - 120576 * a2b - 34304 * ab2 + 12032 * ab + 58368 * b2),
    m(133120 * a4 + 66560 * a3b - 12288 * a2b2 - 15360 * a3 - 309760 * a2b - 36864 * ab2 - 12288 * b3 + 12288 * ab + 172032 * b2)
  );
  const c19 = horner4(
    m(-300 * a2 + 152 * a + 208 * b),
    m(-920 * a2 + 1216 * ab - 416 * b),
    m(3920 * a3 + 6464 * a2b - 2624 * a2 - 10432 * ab - 256 * b2 + 768 * b),
    m(96000 * a4 - 81440 * a3 - 120320 * a2b + 10240 * ab2 + 10240 * a2 + 81024 * ab + 7168 * b2 - 8192 * b),
    m(153600 * a4 + 30720 * a3b - 89600 * a3 - 216320 * a2b - 87040 * ab2 + 12288 * b3 + 69632 * ab + 122880 * b2)
  );

  const s1 = sc(r, -4);
  const s2 = sc(r2, 16);
  const s3 = sc(mul(mul(mul(r, r2), c03), invH5), -256);

  return {
    aPrime,
    bPrime,
    tBack,
    c: [c00, c01, c02, c03, c04, c05, c06, c07, c08, c09, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19],
    s1,
    s2,
    s3,
  };
}

// Exact 3S + 39M + 0I Kummer point pushforward evaluation!
export function evalPhiCfFp(p, step, k) {
  const [k1, k2, k3, k4] = k;
  const c = step.c;
  const m = (x) => fpMod(x, p);
  // 3S + 3M
  const m11 = (k1 * k1) % p, m22 = (k2 * k2) % p, m33 = (k3 * k3) % p;
  const m12 = (k1 * k2) % p, m13 = (k1 * k3) % p, m23 = (k2 * k3) % p;
  // Shared c[3]*k4 (5M) + L4*k4 (4M)
  const dK4 = (c[3] * k4) % p;
  const k1t4 = (dK4 * k1) % p, k2t4 = (dK4 * k2) % p, k3t4 = (dK4 * k3) % p, k4t4 = (dK4 * k4) % p;
  const l4k4 = (m(c[0] * k1 + c[1] * k2 + c[10] * k3) * k4) % p;
  // 4 quadratic forms (24M)
  const raw1 = m(c[0] * m11 + c[1] * m12 + c[2] * m13 + c[4] * m22 + c[5] * m23 + c[6] * m33 + k1t4);
  const raw2 = m(c[7] * m11 + c[0] * m12 + c[8] * m13 + c[9] * m22 + c[10] * m23 - c[5] * m33 + k2t4);
  const raw3 = m(c[11] * m11 - c[7] * m12 + c[12] * m13 + c[13] * m22 + c[1] * m23 + c[10] * m33 + k3t4);
  const raw4 = m(c[14] * m11 + c[15] * m12 + c[16] * m13 + c[17] * m22 + c[18] * m23 + c[19] * m33 + l4k4 + k4t4);
  // 3 output rescalings (3M) -> total 3S + 39M + 0I
  return [raw1, (raw2 * step.s1) % p, (raw3 * step.s2) % p, (raw4 * step.s3) % p];
}

export function onKummerCfFp(p, a, b, k) {
  const [k1, k2, k3, k4] = k;
  if (k1 === 0 && k2 === 0 && k3 === 0 && k4 === 0) return false;
  const m = (x) => fpMod(x, p);
  const f6 = 1, f5 = m(-4), f3 = m(10 * a), f1 = m(-4 * b), f0 = m(5 * a * a - 4 * b);
  const k1_2 = m(k1 * k1), k2_2 = m(k2 * k2), k3_2 = m(k3 * k3);
  const k1_3 = m(k1_2 * k1), k2_3 = m(k2_2 * k2), k3_3 = m(k3_2 * k3);
  const k1_4 = m(k1_2 * k1_2), k2_4 = m(k2_2 * k2_2), k3_4 = m(k3_2 * k3_2);

  const K2 = m(k2_2 - 4 * k1 * k3);
  const K1 = m(-2 * (2 * f0 * k1_3 + f1 * k1_2 * k2 + f3 * k1 * k2 * k3 + f5 * k2 * k3_2 + 2 * f6 * k3_3));
  const K0 = m(
    f1 * f1 * k1_4
    - 4 * f0 * f3 * k1_3 * k2
    - 2 * f1 * f3 * k1_3 * k3
    + 4 * f0 * f5 * k1_2 * k2 * k3
    + m(f3 * f3 + 2 * f1 * f5 - 4 * f0 * f6) * k1_2 * k3_2
    - 4 * f0 * f5 * k1 * k2_3
    + m(8 * f0 * f6 - 4 * f1 * f5) * k1 * k2_2 * k3
    + 4 * f1 * f6 * k1 * k2 * k3_2
    - 2 * f3 * f5 * k1 * k3_3
    - 4 * f0 * f6 * k2_4
    - 4 * f1 * f6 * k2_3 * k3
    - 4 * f3 * f6 * k2 * k3_3
    + f5 * f5 * k3_4
  );
  return m(K2 * k4 * k4 + K1 * k4 + K0) === 0;
}

export function projEqFp(p, u, v) {
  if (u.every(x => x === 0) || v.every(x => x === 0)) return false;
  for (let i = 0; i < 4; i++) {
    for (let j = i + 1; j < 4; j++) {
      if ((u[i] * v[j] - u[j] * v[i]) % p !== 0) return false;
    }
  }
  return true;
}

export function isOriginFp(k) {
  return k[0] === 0 && k[1] === 0 && k[2] === 0 && k[3] !== 0;
}

export function normProjFp(p, k) {
  for (let i = 0; i < 4; i++) {
    if (k[i] !== 0) {
      const inv = fpInv(k[i], p);
      return k.map(x => (x * inv) % p);
    }
  }
  return k.slice();
}

export function phiRmCfFp(p, a, b, phi, k) {
  const [k1, k2, k3, k4] = k;
  const m = (x) => fpMod(x, p);
  const a2 = m(a * a), ab = m(a * b);
  const phip1 = m(phi + 1), phim1 = m(phi - 1), phip2 = m(phi + 2), phip3 = m(phi + 3), phim2 = m(phi - 2);
  const twoPhip1 = m(2 * phi + 1), threePhiM1 = m(3 * phi - 1), sevenPhiP6 = m(7 * phi + 6), threePhiP4 = m(3 * phi + 4);

  const c_10a = m(10 * a), c_m4b = m(-4 * b);
  const c_01_13 = m(-4 * a * phip3), c_01_22 = m(2 * a * threePhiM1), c_01_33 = m(-4 * phip2);
  const c_4phip1 = m(4 * phip1), c_02_11 = m(-4 * b * phip1), c_02_c = m(-2 * a * phim2);
  const c_03_11 = m(8 * ab * twoPhip1);
  const c_03_13 = m(8 * (5 * a2 * phip1 + 2 * b * phi));
  const c_03_22 = m(-8 * (5 * a2 * phi - 2 * b));
  const c_16b = m(16 * b), c_03_24 = m(-10 * a * phim1), c_03_33 = m(8 * a * sevenPhiP6);
  const c_03_b22 = m(-8 * a * threePhiP4), c_03_b23 = m(-16 * a * twoPhip1);

  const s1 = m(k1 * k1), s2 = m(k2 * k2), s3 = m(k3 * k3), s4 = m(k4 * k4);
  const p13 = m(k1 * k3), p23 = m(k2 * k3), p24 = m(k2 * k4), p34 = m(k3 * k4);
  const t4pp1s3 = m(c_4phip1 * s3), tphim1p24 = m(phim1 * p24), t4pp1p34 = m(c_4phip1 * p34), tphip24 = m(tphim1p24 + p24);

  const m00 = m(s1 * (k4 + c_10a * k2) + 4 * k2 * (p13 - s2 - p23));
  const in01 = m(c_m4b * s1 + c_01_13 * p13 + c_01_22 * s2 + tphim1p24 + c_01_33 * s3);
  const m01 = m(k1 * in01 + c_4phip1 * p23 * (k2 + k3));
  const in02 = m(c_02_11 * s1 + c_02_c * (p13 + s2) - tphip24 - t4pp1s3);
  const m02 = m(k2 * in02 + phip2 * k1 * p34);
  const in03a = m(c_03_11 * s1 + c_03_13 * p13 + c_03_22 * s2 + c_16b * p23 + c_03_24 * p24 + c_03_33 * s3 - phim1 * s4);
  const in03b = m(c_03_b22 * s2 + c_03_b23 * p23 - 4 * p24 + 4 * t4pp1s3 - t4pp1p34);
  const m03 = m(k1 * in03a + k3 * in03b);
  return [m00, m01, m02, m03];
}

function cfFromCurvePtsFp(p, a, b, p1, p2) {
  const [x1, y1] = p1, [x2, y2] = p2;
  const m = (x) => fpMod(x, p);
  const k1 = 1, k2 = m(x1 + x2), k3 = m(x1 * x2);
  const f0 = m(5 * a * a - 4 * b), f1 = m(-4 * b), f3 = m(10 * a), f5 = m(-4);
  const F0 = m(2 * f0 + f1 * k2 + f3 * k2 * k3 + f5 * k2 * k3 * k3 + 2 * k3 * k3 * k3);
  const diff = m(x1 - x2);
  if (diff === 0) return null;
  const k4 = m((F0 - 2 * y1 * y2) * fpInv(m(diff * diff), p));
  return [k1, k2, k3, k4];
}

// Exact Hermite cubic Jacobian doubling [2](P1 + P2) -> Cassels-Flynn Kummer coordinates
function jacDoubleCfFp(p, a, b, p1, p2) {
  const [x1, y1] = p1, [x2, y2] = p2;
  const m = (x) => fpMod(x, p);
  const h = m(x2 - x1);
  if (h === 0 || y1 === 0 || y2 === 0) return null;
  const d1 = m(evalCurveFDerivFp(p, a, b, x1) * fpInv(m(2 * y1), p));
  const d2 = m(evalCurveFDerivFp(p, a, b, x2) * fpInv(m(2 * y2), p));
  const h2 = m(h * h), h3 = m(h2 * h);
  const R1 = m(y2 - y1 - d1 * h), R2 = m(d2 - d1);
  const A = m((3 * R1 - R2 * h) * fpInv(h2, p));
  const B = m((R2 * h - 2 * R1) * fpInv(h3, p));
  const x1_2 = m(x1 * x1), x1_3 = m(x1_2 * x1);
  const c3 = B, c2 = m(A - 3 * B * x1), c1 = m(d1 - 2 * A * x1 + 3 * B * x1_2), c0 = m(y1 - d1 * x1 + A * x1_2 - B * x1_3);
  const cPoly = [c0, c1, c2, c3];
  const c2Poly = new Array(7).fill(0);
  for (let i = 0; i < 4; i++) {
    for (let j = 0; j < 4; j++) c2Poly[i + j] = m(c2Poly[i + j] + cPoly[i] * cPoly[j]);
  }
  const f0 = m(5 * a * a - 4 * b);
  const FPoly = [f0, m(-4 * b), 0, m(10 * a), 0, m(-4), 1];
  const rem = c2Poly.map((v, i) => m(v - FPoly[i]));
  const s12 = m(x1 + x2), p12 = m(x1 * x2);
  const DPoly = [m(p12 * p12), m(-2 * s12 * p12), m(s12 * s12 + 2 * p12), m(-2 * s12), 1];
  const u2 = rem[6];
  for (let i = 0; i < 5; i++) rem[2 + i] = m(rem[2 + i] - u2 * DPoly[i]);
  const u1 = rem[5];
  for (let i = 0; i < 5; i++) rem[1 + i] = m(rem[1 + i] - u1 * DPoly[i]);
  const u0 = rem[4];
  for (let i = 0; i < 5; i++) rem[i] = m(rem[i] - u0 * DPoly[i]);
  if (u2 === 0) return null;
  const invU2 = fpInv(u2, p);
  const k1 = 1, k2 = m(-u1 * invU2), k3 = m(u0 * invU2);
  const r1 = m(c1 + c2 * k2 + c3 * m(k2 * k2 - k3));
  const r0 = m(c0 - c2 * k3 - c3 * k2 * k3);
  const w1w2 = m(r1 * r1 * k3 + r1 * r0 * k2 + r0 * r0);
  const F0 = m(2 * f0 - 4 * b * k2 + 10 * a * k2 * k3 - 4 * k2 * k3 * k3 + 2 * k3 * k3 * k3);
  const den = m(k2 * k2 - 4 * k3);
  if (den === 0) return null;
  const k4 = m((F0 - 2 * w1w2) * fpInv(den, p));
  return [k1, k2, k3, k4];
}

function allPairings6(arr) {
  const out = [];
  function rec(rem, cur) {
    if (rem.length === 0) { out.push(cur); return; }
    const first = rem[0];
    for (let i = 1; i < rem.length; i++) {
      const rest = rem.slice(1, i).concat(rem.slice(i + 1));
      rec(rest, cur.concat([[first, rem[i]]]));
    }
  }
  rec(arr, []);
  return out;
}

const PUSH_CURVE_PRESETS = {
  '59': { p: 59, a: 1, b: 46, label: 'F_59, X_{1, 46}' },
  '101': { p: 101, a: 1, b: 7, label: 'F_101, X_{1, 7}' },
};
const PUSH_CTX_CACHE = {};

export function getKummerPushContext(presetKey = '101') {
  if (PUSH_CTX_CACHE[presetKey]) return PUSH_CTX_CACHE[presetKey];
  const cfg = PUSH_CURVE_PRESETS[presetKey] || PUSH_CURVE_PRESETS['101'];
  const { p, a, b } = cfg;
  const m = (x) => fpMod(x, p);
  const sq5 = fpSqrt(5, p);
  const phi = m((sq5 - 1) * fpInv(2, p));

  // Find all 6 Weierstrass roots of F(Z) over F_p
  const fRoots = [];
  for (let z = 0; z < p; z++) {
    if (evalCurveFFp(p, a, b, z) === 0) fRoots.push(z);
  }
  // Find all 5 roots of R_5(t; a, b) = 0 over F_p
  const r5Roots = [];
  for (let t = 0; t < p; t++) {
    if (evalR5Fp(p, a, b, t) === 0) r5Roots.push(t);
  }

  // Match each R_5 root t to its exact phi-stable quadratic splitting F = G1*G2*G3 & 4-pt kernel K_t
  const inv4 = fpInv(4, p);
  const pairings = allPairings6(fRoots);
  const rootInfos = r5Roots.map(t => {
    const step = phiStepFromFp(p, a, b, t);
    const stepBack = phiStepFromFp(p, step.aPrime, step.bPrime, step.tBack);
    let kernelPts = [{ name: 'O', k: [0, 0, 0, 1], roots: null }];
    for (const pr of pairings) {
      const tCand = m(pr[0][0] * pr[0][1] + pr[1][0] * pr[1][1] + pr[2][0] * pr[2][1]);
      if (tCand !== t) continue;
      const u = pr.map(([r1, r2]) => m(-(r1 + r2)));
      const v = pr.map(([r1, r2]) => m(r1 * r2));
      const sCand = m(-(u[0] * u[1] * u[2]));
      const wCand = m(v[0] * v[1] + v[1] * v[2] + v[2] * v[0]);
      if (wCand === m(sCand + t * t * inv4)) {
        // Exact Cassels-Flynn coordinates of T_1, T_2, T_3: (1 : -u_i : v_i : w_i)
        const ks = [0, 1, 2].map(i => {
          const j = (i + 1) % 3, l = (i + 2) % 3;
          const wi = m(-(u[j] * u[l] * v[i] + v[i] * v[i] + v[i] * v[j] + v[i] * v[l] + v[j] * v[l]));
          return {
            name: `T_${i + 1}`,
            k: [1, m(-u[i]), v[i], wi],
            roots: pr[i],
          };
        });
        kernelPts = ks.concat(kernelPts);
        break;
      }
    }
    return { t, step, stepBack, kernelPts };
  });

  // Collect affine curve points (x, y) with y != 0 to generate valid Kummer points P = P1 + P2
  const curvePts = [];
  for (let x = 0; x < p; x++) {
    const rhs = evalCurveFFp(p, a, b, x);
    if (rhs === 0) continue;
    const y = fpSqrt(rhs, p);
    if (y !== null && y !== 0) {
      curvePts.push([x, y]);
      curvePts.push([x, p - y]);
    }
  }

  const ctx = { presetKey, p, a, b, phi, fRoots, rootInfos, curvePts };
  PUSH_CTX_CACHE[presetKey] = ctx;
  return ctx;
}

export function pushRandomKummerPoint(ctx, rootIdx) {
  const { p, a, b, phi, rootInfos, curvePts } = ctx;
  const info = rootInfos[rootIdx % rootInfos.length];
  const { t, step, stepBack } = info;
  const { aPrime, bPrime, tBack } = step;

  for (let tries = 0; tries < 200; tries++) {
    const i1 = Math.floor(Math.random() * curvePts.length);
    const i2 = Math.floor(Math.random() * curvePts.length);
    const p1 = curvePts[i1], p2 = curvePts[i2];
    if (p1[0] === p2[0]) continue;
    const k = cfFromCurvePtsFp(p, a, b, p1, p2);
    if (!k || !onKummerCfFp(p, a, b, k)) continue;
    const dblK = jacDoubleCfFp(p, a, b, p1, p2);
    if (!dblK) continue;

    // Avoid Row-0 basepoints of phi_cf so RM commutation is well-defined on Row 0
    const phiP = phiRmCfFp(p, a, b, phi, k);
    if (phiP.every(x => x === 0)) continue;
    const imgP = evalPhiCfFp(p, step, k);
    if (imgP.every(x => x === 0) || isOriginFp(imgP)) continue;
    const rhsRm = phiRmCfFp(p, aPrime, bPrime, phi, imgP);
    if (rhsRm.every(x => x === 0)) continue;
    const lhsRm = evalPhiCfFp(p, step, phiP);
    if (lhsRm.every(x => x === 0)) continue;

    const dualImg = evalPhiCfFp(p, stepBack, imgP);
    if (dualImg.every(x => x === 0)) continue;

    const checkOnCodomain = onKummerCfFp(p, aPrime, bPrime, imgP);
    const checkDual = projEqFp(p, dualImg, dblK);
    const checkRm = projEqFp(p, lhsRm, rhsRm);

    return {
      isKernel: false,
      label: `P = (${p1[0]},${p1[1]}) + (${p2[0]},${p2[1]})`,
      p, a, b, t, aPrime, bPrime, tBack, phi,
      k: normProjFp(p, k),
      imgP: normProjFp(p, imgP),
      dualImg: normProjFp(p, dualImg),
      dblK: normProjFp(p, dblK),
      lhsRm: normProjFp(p, lhsRm),
      rhsRm: normProjFp(p, rhsRm),
      checkOnCodomain,
      checkDual,
      checkRm,
      checkKernelIsOrigin: isOriginFp(imgP),
    };
  }
  throw new Error('Could not sample generic Kummer point');
}

export function pushKernelKummerPoint(ctx, rootIdx, kernelIdx) {
  const { p, a, b, phi, rootInfos } = ctx;
  const info = rootInfos[rootIdx % rootInfos.length];
  const { t, step, stepBack, kernelPts } = info;
  const { aPrime, bPrime, tBack } = step;
  const kp = kernelPts[kernelIdx % kernelPts.length];

  const imgP = evalPhiCfFp(p, step, kp.k);
  const dualImg = evalPhiCfFp(p, stepBack, imgP);
  const phiK = phiRmCfFp(p, a, b, phi, kp.k);
  const lhsRm = phiK.every(x => x === 0) ? [0, 0, 0, 1] : evalPhiCfFp(p, step, phiK);
  const rhsRm = [0, 0, 0, 1]; // phi'(O') = O'

  return {
    isKernel: true,
    label: kp.roots ? `${kp.name} ∈ K_t (Weierstrass pair {${kp.roots[0]}, ${kp.roots[1]}})` : 'O = (0:0:0:1) ∈ K_t',
    p, a, b, t, aPrime, bPrime, tBack, phi,
    k: kp.k,
    imgP: normProjFp(p, imgP),
    dualImg: normProjFp(p, dualImg),
    dblK: [0, 0, 0, 1],
    lhsRm: normProjFp(p, lhsRm),
    rhsRm,
    checkOnCodomain: onKummerCfFp(p, aPrime, bPrime, imgP),
    checkDual: isOriginFp(dualImg),
    checkRm: isOriginFp(lhsRm),
    checkKernelIsOrigin: isOriginFp(imgP),
  };
}

// ============================================================================
// 3. EXACT GENUS-3 F_8-SYMPLECTIC GEOMETRY (9 LINES <-> 36 EVEN THETAS)
//    & PQC FIELD-SIZE SCALING (GENUS 1 vs H_5 vs H_7)
// ============================================================================
function f8Mul(x, y) {
  let res = 0;
  for (let i = 0; i < 3; i++) {
    if ((y >> i) & 1) res ^= x << i;
  }
  for (const bit of [4, 3]) {
    if ((res >> bit) & 1) res ^= 0b1101 << (bit - 3); // alpha^3 + alpha^2 + 1 = 0
  }
  return res;
}

function f8Pow(x, e) {
  let r = 1;
  for (let i = 0; i < e; i++) r = f8Mul(r, x);
  return r;
}

function f8Tr(x) {
  return x ^ f8Pow(x, 2) ^ f8Pow(x, 4);
}

const F8_LABELS = ['0', '1', 'α', 'α+1', 'α²', 'α²+1', 'α²+α', 'α²+α+1'];

let F8_GEOM_CACHE = null;

export function getGenus3F8Geometry() {
  if (F8_GEOM_CACHE) return F8_GEOM_CACHE;

  // 9 projective lines P^1(F_8): L_0 = L_inf = <(1, 0)>, L_{m+1} = <(m, 1)> for m in 0..7
  const lines = [{ id: 0, slope: '∞', label: 'L_∞', gen: [1, 0], genStr: '(1, 0)' }];
  for (let m = 0; m < 8; m++) {
    lines.push({
      id: m + 1,
      slope: F8_LABELS[m],
      label: `L_{${F8_LABELS[m]}}`,
      gen: [m, 1],
      genStr: `(${F8_LABELS[m]}, 1)`,
    });
  }

  // Enumerate all 7 nonzero points (Steiner orbit under phi_7 = alpha) on each line
  lines.forEach(L => {
    const [gx, gy] = L.gen;
    const pts = [];
    for (let s = 1; s < 8; s++) {
      pts.push([f8Mul(s, gx), f8Mul(s, gy)]);
    }
    L.nonzeroPts = pts;
  });

  // Symplectic pairing omega((ux,uy),(vx,vy)) = Tr(ux*vy + uy*vx)
  // Base quadratic form q0(x, y) = Tr(x*y); all 64 theta chars: q_w(v) = q0(v) ^ omega(w, v)
  const evenEdges = [];
  const oddThetas = [];
  for (let wx = 0; wx < 8; wx++) {
    for (let wy = 0; wy < 8; wy++) {
      let zeros = 0;
      for (let vx = 0; vx < 8; vx++) {
        for (let vy = 0; vy < 8; vy++) {
          const qVal = f8Tr(f8Mul(vx, vy) ^ f8Mul(wx, vy) ^ f8Mul(wy, vx));
          if (qVal === 0) zeros++;
        }
      }
      const vanishingLines = [];
      for (const L of lines) {
        const allZero = L.nonzeroPts.every(([vx, vy]) =>
          f8Tr(f8Mul(vx, vy) ^ f8Mul(wx, vy) ^ f8Mul(wy, vx)) === 0
        );
        if (allZero) vanishingLines.push(L.id);
      }
      if (zeros === 36) {
        evenEdges.push({
          u: vanishingLines[0],
          v: vanishingLines[1],
          w: [wx, wy],
          wStr: `(${F8_LABELS[wx]}, ${F8_LABELS[wy]})`,
          isTorusFixed: wx === 0 && wy === 0,
        });
      } else {
        oddThetas.push({ w: [wx, wy], wStr: `(${F8_LABELS[wx]}, ${F8_LABELS[wy]})` });
      }
    }
  }

  F8_GEOM_CACHE = {
    lines,
    evenEdges, // exact 36 = C(9, 2)
    oddCount: oddThetas.length, // exact 28 = 4 * 7
  };
  return F8_GEOM_CACHE;
}

export const PQC_SCALING_PRESETS = [
  { id: 'grover128', label: 'Grover-128 (|V| ~ 2²⁵⁶)', targetLog2V: 256, desc: 'Grover MITM / Grover-CS 128-bit target (|V| ~ 2^256)' },
  { id: 'tani128', label: 'Tani-128 (|V| ~ 2³⁸⁴)', targetLog2V: 384, desc: 'Quantum Tani claw-finding |V|^(1/3) ~ 2^128 (|V| ~ 2^384)' },
  { id: 'sec192', label: '192-bit (|V| ~ 2⁵⁷⁶)', targetLog2V: 576, desc: 'Tani-192 / Grover-288 target (|V| ~ 2^576)' },
  { id: 'sec256', label: '256-bit (|V| ~ 2⁷⁶⁸)', targetLog2V: 768, desc: 'Tani-256 / Grover-384 ultra-conservative target (|V| ~ 2^768)' },
];

export function computePqcScaling(presetIdx) {
  const preset = PQC_SCALING_PRESETS[Math.max(0, Math.min(PQC_SCALING_PRESETS.length - 1, presetIdx))];
  const Vbits = preset.targetLog2V;
  const rows = [
    {
      name: 'Genus 1 (SS Elliptic)',
      genus: 1,
      deg: 3,
      bitsPerStep: 1.0,
      massFormula: 'p / 12',
      massConst: 12,
      ramanujan: '2√2 ≈ 2.828',
      log2p: Vbits + Math.log2(12),
      steps: Vbits / 1.0,
      cls: 'ref',
    },
    {
      name: 'Genus 2 (Humbert H_5)',
      genus: 2,
      deg: 5,
      bitsPerStep: 2.0,
      massFormula: 'p² / 120',
      massConst: 120,
      ramanujan: '4.000',
      log2p: (Vbits + Math.log2(120)) / 2,
      steps: Vbits / 2.0,
      cls: '',
    },
    {
      name: 'Genus 3 (Cubic RM H_7)',
      genus: 3,
      deg: 9,
      bitsPerStep: 3.0,
      massFormula: 'p³ / 84',
      massConst: 84,
      ramanujan: '4√2 ≈ 5.657',
      log2p: (Vbits + Math.log2(84)) / 3,
      steps: Vbits / 3.0,
      cls: 'amber',
    },
  ];
  return { preset, rows };
}
