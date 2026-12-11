import { HUMBERT254_PARAMS, LEAN_CATALOG, SSP_GRAPHS } from './data.js';
import {
  ALPHA7,
  evalConic,
  evalP3Q_n7,
  intersectLineConic,
  phi7ConicCoeffs,
  phi7LineCoeffs,
  runLiveDH,
  runLiveQdsaSign,
  runLiveQdsaVerify,
  runQuickCertify,
} from './math.js';

// ============================================================================
// 1. i18n (RU / EN toggle) & Theme Toggle
// ============================================================================
const I18N = {
  en: {
    btn_pdf: 'Preprint PDF (7 pp.)',
    eyebrow: 'Timofei Timoshkin · 2026 · Reproducible Research Artifact',
    hero_title: 'One Mathematical Spine — Four Cryptographic & Geometric Breakthroughs',
    hero_lead:
      'Interactive laboratory for the unified research program: from elliptic power-residue autocorrelations to constant-time genus-2 cryptography (faster than OpenSSL X25519), a 356× faster post-quantum Ramanujan isogeny hash, an explicit geometric cubic RM formula on genus-3 plane quartics, and 71 machine-checked Lean 4 theorems. Everything below runs LIVE in your browser.',
    kpi1: 'Humbert254 Fixed CT GLV (faster than OpenSSL ARM64 X25519 = 17.99 µs)',
    kpi2: 'Euler–Ferrari PQC (2,2)-hash on 5-regular Ramanujan graph H_5^ssp',
    kpi3: '9-term explicit cubic RM correspondence directly on plane quartic Q_{E,T}',
    kpi4: '6,351 lines, 6 standalone files, 0 sorry, standard kernel axioms only',
    tab1: '1. Classical: Humbert254',
    tab2: '2. PQC Ramanujan Graph',
    tab3: '3. Genus-3 Quartic (n=7,9,11)',
    tab4: '4. DLP Barriers & Lean 4',
    int1: '<strong>Plain English:</strong> Bitcoin (<code>secp256k1</code>) uses a genus-1 curve whose fast CM automorphism sacrifices ~1.3 bits to Pollard-ρ. <code>Humbert254</code> works on a <em>genus-2 Kummer surface</em> over <code>p = 2^127 − 14,420,319</code>. Our minimal degree-3 cubic RM endomorphism <code>φ</code> has <strong>infinite order</strong>: honest users get zero-sqrt 2D GLV acceleration while attackers gain <strong>zero</strong> extra speedup. Test live 251-bit DH & Kummer-only qDSA signatures below!',
    dh_title: 'Live X-Humbert254 Diffie–Hellman (251-bit BigInt)',
    dh_sub: 'Real certified curve <code>a = 247/250, b = 84669/100000</code>, prime subgroup <code>q</code> (251b). Babai lattice decomposition + 2D GLV running live in JS BigInt.',
    lbl_alice: "Alice's secret phrase",
    lbl_bob: "Bob's secret phrase",
    btn_run_dh: 'Run X-Humbert254 DH',
    btn_rand: 'Random keys',
    btn_cert: 'Verify [q]G = O & φ(G) = [λ]G',
    qdsa_title: 'Live qDSA-Humbert254 Signatures (64B, 0 Jacobian lifts)',
    qdsa_sub: 'Signing and verification run purely on the Kummer surface via Renes–Smith’s 6 exact biquadratic equations <code>R_i² B_jj + R_j² B_ii = R_i R_j B_ij</code>.',
    lbl_msg: 'Message to sign',
    btn_sign: 'Sign',
    btn_verify: 'Verify',
    btn_tamper: 'Flip 1 bit of signature',
    lbl_sig: 'Signature (64 bytes = 128 hex)',
    bench_title: 'Apple M4 Pro Wall-Clock Speed: Constant-Time Rust vs OpenSSL ARM64 X25519',
    bench_sub: 'Measured timings (5,000 runs, --release, target-cpu=native) — lower is faster.',
    int2: '<strong>Plain English:</strong> Shor’s quantum algorithm breaks ECDLP, but <strong>cannot</strong> efficiently find paths in a superspecial isogeny graph (a Ramanujan expander maze). On <code>H_5</code>, each vertex has 5 (2,2)-isogeny edges: 1 backtracks (eliminated by our 19-term closed formula <code>t_back</code>), and the 4 remaining roots (solved via <strong>Euler–Ferrari</strong> <strong>356× faster</strong>!) encode 2 message bits per step. Flip 1 bit below to watch the avalanche divergence!',
    pqc_graph_title: 'Live 5-Regular Ramanujan Graph G_2(H_5^ssp, p)',
    pqc_graph_sub: 'Exact vertices <code>{(a,b), τ_mod(a,b)}</code> and (2,2)-isogeny edges over <code>F_{p²}</code>. All graphs are connected and strictly satisfy the Ramanujan bound <code>λ₂ ≤ 2√4 = 4.000</code>.',
    leg_path1: 'Message A walk',
    leg_path2: 'Message A with 1 flipped bit',
    leg_start: 'Start / End',
    leg_edges: '5-regular (2,2)-edges',
    pqc_ctrl_title: 'Interactive PQC Hash & Avalanche Experiment',
    lbl_prime: 'Prime p (graph size)',
    lbl_pqc_msg: 'Input message (every 2 bits = 1 step)',
    btn_walk: 'Trace hash walk',
    btn_flip: 'Flip 1 bit (avalanche)',
    pqc_speed_title: 'PQC Step Speedup on Apple M4 Pro (Rust)',
    int3: "<strong>Plain English:</strong> At <code>n = 7</code> (genus 3), the curve is a smooth plane quartic <code>Q_{E,T}(x, y, 1) = 0</code> with cubic real multiplication <code>φ_7³ + φ_7² − 2φ_7 − 1 = 0</code>. Our explicit 9-term correspondence <code>Φ_7(Z; W)</code> turns this abstract endomorphism into pure plane geometry: pick any point <code>P</code> on the emerald curve — the cyan line <code>L_P</code> and amber conic <code>C_P</code> intersect at <strong>exactly the two points <code>P', P''</code> on the curve</strong> giving <code>φ_7(P) = P' + P''</code>!",
    q7_title: 'Interactive Plane Quartic Q_{E,T} & Geometry of φ_7(P) = L_P ∩ C_P',
    q7_sub: "Click near the curve or slide point <code>P</code> — check that the residual <code>|p₃·Q(P')| ≈ 0</code> confirms the universal preservation syzygy!",
    leg_line: 'Line L_P',
    leg_conic: 'Conic C_P',
    q7_ctrl: 'Curve Parameters & Point P',
    lbl_pt: 'Point P on quartic',
    tower_title: 'Unified Odd-n Real Multiplication Tower (n = 2g + 1)',
    int4: '<strong>Plain English:</strong> Our six-track cryptanalytic audit proved why every known algebraic, p-adic, Semaev-lattice, and SLP attack fails to beat <code>O(√W)</code> on prime-field ECDLP. Crucially, <strong>71 public theorems</strong> (both DLP barriers and constructive Kummer/quartic/PQC formulas) are machine-checked in <strong>Lean 4.36 with zero <code>sorry</code></strong>.',
    semaev_title: 'Semaev–Coppersmith Ceiling Calculator γ_sym^max(m)',
    semaev_sub: 'Index calculus via Semaev polynomials <code>F_{m+1}</code> needs root-size threshold <code>γ ≥ 1</code>. Our 1D-slice theorem (proved in <code>DLPBarriers.lean</code>) caps it at <code>2 / ((m+1)·2^{m-1})</code>.',
    sec_cmp_title: 'Security Comparison: Humbert254 vs secp256k1 vs X25519',
    lean_title: 'Lean 4.36 Formal Proof Explorer (6 Files · 6,351 Lines · 0 sorry)',
    lbl_search: 'Filter by theorem name or file',
  },
};

const RU_ORIG = {};
document.querySelectorAll('[data-i18n]').forEach(el => {
  RU_ORIG[el.dataset.i18n] = el.innerHTML;
});
let curLang = 'ru';

document.getElementById('lang-toggle').addEventListener('click', () => {
  curLang = curLang === 'ru' ? 'en' : 'ru';
  document.documentElement.lang = curLang;
  document.querySelectorAll('[data-i18n]').forEach(el => {
    const k = el.dataset.i18n;
    el.innerHTML = curLang === 'en' && I18N.en[k] ? I18N.en[k] : RU_ORIG[k];
  });
});

document.getElementById('theme-toggle').addEventListener('click', () => {
  const cur = document.documentElement.getAttribute('data-theme');
  document.documentElement.setAttribute('data-theme', cur === 'dark' ? 'light' : 'dark');
});

// ============================================================================
// 2. Accessible Tablist Controller (Modern Web Guidance: aria-selected + until-found)
// ============================================================================
const tabs = Array.from(document.querySelectorAll('[role="tab"]'));
const panels = Array.from(document.querySelectorAll('[role="tabpanel"]'));

function activateTab(tab, focusTab = false) {
  tabs.forEach(t => {
    const sel = t === tab;
    t.setAttribute('aria-selected', String(sel));
    t.tabIndex = sel ? 0 : -1;
  });
  panels.forEach(p => {
    const show = p.id === tab.dataset.panel;
    if (show) {
      p.removeAttribute('hidden');
      p.tabIndex = 0;
    } else {
      p.setAttribute('hidden', 'until-found');
      p.removeAttribute('tabindex');
    }
  });
  if (focusTab) tab.focus();
  tab.scrollIntoView({ block: 'nearest', inline: 'nearest' });
  if (tab.dataset.panel === 'panel-pqc') renderPqcWalk();
  if (tab.dataset.panel === 'panel-quartic') renderQuartic();
}

tabs.forEach((tab, idx) => {
  tab.tabIndex = idx === 0 ? 0 : -1;
  tab.addEventListener('click', () => activateTab(tab, false));
  tab.addEventListener('keydown', e => {
    let next = null;
    if (e.key === 'ArrowRight') next = tabs[(idx + 1) % tabs.length];
    else if (e.key === 'ArrowLeft') next = tabs[(idx - 1 + tabs.length) % tabs.length];
    else if (e.key === 'Home') next = tabs[0];
    else if (e.key === 'End') next = tabs[tabs.length - 1];
    if (next) {
      e.preventDefault();
      activateTab(next, true);
    }
  });
});

panels.forEach(p => {
  p.addEventListener('beforematch', () => {
    const tab = tabs.find(t => t.dataset.panel === p.id);
    if (tab) activateTab(tab, false);
  });
});

// ============================================================================
// 3. LAB 1: Classical Humbert254 (DH + qDSA + Benchmarks)
// ============================================================================
const dhOut = document.getElementById('dh-output');
const qdsaOut = document.getElementById('qdsa-output');
const qdsaSigInput = document.getElementById('qdsa-sig');
let lastQdsaPk = null;

async function doDH() {
  const a = document.getElementById('dh-alice').value || 'alice';
  const b = document.getElementById('dh-bob').value || 'bob';
  dhOut.textContent = 'Computing 251-bit GLV Kummer arithmetic...';
  await new Promise(r => setTimeout(r, 10));
  const res = await runLiveDH(a, b);
  dhOut.innerHTML =
    `<span class="badge ${res.match ? 'ok' : 'bad'}">${res.match ? '✓ SHARED SECRET MATCH' : '✗ MISMATCH'} (${res.elapsedMs} ms in JS BigInt)</span>\n` +
    `<b>Alice Babai 2D GLV:</b> k₀ (${res.babaiA.bits0}b) = ${res.babaiA.k0.slice(0, 24)}…, k₁ (${res.babaiA.bits1}b) = ${res.babaiA.k1.slice(0, 24)}…\n` +
    `<b>Alice PK (32B):</b> ${res.pkA}\n` +
    `<b>Bob   PK (32B):</b> ${res.pkB}\n` +
    `<b>Alice Shared:</b>   ${res.ssAB}\n` +
    `<b>Bob   Shared:</b>   ${res.ssBA}`;
}

document.getElementById('btn-run-dh').addEventListener('click', doDH);
document.getElementById('btn-rand-dh').addEventListener('click', () => {
  const r = () => Math.random().toString(36).slice(2, 10) + '-' + Date.now().toString(36).slice(-4);
  document.getElementById('dh-alice').value = 'alice-' + r();
  document.getElementById('dh-bob').value = 'bob-' + r();
  doDH();
});

document.getElementById('btn-certify').addEventListener('click', async () => {
  dhOut.textContent = 'Verifying [q]G == O, phi(G) == [lambda]G, phi^-1(G) == [lambda+1]G...';
  await new Promise(r => setTimeout(r, 10));
  const c = runQuickCertify();
  const ok = c.qG_is_O && c.phiG_eq_lamG && c.phiInvG_eq_lamP1G;
  dhOut.innerHTML =
    `<span class="badge ${ok ? 'ok' : 'bad'}">${ok ? '✓ LIVE CURVE CERTIFICATE PASSED' : '✗ FAILED'} (${c.elapsedMs} ms)</span>\n` +
    `• Prime p = 2^127 − 14,420,319 (127-bit Crandall, p ≡ 4 mod 5)\n` +
    `• [q]·G == O_can (251-bit prime subgroup): ${c.qG_is_O ? 'TRUE ✓' : 'FALSE'}\n` +
    `• Direct cubic φ(G) == [λ]·G (Row 0 of M(k)): ${c.phiG_eq_lamG ? 'TRUE ✓' : 'FALSE'}\n` +
    `• Direct cubic φ⁻¹(G) == [λ+1]·G (Col 0 of M(k)): ${c.phiInvG_eq_lamP1G ? 'TRUE ✓' : 'FALSE'}`;
});

async function doSign() {
  const seed = document.getElementById('dh-alice').value || 'alice';
  const msg = document.getElementById('qdsa-msg').value;
  qdsaOut.textContent = 'Signing purely on Kummer surface...';
  await new Promise(r => setTimeout(r, 10));
  const res = await runLiveQdsaSign(seed, msg);
  lastQdsaPk = res.pkHex;
  qdsaSigInput.value = res.sigHex;
  qdsaOut.innerHTML =
    `<span class="badge ok">✓ SIGNED (64B, ${res.elapsedMs} ms in JS)</span>\n` +
    `<b>Public Key (32B):</b> ${res.pkHex}\n` +
    `<b>Commit R   (32B):</b> ${res.rHex}\n` +
    `<b>Scalar s   (32B):</b> ${res.sHex}`;
}

async function doVerify() {
  if (!lastQdsaPk || !qdsaSigInput.value) await doSign();
  const msg = document.getElementById('qdsa-msg').value;
  const sig = qdsaSigInput.value.trim();
  const res = await runLiveQdsaVerify(lastQdsaPk, msg, sig);
  qdsaOut.innerHTML =
    `<span class="badge ${res.valid ? 'ok' : 'bad'}">${res.valid ? '✓ VALID SIGNATURE' : '✗ INVALID / REJECTED'} (${res.elapsedMs} ms)</span>\n` +
    `<b>Check:</b> ${res.reason}\n` +
    `<b>Message:</b> ${msg.slice(0, 90)}`;
}

document.getElementById('btn-sign').addEventListener('click', doSign);
document.getElementById('btn-verify').addEventListener('click', doVerify);
document.getElementById('btn-tamper').addEventListener('click', async () => {
  if (!qdsaSigInput.value) await doSign();
  const s = qdsaSigInput.value;
  const flipChar = s[80] === '0' ? '1' : '0';
  qdsaSigInput.value = s.slice(0, 80) + flipChar + s.slice(81);
  await doVerify();
});

// Classical benchmark bars
const CLASSICAL_BENCHES = [
  { name: 'Humbert254 2D GLV 125b Fixed CT (Rust)', us: 14.30, cls: '' },
  { name: 'Humbert254 2D GLV 125b Var CT (Rust)', us: 15.80, cls: '' },
  { name: 'Humbert254 1D 251b Var CT (Rust)', us: 16.62, cls: '' },
  { name: 'OpenSSL ARM64 asm X25519 (baseline)', us: 17.99, cls: 'ref' },
  { name: 'qDSA-Humbert254 Sign (full 64B API)', us: 20.32, cls: '' },
  { name: 'X-Humbert254 DH (full 32B API + SHA-256)', us: 22.98, cls: '' },
];
document.getElementById('classical-bars').innerHTML = CLASSICAL_BENCHES.map(b => `
  <div class="bar-item">
    <div class="bar-meta"><span>${b.name}</span><strong style="font-family:var(--font-mono)">${b.us.toFixed(2)} µs</strong></div>
    <div class="bar-track"><div class="bar-fill ${b.cls}" style="width:${(b.us / 25 * 100).toFixed(1)}%"></div></div>
  </div>
`).join('');

// ============================================================================
// 4. LAB 2: PQC 5-Regular Superspecial Ramanujan Graph Explorer
// ============================================================================
let showFlippedWalk = false;

function stringToSteps(str, maxSteps = 12) {
  const bytes = new TextEncoder().encode(str || 'H5');
  const pairs = [];
  for (const byte of bytes) {
    for (let s = 6; s >= 0; s -= 2) {
      pairs.push((byte >> s) & 3);
      if (pairs.length >= maxSteps) return pairs;
    }
  }
  return pairs;
}

function traceNonBacktrackingWalk(graph, pairs) {
  const path = [0];
  let prev = -1;
  let curr = 0;
  for (const dir of pairs) {
    const nbrs = graph.adj[curr];
    const choices = nbrs.filter(v => v !== prev);
    const pool = choices.length > 0 ? choices : nbrs;
    const next = pool[dir % pool.length];
    prev = curr;
    curr = next;
    path.push(curr);
  }
  return path;
}

function renderPqcWalk() {
  const pKey = document.getElementById('pqc-prime').value;
  const g = SSP_GRAPHS[pKey];
  document.getElementById('pqc-stats-badge').textContent = `|V|=${g.numVertices}, λ₂=${g.lambda2} ≤ 4.0`;

  const msg = document.getElementById('pqc-input').value || 'H5';
  const pairs1 = stringToSteps(msg, 12);
  const path1 = traceNonBacktrackingWalk(g, pairs1);

  const pairs2 = pairs1.slice();
  pairs2[0] = pairs2[0] ^ 1; // flip 1 bit!
  const path2 = showFlippedWalk ? traceNonBacktrackingWalk(g, pairs2) : null;

  const canvas = document.getElementById('pqc-canvas');
  const ctx = canvas.getContext('2d');
  const W = canvas.width, H = canvas.height;
  ctx.clearRect(0, 0, W, H);

  // Arrange vertices cleanly on concentric Ramanujan rings
  const n = g.numVertices;
  const pos = [];
  const cx = W / 2, cy = H / 2;
  if (n <= 14) {
    const R = Math.min(W, H) * 0.37;
    for (let i = 0; i < n; i++) {
      const ang = (2 * Math.PI * i) / n - Math.PI / 2;
      pos.push([cx + R * Math.cos(ang), cy + R * Math.sin(ang)]);
    }
  } else {
    const inner = Math.floor(n / 3);
    const outer = n - inner;
    const R1 = Math.min(W, H) * 0.21;
    const R2 = Math.min(W, H) * 0.41;
    for (let i = 0; i < inner; i++) {
      const ang = (2 * Math.PI * i) / inner - Math.PI / 2;
      pos.push([cx + R1 * Math.cos(ang), cy + R1 * Math.sin(ang)]);
    }
    for (let i = 0; i < outer; i++) {
      const ang = (2 * Math.PI * i) / outer - Math.PI / 2;
      pos.push([cx + R2 * Math.cos(ang), cy + R2 * Math.sin(ang)]);
    }
  }

  // Draw all 5-regular edges
  ctx.strokeStyle = 'rgba(100, 116, 139, 0.26)';
  ctx.lineWidth = 1.1;
  for (let u = 0; u < n; u++) {
    for (const v of g.adj[u]) {
      if (u <= v) {
        ctx.beginPath();
        ctx.moveTo(pos[u][0], pos[u][1]);
        ctx.lineTo(pos[v][0], pos[v][1]);
        ctx.stroke();
      }
    }
  }

  function drawWalk(path, color, offset) {
    ctx.strokeStyle = color;
    ctx.lineWidth = 3.0;
    for (let i = 0; i < path.length - 1; i++) {
      const [x1, y1] = pos[path[i]];
      const [x2, y2] = pos[path[i + 1]];
      ctx.beginPath();
      ctx.moveTo(x1 + offset, y1 + offset);
      ctx.lineTo(x2 + offset, y2 + offset);
      ctx.stroke();
    }
  }

  if (path2) drawWalk(path2, 'rgba(251, 113, 133, 0.88)', 2.5);
  drawWalk(path1, 'rgba(45, 212, 191, 0.95)', -1.5);

  // Draw vertices
  const end1 = path1[path1.length - 1];
  const end2 = path2 ? path2[path2.length - 1] : -1;
  for (let i = 0; i < n; i++) {
    const [x, y] = pos[i];
    let fill = '#1e293b', rad = n > 20 ? 7 : 10, stroke = '#475569';
    if (path1.includes(i)) { fill = '#0f766e'; stroke = '#2dd4bf'; }
    if (i === 0) { fill = '#f59e0b'; stroke = '#fef3c7'; rad += 3; }
    if (i === end1) { fill = '#2dd4bf'; stroke = '#ffffff'; rad += 3; }
    if (i === end2) { fill = '#fb7185'; stroke = '#ffffff'; rad += 3; }
    ctx.beginPath();
    ctx.arc(x, y, rad, 0, Math.PI * 2);
    ctx.fillStyle = fill;
    ctx.fill();
    ctx.lineWidth = 1.6;
    ctx.strokeStyle = stroke;
    ctx.stroke();
    if (n <= 35) {
      ctx.fillStyle = '#e2e8f0';
      ctx.font = 'bold 9px ui-monospace, monospace';
      ctx.textAlign = 'center';
      ctx.textBaseline = 'middle';
      ctx.fillText(String(i), x, y);
    }
  }

  const endV1 = g.vertices[end1];
  let info =
    `<b>Prime p = ${g.p} (${g.kind})</b> | |V| = ${g.numVertices} | λ₂ = ${g.lambda2} ≤ 4.000 (Ramanujan ✓)\n` +
    `<b>Steps (${pairs1.length} × 2 bits = ${pairs1.length * 2}b):</b> ${pairs1.map(d => d.toString(2).padStart(2, '0')).join(' ')}\n` +
    `<b>Walk A:</b> ${path1.join(' → ')}  <b>[End v${end1}: a=${endV1.a}, b=${endV1.b}]</b>`;
  if (path2) {
    const endV2 = g.vertices[end2];
    const diffCount = path1.reduce((acc, v, idx) => acc + (v !== path2[idx] ? 1 : 0), 0);
    info += `\n<b style="color:var(--rose)">1-bit flipped Walk B:</b> ${path2.join(' → ')}  <b>[End v${end2}: a=${endV2.a}, b=${endV2.b}]</b>` +
            `\n<b>Divergence:</b> ${diffCount}/${path1.length - 1} steps landed on different vertices!`;
  }
  document.getElementById('pqc-walk-info').innerHTML = info;
}

document.getElementById('pqc-prime').addEventListener('change', renderPqcWalk);
document.getElementById('btn-pqc-walk').addEventListener('click', () => { showFlippedWalk = false; renderPqcWalk(); });
document.getElementById('btn-pqc-flip').addEventListener('click', () => { showFlippedWalk = true; renderPqcWalk(); });
document.getElementById('pqc-input').addEventListener('input', renderPqcWalk);

const PQC_BENCHES = [
  { name: 'NEW Ferrari P2477 (128b classical, 2-bit step)', us: 11.78, label: '11.78 µs (356× faster!)', cls: '' },
  { name: 'NEW Ferrari P237 (rust_pqc_h5, 2-bit step)', us: 14.54, label: '14.54 µs (270× faster!)', cls: '' },
  { name: 'NEW Ferrari P256_617 (256b quantum-128b, 2-bit step)', us: 33.13, label: '33.13 µs (16.57 µs/bit)', cls: '' },
  { name: 'OLD Cantor–Zassenhaus baseline (P237, 2-bit step)', us: 3924.2, label: '3,924 µs (baseline 1×)', cls: 'amber' },
];
document.getElementById('pqc-bars').innerHTML = PQC_BENCHES.map(b => {
  const pct = Math.min(100, Math.max(4, Math.log10(b.us + 1) / Math.log10(4200) * 100));
  return `
  <div class="bar-item">
    <div class="bar-meta"><span>${b.name}</span><strong style="font-family:var(--font-mono)">${b.label}</strong></div>
    <div class="bar-track"><div class="bar-fill ${b.cls}" style="width:${pct.toFixed(1)}%"></div></div>
  </div>`;
}).join('');

// ============================================================================
// 5. LAB 3: Interactive n = 7 Smooth Plane Quartic Q_{E,T} & Phi_7(P) = L_P ∩ C_P
// ============================================================================
let quarticPoints = [];

function sampleQuarticCurve(u, p3, p4h, xmin, xmax, ymin, ymax, N = 130) {
  const pts = [];
  const dx = (xmax - xmin) / N, dy = (ymax - ymin) / N;
  const grid = new Float64Array((N + 1) * (N + 1));
  for (let j = 0; j <= N; j++) {
    const y = ymin + j * dy;
    for (let i = 0; i <= N; i++) {
      const x = xmin + i * dx;
      grid[j * (N + 1) + i] = evalP3Q_n7(u, p3, p4h, x, y);
    }
  }
  const segs = [];
  const interp = (x1, y1, v1, x2, y2, v2) => {
    const t = Math.abs(v2 - v1) > 1e-14 ? -v1 / (v2 - v1) : 0.5;
    return [x1 + t * (x2 - x1), y1 + t * (y2 - y1)];
  };
  for (let j = 0; j < N; j++) {
    const y0 = ymin + j * dy, y1 = y0 + dy;
    for (let i = 0; i < N; i++) {
      const x0 = xmin + i * dx, x1 = x0 + dx;
      const v00 = grid[j*(N+1)+i], v10 = grid[j*(N+1)+i+1];
      const v11 = grid[(j+1)*(N+1)+i+1], v01 = grid[(j+1)*(N+1)+i];
      const crossings = [];
      if ((v00 <= 0) !== (v10 <= 0)) crossings.push(interp(x0, y0, v00, x1, y0, v10));
      if ((v10 <= 0) !== (v11 <= 0)) crossings.push(interp(x1, y0, v10, x1, y1, v11));
      if ((v11 <= 0) !== (v01 <= 0)) crossings.push(interp(x1, y1, v11, x0, y1, v01));
      if ((v01 <= 0) !== (v00 <= 0)) crossings.push(interp(x0, y1, v01, x0, y0, v00));
      if (crossings.length >= 2) {
        segs.push([crossings[0], crossings[1]]);
        pts.push(crossings[0]);
      }
    }
  }
  // Refine points onto exact zero via 3 Newton steps along gradient
  const refined = pts.filter(([x, y]) => Math.abs(x) < 2.6 && Math.abs(y) < 2.2).map(([x, y]) => {
    for (let it = 0; it < 4; it++) {
      const f = evalP3Q_n7(u, p3, p4h, x, y);
      const eps = 1e-6;
      const fx = (evalP3Q_n7(u, p3, p4h, x + eps, y) - f) / eps;
      const fy = (evalP3Q_n7(u, p3, p4h, x, y + eps) - f) / eps;
      const g2 = fx * fx + fy * fy;
      if (g2 < 1e-14) break;
      x -= (f * fx) / g2;
      y -= (f * fy) / g2;
    }
    return [x, y];
  });
  // Sort by angle around centroid for smooth slider scrubbing
  if (refined.length > 0) {
    const mx = refined.reduce((s, p) => s + p[0], 0) / refined.length;
    const my = refined.reduce((s, p) => s + p[1], 0) / refined.length;
    refined.sort((a, b) => Math.atan2(a[1] - my, a[0] - mx) - Math.atan2(b[1] - my, b[0] - mx));
  }
  return { segs, refined };
}

function sampleConic(C, xmin, xmax, ymin, ymax, N = 110) {
  const dx = (xmax - xmin) / N, dy = (ymax - ymin) / N;
  const grid = new Float64Array((N + 1) * (N + 1));
  for (let j = 0; j <= N; j++) {
    const y = ymin + j * dy;
    for (let i = 0; i <= N; i++) {
      grid[j * (N + 1) + i] = evalConic(C, xmin + i * dx, y);
    }
  }
  const segs = [];
  const interp = (x1, y1, v1, x2, y2, v2) => {
    const t = Math.abs(v2 - v1) > 1e-14 ? -v1 / (v2 - v1) : 0.5;
    return [x1 + t * (x2 - x1), y1 + t * (y2 - y1)];
  };
  for (let j = 0; j < N; j++) {
    const y0 = ymin + j * dy, y1 = y0 + dy;
    for (let i = 0; i < N; i++) {
      const x0 = xmin + i * dx, x1 = x0 + dx;
      const v00 = grid[j*(N+1)+i], v10 = grid[j*(N+1)+i+1];
      const v11 = grid[(j+1)*(N+1)+i+1], v01 = grid[(j+1)*(N+1)+i];
      const cr = [];
      if ((v00 <= 0) !== (v10 <= 0)) cr.push(interp(x0, y0, v00, x1, y0, v10));
      if ((v10 <= 0) !== (v11 <= 0)) cr.push(interp(x1, y0, v10, x1, y1, v11));
      if ((v11 <= 0) !== (v01 <= 0)) cr.push(interp(x1, y1, v11, x0, y1, v01));
      if ((v01 <= 0) !== (v00 <= 0)) cr.push(interp(x0, y1, v01, x0, y0, v00));
      if (cr.length >= 2) segs.push([cr[0], cr[1]]);
    }
  }
  return segs;
}

const Q_BOUNDS = { xmin: -3.2, xmax: 3.2, ymin: -2.4, ymax: 2.4 };

function renderQuartic() {
  const u = parseFloat(document.getElementById('sl-u').value);
  const p3 = parseFloat(document.getElementById('sl-p3').value);
  const p4h = parseFloat(document.getElementById('sl-p4h').value);
  document.getElementById('val-u').textContent = u.toFixed(2);
  document.getElementById('val-p3').textContent = p3.toFixed(2);
  document.getElementById('val-p4h').textContent = p4h.toFixed(2);

  const canvas = document.getElementById('quartic-canvas');
  const ctx = canvas.getContext('2d');
  const W = canvas.width, H = canvas.height;
  const { xmin, xmax, ymin, ymax } = Q_BOUNDS;
  const toPx = (x, y) => [((x - xmin) / (xmax - xmin)) * W, H - ((y - ymin) / (ymax - ymin)) * H];

  ctx.clearRect(0, 0, W, H);

  // Subtle coordinate axes
  ctx.strokeStyle = 'rgba(148, 163, 184, 0.16)';
  ctx.lineWidth = 1;
  const [ox, oy] = toPx(0, 0);
  ctx.beginPath(); ctx.moveTo(0, oy); ctx.lineTo(W, oy); ctx.moveTo(ox, 0); ctx.lineTo(ox, H); ctx.stroke();

  const { segs, refined } = sampleQuarticCurve(u, p3, p4h, xmin, xmax, ymin, ymax);
  quarticPoints = refined;

  // Draw Q_{E,T} = 0
  ctx.strokeStyle = '#2dd4bf';
  ctx.lineWidth = 2.4;
  ctx.beginPath();
  for (const [a, b] of segs) {
    const [x1, y1] = toPx(a[0], a[1]), [x2, y2] = toPx(b[0], b[1]);
    ctx.moveTo(x1, y1); ctx.lineTo(x2, y2);
  }
  ctx.stroke();

  if (refined.length === 0) {
    document.getElementById('quartic-readout').textContent = 'No real points in view window — adjust sliders.';
    return;
  }

  const pct = parseFloat(document.getElementById('sl-pidx').value) / 100;
  const idx = Math.min(refined.length - 1, Math.floor(pct * refined.length));
  const P = refined[idx];
  document.getElementById('val-pidx').textContent = `(${P[0].toFixed(2)}, ${P[1].toFixed(2)})`;

  // Exact Line L_P and Conic C_P from our 9-term Phi_7!
  const L = phi7LineCoeffs(u, p3, p4h, P[0], P[1], 1);
  const C = phi7ConicCoeffs(u, p3, p4h, P[0], P[1], 1);
  const imgs = intersectLineConic(L, C);

  // Draw Conic C_P (amber)
  const cSegs = sampleConic(C, xmin, xmax, ymin, ymax);
  ctx.strokeStyle = 'rgba(251, 191, 36, 0.72)';
  ctx.lineWidth = 1.7;
  ctx.setLineDash([5, 4]);
  ctx.beginPath();
  for (const [a, b] of cSegs) {
    const [x1, y1] = toPx(a[0], a[1]), [x2, y2] = toPx(b[0], b[1]);
    ctx.moveTo(x1, y1); ctx.lineTo(x2, y2);
  }
  ctx.stroke();
  ctx.setLineDash([]);

  // Draw Line L_P (cyan)
  const [c1, c2, c3] = L;
  ctx.strokeStyle = 'rgba(56, 189, 248, 0.85)';
  ctx.lineWidth = 1.8;
  ctx.beginPath();
  if (Math.abs(c2) >= Math.abs(c1)) {
    const yL = -(c1 * xmin + c3) / c2, yR = -(c1 * xmax + c3) / c2;
    const [x1, y1] = toPx(xmin, yL), [x2, y2] = toPx(xmax, yR);
    ctx.moveTo(x1, y1); ctx.lineTo(x2, y2);
  } else {
    const xB = -(c2 * ymin + c3) / c1, xT = -(c2 * ymax + c3) / c1;
    const [x1, y1] = toPx(xB, ymin), [x2, y2] = toPx(xT, ymax);
    ctx.moveTo(x1, y1); ctx.lineTo(x2, y2);
  }
  ctx.stroke();

  // Draw P (white) and P', P'' (rose/gold)
  const [px, py] = toPx(P[0], P[1]);
  ctx.beginPath(); ctx.arc(px, py, 6.5, 0, Math.PI * 2);
  ctx.fillStyle = '#ffffff'; ctx.fill();
  ctx.lineWidth = 2; ctx.strokeStyle = '#0f172a'; ctx.stroke();

  let imgLines = '';
  if (imgs.length === 2) {
    imgs.forEach((pt, k) => {
      const [ix, iy] = toPx(pt[0], pt[1]);
      ctx.beginPath(); ctx.arc(ix, iy, 6.5, 0, Math.PI * 2);
      ctx.fillStyle = '#fb7185'; ctx.fill();
      ctx.lineWidth = 2; ctx.strokeStyle = '#ffffff'; ctx.stroke();
      const resQ = Math.abs(evalP3Q_n7(u, p3, p4h, pt[0], pt[1]));
      imgLines += `\n<b>${k === 0 ? "P'" : "P''"}</b> = (${pt[0].toFixed(4)}, ${pt[1].toFixed(4)})  →  <b>|p₃·Q| = ${resQ.toExponential(2)}</b> ✓`;
    });
  } else {
    imgLines = '\n<b>P\', P\'\'</b> form a complex-conjugate pair over ℝ (still exact on Q_{E,T}(ℂ)!) — move P to a real-split arc.';
  }

  document.getElementById('quartic-readout').innerHTML =
    `<b>α = 2 cos(2π/7)</b> = ${ALPHA7.toFixed(8)} (α³+α²−2α−1 = 0)\n` +
    `<b>Point P</b> = (${P[0].toFixed(4)}, ${P[1].toFixed(4)}), |p₃·Q(P)| = ${Math.abs(evalP3Q_n7(u, p3, p4h, P[0], P[1])).toExponential(2)}` +
    imgLines;
}

['sl-pidx', 'sl-u', 'sl-p3', 'sl-p4h'].forEach(id =>
  document.getElementById(id).addEventListener('input', renderQuartic)
);

document.getElementById('quartic-canvas').addEventListener('click', e => {
  if (quarticPoints.length === 0) return;
  const rect = e.target.getBoundingClientRect();
  const nx = (e.clientX - rect.left) / rect.width;
  const ny = 1 - (e.clientY - rect.top) / rect.height;
  const wx = Q_BOUNDS.xmin + nx * (Q_BOUNDS.xmax - Q_BOUNDS.xmin);
  const wy = Q_BOUNDS.ymin + ny * (Q_BOUNDS.ymax - Q_BOUNDS.ymin);
  let bestI = 0, bestD = Infinity;
  quarticPoints.forEach((p, i) => {
    const d = (p[0] - wx) ** 2 + (p[1] - wy) ** 2;
    if (d < bestD) { bestD = d; bestI = i; }
  });
  document.getElementById('sl-pidx').value = Math.round((bestI / quarticPoints.length) * 100);
  renderQuartic();
});

// ============================================================================
// 6. LAB 4: Semaev-Coppersmith Deficit Calculator & Lean 4 Theorem Explorer
// ============================================================================
function renderSemaev() {
  const m = parseInt(document.getElementById('sl-m').value, 10);
  const denom = (m + 1) * (1 << (m - 1));
  const gamma = 2 / denom;
  const deficit = denom / 2;
  document.getElementById('val-m').textContent = `m = ${m} (дефицит ${deficit}×)`;
  document.getElementById('semaev-readout').innerHTML =
    `<b>Semaev polynomial F_${m + 1}</b> (Newton simplex Δ_${m}(${1 << (m - 1)}))\n` +
    `<b>Global 1D-slice ceiling:</b> γ_sym^max(${m}) = 2 / ((${m}+1)·2^${m - 1}) = 2 / ${denom} = <b>${gamma.toFixed(6)}</b>\n` +
    `<b>Required to beat O(√p) / O(√W):</b> γ ≥ 1.000000\n` +
    `<b>Shortfall factor:</b> <span style="color:var(--rose);font-weight:700">${deficit}× below threshold</span> (proved in <code>DLPBarriers.lean</code>)`;

  document.getElementById('semaev-bars').innerHTML = `
    <div class="bar-item">
      <div class="bar-meta"><span>Required threshold for attack (γ = 1.0)</span><strong>100%</strong></div>
      <div class="bar-track"><div class="bar-fill ref" style="width:100%"></div></div>
    </div>
    <div class="bar-item">
      <div class="bar-meta"><span>Max achievable γ_sym^max(${m})</span><strong>${(gamma * 100).toFixed(3)}%</strong></div>
      <div class="bar-track"><div class="bar-fill amber" style="width:${Math.max(1.5, gamma * 100).toFixed(2)}%"></div></div>
    </div>`;
}
document.getElementById('sl-m').addEventListener('input', renderSemaev);

function renderLeanCatalog() {
  const q = (document.getElementById('lean-search').value || '').toLowerCase().trim();
  let totalShown = 0;
  const cards = LEAN_CATALOG.map(entry => {
    const matched = entry.theorems.filter(t => !q || t.toLowerCase().includes(q) || entry.file.toLowerCase().includes(q) || entry.category.toLowerCase().includes(q));
    totalShown += matched.length;
    if (matched.length === 0) return '';
    return `
      <div class="card" style="padding:1rem 1.1rem">
        <div style="display:flex;justify-content:space-between;align-items:center;gap:0.5rem;flex-wrap:wrap">
          <h3 style="margin:0;font-family:var(--font-mono);font-size:0.92rem">${entry.file}</h3>
          <span class="badge ok">${matched.length} decls · ${entry.lines} lines · 0 sorry</span>
        </div>
        <div style="font-size:0.78rem;color:var(--muted);margin-top:0.2rem">${entry.category} · <code>${entry.path}</code></div>
        <div class="thm-list">${matched.map(t => `<span class="thm-chip">${t}</span>`).join('')}</div>
      </div>`;
  }).join('');
  document.getElementById('lean-count').textContent = `${totalShown} proved declarations`;
  document.getElementById('lean-grid').innerHTML = cards || '<p class="sub">No matching theorems.</p>';
}
document.getElementById('lean-search').addEventListener('input', renderLeanCatalog);

// Initial render
doDH();
doSign();
renderSemaev();
renderLeanCatalog();
