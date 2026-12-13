import fs from "node:fs";
import path from "node:path";
import zlib from "node:zlib";
import { performance } from "node:perf_hooks";

const wasmPath = path.resolve(
  process.argv[2] ||
    "/Users/tim/Documents/GitHub/BTC/research/humbert254_pqc_v5/track_v_wasm_wallet_v3/rust_wallet_wasm_v3/target/wasm32-unknown-unknown/release/humbertsign_2d_v3.wasm"
);

const wasmBytes = fs.readFileSync(wasmPath);
const gzipBytes = zlib.gzipSync(wasmBytes, { level: 9 });
const { instance } = await WebAssembly.instantiate(wasmBytes, {});
const ex = instance.exports;

function writeBuf(kind, bytes) {
  ex.in_clear(kind);
  for (let i = 0; i < bytes.length; i++) {
    ex.in_set_byte(kind, i, bytes[i]);
  }
}

function readOut(kind) {
  const ptr = ex.out_ptr(kind);
  const len = ex.out_len(kind);
  return new Uint8Array(ex.memory.buffer, ptr, len).slice();
}

function readMeta() {
  const raw = readOut(3);
  return JSON.parse(new TextDecoder().decode(raw));
}

const med = (a) => {
  const s = [...a].sort((x, y) => x - y);
  return s[Math.floor(s.length / 2)];
};

console.log(
  `WASM file: ${wasmPath}\n` +
  `  raw  : ${wasmBytes.length.toLocaleString()} B (${(wasmBytes.length / 1024).toFixed(1)} KB / ${(wasmBytes.length / (1024 * 1024)).toFixed(2)} MB)\n` +
  `  gzip9: ${gzipBytes.length.toLocaleString()} B (${(gzipBytes.length / 1024).toFixed(1)} KB)`
);
console.log(
  "Exports:",
  Object.keys(ex)
    .filter((k) => typeof ex[k] === "function")
    .join(", ")
);

function benchProfile(profileId, name, expectedPkLen, maxTotLen, nIters = 3) {
  if (ex.has_profile(profileId) !== 1) {
    console.log(`\n[SKIP] Profile ${name} (id=${profileId}) not compiled in.`);
    return null;
  }
  if (ex.set_profile(profileId) !== 1) {
    throw new Error(`set_profile(${profileId}) failed`);
  }
  console.log(`\n========================================================================`);
  console.log(`PROFILE ${name} (id=${profileId}, expected pk=${expectedPkLen} B, pk+sig <= ${maxTotLen} B)`);
  console.log(`========================================================================`);

  const tInit0 = performance.now();
  const initOk = ex.init_ctx();
  const initMs = performance.now() - tInit0;
  if (initOk !== 1) throw new Error(`init_ctx failed for ${name}`);
  console.log(`  init_ctx() -> ${initOk} in ${initMs.toFixed(2)} ms | meta=${JSON.stringify(readMeta())}`);

  const kgTimes = [];
  const preTimes = [];
  const signOnlineTimes = [];
  const signFullTimes = [];
  const verColdTimes = [];
  const verWarmTimes = [];
  const hdPubTimes = [];
  const hdSkTimes = [];
  let pass = 0;
  let rej = 0;
  let rejTot = 0;

  for (let i = 0; i < nIters; i++) {
    const seed = new Uint8Array(32);
    seed[0] = (i + 0x11) & 0xff;
    seed[1] = 0xa5;
    seed[31] = (i * 37) & 0xff;

    writeBuf(0, seed);
    const tKg0 = performance.now();
    const slot = ex.keygen();
    const kgMs = performance.now() - tKg0;
    kgTimes.push(kgMs);
    const pk = readOut(0);
    if (pk.length !== expectedPkLen) {
      throw new Error(`Expected ${expectedPkLen} B pk, got ${pk.length}`);
    }

    const msg = new TextEncoder().encode(`HumbertWallet-v3-${name}|TX#${i}|send 25.00 tH5`);
    const nonce = new Uint8Array(32);
    nonce[0] = (i + 0x73) & 0xff;
    nonce[15] = 0x5a;
    nonce[31] = (i * 19) & 0xff;

    // 1) Precompute commitment + sign_online (with precomp)
    writeBuf(1, nonce);
    const tPre0 = performance.now();
    const preOk = ex.precompute_commit();
    const preMs = performance.now() - tPre0;
    if (preOk !== 1) throw new Error("precompute_commit failed");
    preTimes.push(preMs);

    writeBuf(1, nonce);
    writeBuf(4, msg);
    const tSo0 = performance.now();
    const sigLenPre = ex.sign_tx(slot, 1);
    const soMs = performance.now() - tSo0;
    signOnlineTimes.push(soMs);
    const sigPre = readOut(1);
    const smetaPre = readMeta();
    if (!smetaPre.used_precomp) throw new Error("Expected used_precomp=true");
    if (pk.length + sigPre.length > maxTotLen) {
      throw new Error(`Wire size ${pk.length + sigPre.length} > ${maxTotLen}`);
    }

    // Verify Cold & Warm on precomp signature
    writeBuf(2, pk);
    writeBuf(4, msg);
    writeBuf(5, sigPre);
    const tVc0 = performance.now();
    const okCold = ex.verify_tx(-1);
    const vcMs = performance.now() - tVc0;
    verColdTimes.push(vcMs);
    if (okCold !== 1) throw new Error(`Cold verify failed on #${i}: ${JSON.stringify(readMeta())}`);

    const tVw0 = performance.now();
    const okWarm = ex.verify_tx(slot);
    const vwMs = performance.now() - tVw0;
    verWarmTimes.push(vwMs);
    const vmetaWarm = readMeta();
    if (okWarm !== 1) throw new Error(`Warm verify failed on #${i}: ${JSON.stringify(vmetaWarm)}`);

    // 2) Full sign_tx (no precomp)
    const nonce2 = nonce.slice();
    nonce2[2] ^= 0x55;
    writeBuf(1, nonce2);
    writeBuf(4, msg);
    const tSf0 = performance.now();
    const sigLenFull = ex.sign_tx(slot, 0);
    const sfMs = performance.now() - tSf0;
    signFullTimes.push(sfMs);
    const sigFull = readOut(1);
    const smetaFull = readMeta();
    if (sigLenFull !== sigFull.length || smetaFull.used_precomp) {
      throw new Error("Unexpected full sign result");
    }
    writeBuf(2, pk);
    writeBuf(4, msg);
    writeBuf(5, sigFull);
    if (ex.verify_tx(slot) !== 1) throw new Error("Full sign verify failed");

    // 3) 4 deterministic 1-bit tamper rejections per signature
    const flipOffsets = [0, 1 + expectedPkLen / 2, 1 + expectedPkLen + 10, sigPre.length - 1];
    for (const bytePos of flipOffsets) {
      rejTot++;
      const badSig = sigPre.slice();
      badSig[bytePos] ^= 1;
      writeBuf(2, pk);
      writeBuf(4, msg);
      writeBuf(5, badSig);
      const badOk = ex.verify_tx(slot);
      if (badOk !== 0) throw new Error(`1-bit forgery ACCEPTED at byte ${bytePos}!`);
      rej++;
    }

    // 4) On #0, test 3 Humbert-HD watch-only child derivations + 1 private HD child signing test!
    if (i === 0) {
      const cc = new Uint8Array(32);
      cc[0] = 0x42;
      cc[31] = 0x07;
      let child0WatchPk = null;
      for (let idx = 0; idx < 3; idx++) {
        writeBuf(2, pk);
        writeBuf(3, cc);
        const tHd0 = performance.now();
        const hdLen = ex.derive_hd_pub(idx);
        const hdMs = performance.now() - tHd0;
        hdPubTimes.push(hdMs);
        if (hdLen !== expectedPkLen) throw new Error(`derive_hd_pub(${idx}) failed: ${hdLen}`);
        const cpk = readOut(2);
        if (idx === 0) child0WatchPk = cpk;
      }
      // Private HD child m/0 -> must match watch-only child m/0 byte-for-byte & produce valid sig!
      writeBuf(3, cc);
      const tHdSk0 = performance.now();
      const childSlot = ex.derive_hd_sk(slot, 0);
      const hdSkMs = performance.now() - tHdSk0;
      hdSkTimes.push(hdSkMs);
      if (childSlot < 0) throw new Error("derive_hd_sk(0) failed");
      const child0PrivPk = readOut(2);
      for (let k = 0; k < expectedPkLen; k++) {
        if (child0PrivPk[k] !== child0WatchPk[k]) {
          throw new Error(`HD child m/0 pk mismatch at byte ${k}!`);
        }
      }
      const cmsg = new TextEncoder().encode(`Humbert-HD-Child0-TX|${name}`);
      const cnonce = new Uint8Array(32).fill(0x33);
      writeBuf(1, cnonce);
      writeBuf(4, cmsg);
      const csigLen = ex.sign_tx(childSlot, 0);
      const csig = readOut(1);
      writeBuf(2, child0WatchPk);
      writeBuf(4, cmsg);
      writeBuf(5, csig);
      if (csigLen <= 0 || ex.verify_tx(-1) !== 1) {
        throw new Error("HD child signature failed verify under watch-only child pk!");
      }
      console.log(
        `  [HD Test] 3/3 derive_hd_pub med=${med(hdPubTimes).toFixed(2)} ms | derive_hd_sk(m/0)=${hdSkMs.toFixed(1)} ms | child pk match & sig verify: PASS`
      );
    }

    pass++;
    console.log(
      `  #${i}: PASS | pk=${pk.length}B sig=${sigPre.length}B tot=${pk.length + sigPre.length}B (e_ver=${smetaPre.e_ver}) | ` +
      `KG=${kgMs.toFixed(1)}ms | Pre=${preMs.toFixed(1)}ms Onl=${soMs.toFixed(1)}ms Full=${sfMs.toFixed(1)}ms | ` +
      `Ver C/W=${vcMs.toFixed(1)}/${vwMs.toFixed(1)}ms (${vmetaWarm.warm_cache ? "warm" : "e+1"}) | Tamper 4/4 REJ`
    );
  }

  console.log(`\n  SUMMARY ${name} (${pass}/${nIters} PASS, ${rej}/${rejTot} 1-bit tamper REJECT):`);
  console.log(`    init_ctx:           ${initMs.toFixed(1)} ms`);
  console.log(`    keygen median:      ${med(kgTimes).toFixed(1)} ms`);
  console.log(`    precomp_com median: ${med(preTimes).toFixed(1)} ms`);
  console.log(`    sign_online median: ${med(signOnlineTimes).toFixed(1)} ms`);
  console.log(`    sign_full median:   ${med(signFullTimes).toFixed(1)} ms`);
  console.log(`    verify Cold median: ${med(verColdTimes).toFixed(1)} ms`);
  console.log(`    verify Warm median: ${med(verWarmTimes).toFixed(1)} ms`);
  console.log(`    derive_hd_pub med:  ${med(hdPubTimes).toFixed(2)} ms`);
  console.log(`    derive_hd_sk (m/0): ${hdSkTimes[0].toFixed(1)} ms`);
}

benchProfile(0, "P208_C3", 104, 307, 5);
benchProfile(1, "P251_C5", 128, 372, 3);
