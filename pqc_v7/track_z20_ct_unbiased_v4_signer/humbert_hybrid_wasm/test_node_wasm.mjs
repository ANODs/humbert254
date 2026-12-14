#!/usr/bin/env node
/**
 * Real Node.js V8 end-to-end WASM verification & benchmark for HybridSign-v2
 * (NIST FIPS 204 ML-DSA-44 + HumbertSign-2D v4 ZK-NIST-64, zero external crates).
 */
import fs from "node:fs";
import zlib from "node:zlib";
import { performance } from "node:perf_hooks";

const wasmPath = process.argv[2] || new URL("../target/wasm32-unknown-unknown/wasm-release/humbert_hybrid_wasm.wasm", import.meta.url).pathname;
const wasmBytes = fs.readFileSync(wasmPath);
const gzipBytes = zlib.gzipSync(wasmBytes, { level: 9 });

console.log(`=== Node.js ${process.version} V8 WASM E2E Test & Benchmark ===`);
console.log(`WASM binary: ${wasmPath}`);
console.log(`  Raw  size: ${wasmBytes.length.toLocaleString()} bytes (${(wasmBytes.length / 1024).toFixed(1)} KiB)`);
console.log(`  Gzip size: ${gzipBytes.length.toLocaleString()} bytes (${(gzipBytes.length / 1024).toFixed(1)} KiB)`);

const { instance } = await WebAssembly.instantiate(wasmBytes, {});
const ex = instance.exports;
const td = new TextDecoder();

function writeFixed32(kind, arr) {
  ex.in_clear(kind);
  for (let i = 0; i < 32; i++) ex.in_set_byte(kind, i, arr[i]);
}
function writeBytes(kind, u8) {
  ex.in_clear(kind);
  for (let i = 0; i < u8.length; i++) ex.in_push_byte(kind, u8[i]);
}
function readOut(kind) {
  const ptr = ex.out_ptr(kind);
  const len = ex.out_len(kind);
  return new Uint8Array(ex.memory.buffer, ptr, len).slice();
}
function readMeta() {
  return JSON.parse(td.decode(readOut(2)));
}

const enc = new TextEncoder();

for (const [id, name, expPk, expSig] of [
  [1, "P208_C3", 1421, 2640],
  [2, "P251_C5", 1445, 2681],
]) {
  console.log(`\n--- WASM Profile ${name} (expected pk=${expPk} B, sig=${expSig} B) ---`);
  const tInit = performance.now();
  const rcInit = ex.init_profile(id);
  const initMs = performance.now() - tInit;
  if (rcInit !== 1) throw new Error(`init_profile(${id}) failed`);
  console.log(`  init       : ${initMs.toFixed(2)} ms | meta=${JSON.stringify(readMeta())}`);

  const seed = new Uint8Array(32).fill(0x20 + id);
  writeFixed32(0, seed);
  const tKg = performance.now();
  const slot = ex.keygen();
  const kgMs = performance.now() - tKg;
  if (slot < 0) throw new Error(`keygen failed: ${slot}`);
  const pk = readOut(0);
  if (pk.length !== expPk) throw new Error(`pk len ${pk.length} != ${expPk}`);
  console.log(`  keygen     : ${kgMs.toFixed(2)} ms | pk=${pk.length} B | slot=${slot}`);

  const msg = enc.encode(`WASM Node V8 HybridSign-v2 test payload for ${name}`);
  const dctx = enc.encode("wasm-v8-demo");
  const nonce = new Uint8Array(32).fill(0x50 + id);
  writeFixed32(1, nonce);
  writeBytes(3, dctx);
  writeBytes(4, msg);

  const tSign = performance.now();
  const sigLen = ex.sign(slot, 0);
  const signMs = performance.now() - tSign;
  if (sigLen !== expSig) throw new Error(`sign len ${sigLen} != ${expSig}`);
  const sig = readOut(1);
  const signMeta = readMeta();
  console.log(`  sign (full): ${signMs.toFixed(2)} ms | sig=${sig.length} B | e_ver=${signMeta.e_ver} | gpv_tries=${signMeta.gpv_tries}`);

  // Also measure precompute + online sign
  const nonce2 = new Uint8Array(32).fill(0x60 + id);
  writeFixed32(1, nonce2);
  const tPre = performance.now();
  ex.precompute();
  const preMs = performance.now() - tPre;
  const tOn = performance.now();
  const sigLen2 = ex.sign(slot, 1);
  const onMs = performance.now() - tOn;
  if (sigLen2 !== expSig) throw new Error(`online sign len ${sigLen2} != ${expSig}`);
  console.log(`  sign split : commit=${preMs.toFixed(2)} ms | online=${onMs.toFixed(2)} ms`);

  // Cold verify
  writeBytes(2, pk);
  writeBytes(3, dctx);
  writeBytes(4, msg);
  writeBytes(5, sig);
  const tVc = performance.now();
  const vcOk = ex.verify(0);
  const vcMs = performance.now() - tVc;
  if (vcOk !== 1) throw new Error(`cold verify failed: ${JSON.stringify(readMeta())}`);
  console.log(`  verify cold: ${vcMs.toFixed(2)} ms | meta=${JSON.stringify(readMeta())}`);

  // Prepare pk + Warm verify (3 iterations, take median)
  const tPrep = performance.now();
  if (ex.prepare_pk() !== 1) throw new Error("prepare_pk failed");
  const prepMs = performance.now() - tPrep;
  const vwTimes = [];
  for (let i = 0; i < 3; i++) {
    const tVw = performance.now();
    const ok = ex.verify(1);
    vwTimes.push(performance.now() - tVw);
    if (ok !== 1) throw new Error("warm verify failed");
  }
  vwTimes.sort((a, b) => a - b);
  console.log(`  prepare_pk : ${prepMs.toFixed(2)} ms`);
  console.log(`  verify warm: ${vwTimes[1].toFixed(2)} ms (median of 3: [${vwTimes.map(x => x.toFixed(2)).join(", ")}])`);

  // Tamper rejection check
  const badSig = sig.slice();
  badSig[badSig.length - 12] ^= 0x01;
  writeBytes(5, badSig);
  const tRej = performance.now();
  const rejOk = ex.verify(1);
  const rejMs = performance.now() - tRej;
  if (rejOk !== 0) throw new Error("tampered sig was NOT rejected in WASM!");
  console.log(`  tamper rej : REJECTED in ${rejMs.toFixed(3)} ms | meta=${JSON.stringify(readMeta())}`);
}

console.log("\nALL WASM NODE.JS V8 TESTS PASSED!");
