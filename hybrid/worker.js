"use strict";

let ex = null;
const td = new TextDecoder();

function writeFixed32(kind, u8) {
  ex.in_clear(kind);
  for (let i = 0; i < 32; i++) {
    ex.in_set_byte(kind, i, u8[i]);
  }
}

function writeBytes(kind, u8) {
  ex.in_clear(kind);
  for (let i = 0; i < u8.length; i++) {
    ex.in_push_byte(kind, u8[i]);
  }
}

function readOut(kind) {
  const ptr = ex.out_ptr(kind);
  const len = ex.out_len(kind);
  return new Uint8Array(ex.memory.buffer, ptr, len).slice();
}

function readMeta() {
  return JSON.parse(td.decode(readOut(2)));
}

async function ensureLoaded(wasmUrl) {
  if (ex) return;
  const resp = await fetch(wasmUrl);
  if (!resp.ok) {
    throw new Error(`Failed to fetch WASM (${resp.status} ${resp.statusText})`);
  }
  const bytes = await resp.arrayBuffer();
  const { instance } = await WebAssembly.instantiate(bytes, {});
  ex = instance.exports;
  return bytes.byteLength;
}

self.onmessage = async (ev) => {
  const { id, cmd, payload } = ev.data;
  try {
    if (cmd === "init") {
      const t0 = performance.now();
      const wasmBytes = await ensureLoaded(payload.wasmUrl);
      const rc = ex.init_profile(payload.profileId);
      const ms = performance.now() - t0;
      if (rc !== 1) throw new Error(`init_profile(${payload.profileId}) failed (${rc})`);
      self.postMessage({ id, ok: true, result: { ms, wasmBytes, meta: readMeta() } });
      return;
    }

    if (cmd === "keygen") {
      const rcProf = ex.init_profile(payload.profileId);
      if (rcProf !== 1) throw new Error(`init_profile(${payload.profileId}) failed`);
      writeFixed32(0, payload.seed);
      const t0 = performance.now();
      const slot = ex.keygen();
      const ms = performance.now() - t0;
      if (slot < 0) throw new Error(`keygen failed (${slot})`);
      const pk = readOut(0);
      const meta = readMeta();
      // Immediately prepare public key so warm verification benchmarks are ready
      writeBytes(2, pk);
      const tPrep = performance.now();
      const prepRc = ex.prepare_pk();
      const prepMs = performance.now() - tPrep;
      self.postMessage(
        { id, ok: true, result: { slot, ms, prepMs, prepOk: prepRc === 1, pk, meta } },
        [pk.buffer],
      );
      return;
    }

    if (cmd === "sign") {
      ex.init_profile(payload.profileId);
      writeFixed32(1, payload.nonce);
      writeBytes(3, payload.ctx);
      writeBytes(4, payload.msg);
      const t0 = performance.now();
      const sigLen = ex.sign(payload.slot, 0);
      const signMs = performance.now() - t0;
      if (sigLen <= 0) throw new Error(`sign failed (${sigLen})`);
      const sig = readOut(1);
      const meta = readMeta();

      // Run both Cold & Warm verification right after signing for real measured latency
      writeBytes(2, payload.pk);
      writeBytes(3, payload.ctx);
      writeBytes(4, payload.msg);
      writeBytes(5, sig);
      const tCold = performance.now();
      const coldOk = ex.verify(0) === 1;
      const coldMs = performance.now() - tCold;

      const tWarm = performance.now();
      const warmOk = ex.verify(1) === 1;
      const warmMs = performance.now() - tWarm;

      self.postMessage(
        { id, ok: true, result: { signMs, coldMs, warmMs, coldOk, warmOk, sig, meta } },
        [sig.buffer],
      );
      return;
    }

    if (cmd === "verify") {
      ex.init_profile(payload.profileId);
      writeBytes(2, payload.pk);
      writeBytes(3, payload.ctx);
      writeBytes(4, payload.msg);
      writeBytes(5, payload.sig);
      const t0 = performance.now();
      const ok = ex.verify(payload.warm ? 1 : 0) === 1;
      const ms = performance.now() - t0;
      const meta = readMeta();
      self.postMessage({ id, ok: true, result: { valid: ok, ms, meta } });
      return;
    }

    throw new Error(`Unknown command: ${cmd}`);
  } catch (err) {
    self.postMessage({ id, ok: false, error: err instanceof Error ? err.message : String(err) });
  }
};
