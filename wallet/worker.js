// Web Worker hosting the compiled Rust -> wasm32 HumbertSign-2D v2 binary.
// Zero external JS dependencies. All cryptographic ops run inside WebAssembly.

let wasm = null;
let ex = null;
let hasPrecomp = false;
let precompNonce = null;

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
  if (raw.length === 0) return {};
  return JSON.parse(new TextDecoder().decode(raw));
}

async function initWasm(wasmUrl) {
  const resp = await fetch(wasmUrl);
  if (!resp.ok) {
    throw new Error(`Failed to fetch ${wasmUrl}: HTTP ${resp.status}`);
  }
  const bytes = await resp.arrayBuffer();
  const res = await WebAssembly.instantiate(bytes, {});
  wasm = res.instance;
  ex = wasm.exports;

  const t0 = performance.now();
  const ok = ex.init_ctx();
  const initMs = performance.now() - t0;
  if (ok !== 1) throw new Error("WASM init_ctx() returned non-1");

  return {
    wasmBytes: bytes.byteLength,
    initMs,
    exports: Object.keys(ex).filter((k) => typeof ex[k] === "function"),
  };
}

function doPrecompute(nonceBytes) {
  if (!ex) return null;
  writeBuf(1, nonceBytes);
  const t0 = performance.now();
  const ok = ex.precompute_commit();
  const ms = performance.now() - t0;
  if (ok === 1) {
    hasPrecomp = true;
    precompNonce = new Uint8Array(nonceBytes);
    return { ok: true, precompMs: ms, meta: readMeta() };
  }
  return { ok: false, precompMs: ms };
}

self.addEventListener("message", async (ev) => {
  const { id, cmd, payload } = ev.data;
  try {
    if (cmd === "init") {
      const info = await initWasm(payload.wasmUrl);
      self.postMessage({ id, ok: true, result: info });
      return;
    }

    if (!ex) throw new Error("WASM engine is not initialized");

    if (cmd === "keygen") {
      const seed = new Uint8Array(payload.seed);
      writeBuf(0, seed);
      const t0 = performance.now();
      const slot = ex.keygen();
      const ms = performance.now() - t0;
      const pk = readOut(0);
      const meta = readMeta();
      self.postMessage(
        { id, ok: true, result: { slot, pk, ms, meta } },
        [pk.buffer]
      );
      return;
    }

    if (cmd === "derive_hd_pub") {
      const pk = new Uint8Array(payload.pk);
      const cc = new Uint8Array(payload.chainCode);
      writeBuf(2, pk);
      writeBuf(3, cc);
      const t0 = performance.now();
      const len = ex.derive_hd_pub(payload.index >>> 0);
      const ms = performance.now() - t0;
      if (len !== 68) throw new Error(`derive_hd_pub failed (${len})`);
      const childPk = readOut(2);
      self.postMessage(
        { id, ok: true, result: { childPk, ms, index: payload.index >>> 0 } },
        [childPk.buffer]
      );
      return;
    }

    if (cmd === "precompute_commit") {
      const nonce = new Uint8Array(payload.nonce);
      const r = doPrecompute(nonce);
      self.postMessage({ id, ok: true, result: r });
      return;
    }

    if (cmd === "sign_tx") {
      const msg = new Uint8Array(payload.msg);
      const nonce = new Uint8Array(payload.nonce);
      const usePrecomp = payload.usePrecomp && hasPrecomp ? 1 : 0;
      if (usePrecomp) {
        hasPrecomp = false;
      }
      writeBuf(1, nonce);
      writeBuf(4, msg);
      const t0 = performance.now();
      const sigLen = ex.sign_tx(payload.slot >>> 0, usePrecomp);
      const ms = performance.now() - t0;
      if (sigLen <= 0) throw new Error(`sign_tx failed (${sigLen})`);
      const sig = readOut(1);
      const meta = readMeta();
      self.postMessage(
        { id, ok: true, result: { sig, ms, meta } },
        [sig.buffer]
      );
      return;
    }

    if (cmd === "verify_tx") {
      const pk = new Uint8Array(payload.pk);
      const msg = new Uint8Array(payload.msg);
      const sig = new Uint8Array(payload.sig);
      const cachedSlot = Number.isInteger(payload.cachedSlot) ? payload.cachedSlot : -1;
      writeBuf(2, pk);
      writeBuf(4, msg);
      writeBuf(5, sig);
      const t0 = performance.now();
      const ok = ex.verify_tx(cachedSlot);
      const ms = performance.now() - t0;
      const meta = readMeta();
      self.postMessage({
        id,
        ok: true,
        result: { valid: ok === 1, ms, meta },
      });
      return;
    }

    throw new Error(`Unknown worker command: ${cmd}`);
  } catch (err) {
    self.postMessage({
      id,
      ok: false,
      error: err instanceof Error ? err.message : String(err),
    });
  }
});
