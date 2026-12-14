(() => {
  "use strict";

  const PROFILES = {
    1: { id: 1, name: "P208_C3", pkBytes: 1421, sigBytes: 2640, hPk: 104, hSig: 215, eVer: 125 },
    2: { id: 2, name: "P251_C5", pkBytes: 1445, sigBytes: 2681, hPk: 128, hSig: 256, eVer: 147 },
  };
  const SLH_HYBRID_SIG_BYTES = 2420 + 7856; // 10,276 B (ML-DSA-44 + SLH-DSA-128s raw)
  const MAX_FILE_BYTES = 4 * 1024 * 1024;   // 4 MiB guard for responsive browser memory

  const enc = new TextEncoder();
  const worker = new Worker("./worker.js");
  const pending = new Map();
  let reqCounter = 0;

  worker.onmessage = (ev) => {
    const { id, ok, result, error } = ev.data;
    const entry = pending.get(id);
    if (!entry) return;
    pending.delete(id);
    if (ok) entry.resolve(result);
    else entry.reject(new Error(error));
  };

  worker.onerror = (ev) => {
    setStatus("err", "WASM WORKER ERROR", ev.message || "Unexpected WebAssembly worker failure.");
  };

  function rpc(cmd, payload) {
    const id = ++reqCounter;
    const { promise, resolve, reject } = Promise.withResolvers
      ? Promise.withResolvers()
      : (() => {
          let res, rej;
          const p = new Promise((r, j) => { res = r; rej = j; });
          return { promise: p, resolve: res, reject: rej };
        })();
    pending.set(id, { resolve, reject });
    worker.postMessage({ id, cmd, payload });
    return promise;
  }

  function random32() {
    const buf = new Uint8Array(32);
    crypto.getRandomValues(buf);
    return buf;
  }

  function toHex(u8, maxBytes = 64) {
    const slice = u8.length > maxBytes ? u8.subarray(0, maxBytes) : u8;
    let out = "";
    for (let i = 0; i < slice.length; i++) {
      out += slice[i].toString(16).padStart(2, "0");
    }
    return u8.length > maxBytes ? `${out}... (+${u8.length - maxBytes} B)` : out;
  }

  function downloadBytes(bytes, filename) {
    const blob = new Blob([bytes], { type: "application/octet-stream" });
    const url = URL.createObjectURL(blob);
    const a = document.createElement("a");
    a.href = url;
    a.download = filename;
    document.body.appendChild(a);
    a.click();
    a.remove();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
  }

  function makeSampleFirmware() {
    const out = new Uint8Array(4124);
    const hdr = enc.encode("HYB2-FW-IMAGE\0v2.4.0\0TARGET=ARM64-BOOT\0");
    out.set(hdr, 0);
    // Deterministic pseudo-binary payload (matches repeatable firmware demo)
    let x = 0x9e3779b9;
    for (let i = hdr.length; i < out.length; i++) {
      x = Math.imul(x ^ (x >>> 15), 0x85ebca6b) >>> 0;
      x = (x + 0xc2b2ae35) >>> 0;
      out[i] = (x >>> 24) & 0xff;
    }
    return out;
  }

  // DOM refs
  const btnTheme = document.getElementById("theme-toggle");
  const btnP208 = document.getElementById("prof-p208");
  const btnP251 = document.getElementById("prof-p251");
  const btnKeygen = document.getElementById("btn-keygen");
  const btnSign = document.getElementById("btn-sign");
  const btnVerifyCold = document.getElementById("btn-verify-cold");
  const btnVerifyWarm = document.getElementById("btn-verify-warm");
  const btnSampleFw = document.getElementById("btn-sample-fw");
  const btnClearFile = document.getElementById("btn-clear-file");
  const btnFlipMsg = document.getElementById("btn-flip-msg");
  const btnFlipMldsa = document.getElementById("btn-flip-mldsa");
  const btnFlipHumbert = document.getElementById("btn-flip-humbert");
  const btnResetTamper = document.getElementById("btn-reset-tamper");
  const btnDlPk = document.getElementById("btn-dl-pk");
  const btnDlSig = document.getElementById("btn-dl-sig");
  const btnDlPayload = document.getElementById("btn-dl-payload");
  const btnCopyCli = document.getElementById("btn-copy-cli");

  const ctxInput = document.getElementById("ctx-input");
  const msgInput = document.getElementById("msg-input");
  const fileInput = document.getElementById("file-input");
  const dropzone = document.getElementById("dropzone");
  const payloadBadge = document.getElementById("payload-badge");
  const enginePill = document.getElementById("engine-pill");

  const statusBox = document.getElementById("status-box");
  const statusTitle = document.getElementById("status-title");
  const statusSub = document.getElementById("status-sub");

  const kvProfile = document.getElementById("kv-profile");
  const kvSizes = document.getElementById("kv-sizes");
  const kvSignMs = document.getElementById("kv-sign-ms");
  const kvVerifyMs = document.getElementById("kv-verify-ms");
  const pkHexEl = document.getElementById("pk-hex");
  const sigHexEl = document.getElementById("sig-hex");
  const cliCmdEl = document.getElementById("cli-cmd");

  const barHybridLabel = document.getElementById("bar-hybrid-label");
  const barHybridBytes = document.getElementById("bar-hybrid-bytes");
  const barSegHdr = document.getElementById("bar-seg-hdr");
  const barSegMldsa = document.getElementById("bar-seg-mldsa");
  const barSegHumbert = document.getElementById("bar-seg-humbert");
  const barRatioNote = document.getElementById("bar-ratio-note");

  // App state
  const state = {
    profileId: 1,
    busy: false,
    slot: null,
    pk: null,
    sig: null,
    activeSig: null,
    fileBytes: null,
    fileName: null,
    tamperedMsg: null,
  };

  function setStatus(kind, title, sub) {
    statusBox.className = `status-box${kind ? ` ${kind}` : ""}`;
    statusTitle.textContent = title;
    statusSub.textContent = sub;
  }

  function setBusy(busy) {
    state.busy = busy;
    const hasKey = state.pk !== null;
    const hasSig = state.sig !== null;
    btnP208.disabled = busy;
    btnP251.disabled = busy;
    btnKeygen.disabled = busy;
    btnSign.disabled = busy || !hasKey;
    btnVerifyCold.disabled = busy || !hasSig;
    btnVerifyWarm.disabled = busy || !hasSig;
    btnFlipMsg.disabled = busy || !hasSig;
    btnFlipMldsa.disabled = busy || !hasSig;
    btnFlipHumbert.disabled = busy || !hasSig;
    btnResetTamper.disabled = busy || !hasSig;
    btnDlPk.disabled = !hasKey;
    btnDlSig.disabled = !hasSig;
    btnDlPayload.disabled = !hasSig;
  }

  function currentPayloadBytes() {
    if (state.tamperedMsg) return state.tamperedMsg;
    if (state.fileBytes) return state.fileBytes;
    return enc.encode(msgInput.value);
  }

  function currentPayloadName() {
    return state.fileName ? state.fileName : "message.bin";
  }

  function updatePayloadUI() {
    if (state.fileBytes) {
      payloadBadge.textContent = `Binary: ${state.fileName} (${state.fileBytes.length.toLocaleString()} B)`;
      btnClearFile.hidden = false;
    } else {
      const len = enc.encode(msgInput.value).length;
      payloadBadge.textContent = `UTF-8 Text (${len.toLocaleString()} B)`;
      btnClearFile.hidden = true;
    }
    updateCliSnippet();
  }

  function updateWireBars() {
    const p = PROFILES[state.profileId];
    const ratio = (SLH_HYBRID_SIG_BYTES / p.sigBytes).toFixed(2);
    const saved = SLH_HYBRID_SIG_BYTES - p.sigBytes;
    barHybridLabel.textContent = `HybridSign-v2 ${p.name} (ML-DSA-44 + HumbertSign-2D v4)`;
    barHybridBytes.textContent = `${p.sigBytes.toLocaleString()} B (${ratio}× smaller)`;
    barSegHdr.style.inlineSize = `${(5 / SLH_HYBRID_SIG_BYTES) * 100}%`;
    barSegMldsa.style.inlineSize = `${(2420 / SLH_HYBRID_SIG_BYTES) * 100}%`;
    barSegHumbert.style.inlineSize = `${(p.hSig / SLH_HYBRID_SIG_BYTES) * 100}%`;
    barRatioNote.textContent = `Saves ${saved.toLocaleString()} B per signature vs. ML-DSA-44 + SLH-DSA-128s (10,276 B).`;
  }

  function updateCliSnippet() {
    const p = PROFILES[state.profileId];
    const profSlug = p.id === 1 ? "p208" : "p251";
    const ctxVal = ctxInput.value || "firmware-v1";
    const safeCtx = ctxVal.replace(/"/g, '\\"');
    const fname = currentPayloadName();
    cliCmdEl.textContent =
      `# Verify the exact files downloaded from this browser in native Rust CLI:\n` +
      `cd pqc_v7/track_z20_ct_unbiased_v4_signer\n` +
      `cargo run --release --bin humbert-hybrid -- verify \\\n` +
      `  --pk hybrid_${profSlug}.pk --sig hybrid_${profSlug}.sig \\\n` +
      `  --in "${fname}" --ctx "${safeCtx}"`;
  }

  async function initAndKeygen(profileId) {
    state.profileId = profileId;
    btnP208.setAttribute("aria-pressed", String(profileId === 1));
    btnP251.setAttribute("aria-pressed", String(profileId === 2));
    updateWireBars();
    updateCliSnippet();

    setBusy(true);
    enginePill.textContent = "WASM: Initializing...";
    enginePill.className = "pill pill-warn";
    setStatus("", `INITIALIZING ${PROFILES[profileId].name}...`, "Loading 264 KiB gzip hardened Z20 Rust WebAssembly module and generating fresh 2-step keypair.");

    try {
      const initRes = await rpc("init", {
        wasmUrl: new URL("./humbert_hybrid_v2.wasm", window.location.href).href,
        profileId,
      });
      const kgRes = await rpc("keygen", { profileId, seed: random32() });
      state.slot = kgRes.slot;
      state.pk = kgRes.pk;
      state.sig = null;
      state.activeSig = null;
      state.tamperedMsg = null;

      const p = PROFILES[profileId];
      kvProfile.textContent = `${p.name} (e_ver = ${p.eVer})`;
      kvSizes.textContent = `pk ${state.pk.length} B · sig ${p.sigBytes} B`;
      kvSignMs.textContent = `KeyGen ${kgRes.ms.toFixed(1)} ms`;
      kvVerifyMs.textContent = `PreparePk ${kgRes.prepMs.toFixed(1)} ms`;
      pkHexEl.textContent = `HYB2 PK (${state.pk.length} B): ${toHex(state.pk, 48)}`;
      sigHexEl.textContent = "Click 'Sign with HybridSign-v2' to produce a real ML-DSA-44 + HumbertSign-2D v4 signature.";

      enginePill.textContent = `WASM Ready · ${p.name}`;
      enginePill.className = "pill pill-ok";
      setStatus(
        "ok",
        `READY · ${p.name} KEYPAIR GENERATED (${kgRes.ms.toFixed(1)} ms)`,
        `WASM init ${initRes.ms.toFixed(1)} ms · Public key ${state.pk.length} B (header HYB2 + 1,312 B ML-DSA-44 + ${p.hPk} B Humbert-v4).`,
      );
    } catch (err) {
      enginePill.textContent = "WASM Error";
      enginePill.className = "pill pill-err";
      setStatus("err", "INITIALIZATION FAILED", err.message);
    } finally {
      setBusy(false);
    }
  }

  async function runSign() {
    if (state.slot === null || !state.pk) return;
    state.tamperedMsg = null;
    const msg = currentPayloadBytes();
    const ctx = enc.encode(ctxInput.value);
    const p = PROFILES[state.profileId];

    setBusy(true);
    setStatus("", `SIGNING ${msg.length.toLocaleString()} B WITH ${p.name}...`, "Running 8D Klein-GPV HumbertSign-2D v4 (inner) + FIPS 204 ML-DSA-44 (outer) in WebAssembly Worker.");

    try {
      const res = await rpc("sign", {
        profileId: state.profileId,
        slot: state.slot,
        nonce: random32(),
        pk: state.pk,
        ctx,
        msg,
      });
      state.sig = res.sig;
      state.activeSig = res.sig.slice();

      kvSignMs.textContent = `${res.signMs.toFixed(1)} ms (${res.meta.gpv_tries} GPV tries)`;
      kvVerifyMs.textContent = `Cold ${res.coldMs.toFixed(1)} ms · Warm ${res.warmMs.toFixed(1)} ms`;
      sigHexEl.textContent =
        `HYB2 SIG (${state.sig.length} B = 5 B hdr + 2,420 B ML-DSA-44 + ${p.hSig} B Humbert-v4):\n` +
        toHex(state.sig, 72);

      if (res.coldOk && res.warmOk) {
        setStatus(
          "ok",
          `VALID HYBRID SIGNATURE · ${state.sig.length.toLocaleString()} B`,
          `Signed in ${res.signMs.toFixed(1)} ms (e_ver=${res.meta.e_ver}, ${res.meta.gpv_tries} GPV tries) · Cold Verify ${res.coldMs.toFixed(1)} ms · Warm Verify ${res.warmMs.toFixed(1)} ms.`,
        );
      } else {
        setStatus("err", "SELF-CHECK FAILED", "Signature did not verify on self-check.");
      }
    } catch (err) {
      setStatus("err", "SIGNING FAILED", err.message);
    } finally {
      setBusy(false);
    }
  }

  async function runVerify(warm, label = null) {
    if (!state.pk || !state.activeSig) return;
    const msg = currentPayloadBytes();
    const ctx = enc.encode(ctxInput.value);

    setBusy(true);
    try {
      const res = await rpc("verify", {
        profileId: state.profileId,
        pk: state.pk,
        ctx,
        msg,
        sig: state.activeSig,
        warm,
      });
      if (res.valid) {
        kvVerifyMs.textContent = `${warm ? "Warm" : "Cold"} ${res.ms.toFixed(2)} ms (VALID)`;
        setStatus(
          "ok",
          `VALID (${warm ? "WARM" : "COLD"} VERIFY · ${res.ms.toFixed(2)} ms)`,
          `Both outer FIPS 204 ML-DSA-44 AND inner HumbertSign-2D v4 (e_ver=${res.meta.e_ver}) passed inside WebAssembly.`,
        );
      } else {
        kvVerifyMs.textContent = `REJECTED in ${res.ms.toFixed(3)} ms`;
        setStatus(
          "err",
          `REJECTED IN ${res.ms.toFixed(3)} ms${label ? ` (${label})` : ""}`,
          `WASM Verifier returned: "${res.meta.error || "verification failed"}" — outer ML-DSA-44 stops invalid/tampered packets before isogeny math runs.`,
        );
      }
    } catch (err) {
      setStatus("err", "VERIFY ERROR", err.message);
    } finally {
      setBusy(false);
    }
  }

  async function handleFile(file) {
    if (!file) return;
    if (file.size > MAX_FILE_BYTES) {
      setStatus("err", "FILE TOO LARGE FOR DEMO", `Please pick a file <= 4 MiB (selected ${(file.size / 1048576).toFixed(2)} MiB).`);
      return;
    }
    const buf = new Uint8Array(await file.arrayBuffer());
    state.fileBytes = buf;
    state.fileName = file.name;
    state.tamperedMsg = null;
    updatePayloadUI();
    setStatus("", `LOADED ${file.name} (${buf.length.toLocaleString()} B)`, "Click 'Sign with HybridSign-v2' to sign the raw bytes in WebAssembly.");
  }

  // Event listeners
  btnTheme.addEventListener("click", () => {
    const isLight = document.documentElement.dataset.theme === "light";
    document.documentElement.dataset.theme = isLight ? "dark" : "light";
    btnTheme.textContent = isLight ? "Light mode" : "Dark mode";
  });

  btnP208.addEventListener("click", () => initAndKeygen(1));
  btnP251.addEventListener("click", () => initAndKeygen(2));
  btnKeygen.addEventListener("click", () => initAndKeygen(state.profileId));
  btnSign.addEventListener("click", runSign);
  btnVerifyCold.addEventListener("click", () => runVerify(false));
  btnVerifyWarm.addEventListener("click", () => runVerify(true));

  btnSampleFw.addEventListener("click", () => {
    state.fileBytes = makeSampleFirmware();
    state.fileName = "sample_firmware.bin";
    state.tamperedMsg = null;
    updatePayloadUI();
    setStatus("", "LOADED 4,124 B SAMPLE FIRMWARE", "Click 'Sign with HybridSign-v2' to sign this binary firmware blob.");
  });

  btnClearFile.addEventListener("click", () => {
    state.fileBytes = null;
    state.fileName = null;
    state.tamperedMsg = null;
    fileInput.value = "";
    updatePayloadUI();
  });

  msgInput.addEventListener("input", () => {
    state.tamperedMsg = null;
    if (!state.fileBytes) updatePayloadUI();
  });
  ctxInput.addEventListener("input", updateCliSnippet);

  fileInput.addEventListener("change", () => handleFile(fileInput.files?.[0]));

  dropzone.addEventListener("dragover", (e) => {
    e.preventDefault();
    dropzone.classList.add("dragover");
  });
  dropzone.addEventListener("dragleave", () => dropzone.classList.remove("dragover"));
  dropzone.addEventListener("drop", (e) => {
    e.preventDefault();
    dropzone.classList.remove("dragover");
    handleFile(e.dataTransfer?.files?.[0]);
  });

  // Live 1-bit tamper tests
  btnFlipMsg.addEventListener("click", () => {
    if (!state.sig) return;
    state.activeSig = state.sig.slice();
    const base = state.fileBytes ? state.fileBytes.slice() : enc.encode(msgInput.value);
    if (base.length === 0) {
      state.tamperedMsg = new Uint8Array([0x01]);
    } else {
      base[0] ^= 0x01;
      state.tamperedMsg = base;
    }
    runVerify(true, "1-bit Payload Tamper");
  });

  btnFlipMldsa.addEventListener("click", () => {
    if (!state.sig) return;
    state.tamperedMsg = null;
    state.activeSig = state.sig.slice();
    state.activeSig[42] ^= 0x01; // inside outer ML-DSA-44 signature (bytes 5..2424)
    runVerify(true, "1-bit Outer ML-DSA-44 Tamper");
  });

  btnFlipHumbert.addEventListener("click", () => {
    if (!state.sig) return;
    state.tamperedMsg = null;
    state.activeSig = state.sig.slice();
    state.activeSig[state.activeSig.length - 12] ^= 0x01; // inside inner HumbertSign-2D v4
    runVerify(true, "1-bit Inner Humbert-v4 Tamper");
  });

  btnResetTamper.addEventListener("click", () => {
    if (!state.sig) return;
    state.tamperedMsg = null;
    state.activeSig = state.sig.slice();
    runVerify(true);
  });

  // Downloads
  btnDlPk.addEventListener("click", () => {
    if (!state.pk) return;
    const slug = state.profileId === 1 ? "p208" : "p251";
    downloadBytes(state.pk, `hybrid_${slug}.pk`);
  });

  btnDlSig.addEventListener("click", () => {
    if (!state.sig) return;
    const slug = state.profileId === 1 ? "p208" : "p251";
    downloadBytes(state.sig, `hybrid_${slug}.sig`);
  });

  btnDlPayload.addEventListener("click", () => {
    const base = state.fileBytes ? state.fileBytes : enc.encode(msgInput.value);
    downloadBytes(base, currentPayloadName());
  });

  btnCopyCli.addEventListener("click", () => {
    navigator.clipboard?.writeText(cliCmdEl.textContent).then(() => {
      btnCopyCli.textContent = "Copied";
      setTimeout(() => { btnCopyCli.textContent = "Copy CLI Command"; }, 1400);
    });
  });

  // Boot
  updatePayloadUI();
  updateWireBars();
  initAndKeygen(1);
})();
