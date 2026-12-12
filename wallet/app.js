import { QR } from "./qr.js";

(() => {
  "use strict";

  // =========================================================================
  // 1. THEME TOGGLE (Modern Web Guidance: dark-mode-toggle)
  // =========================================================================
  const metaColorScheme = document.querySelector('meta[name="color-scheme"]');
  const themeBtn = document.getElementById("theme-toggle");
  const darkMql = window.matchMedia("(prefers-color-scheme: dark)");

  function getStoredTheme() {
    try {
      const v = localStorage.getItem("color-scheme");
      return v === "light" || v === "dark" ? v : null;
    } catch {
      return null;
    }
  }

  function applyColorScheme(val) {
    metaColorScheme.content = val ?? "light dark";
  }

  themeBtn.addEventListener("click", () => {
    const sysScheme = darkMql.matches ? "dark" : "light";
    const current = getStoredTheme() ?? sysScheme;
    const target = current === "dark" ? "light" : "dark";
    try {
      if (target === sysScheme) {
        localStorage.removeItem("color-scheme");
        applyColorScheme(null);
      } else {
        localStorage.setItem("color-scheme", target);
        applyColorScheme(target);
      }
    } catch {
      applyColorScheme(target);
    }
  });

  window.addEventListener("storage", (e) => {
    if (e.key === "color-scheme") {
      applyColorScheme(getStoredTheme());
    }
  });

  // =========================================================================
  // 2. CRYPTOGRAPHIC ENCODING HELPERS
  // =========================================================================
  const BECH32_CHARS = "qpzry9x8gf2tvdw0s3jn54khce6mua7l";
  const textEncoder = new TextEncoder();

  function toHex(bytes) {
    let s = "";
    for (let i = 0; i < bytes.length; i++) {
      s += bytes[i].toString(16).padStart(2, "0");
    }
    return s;
  }

  function randomBytes(n) {
    const out = new Uint8Array(n);
    crypto.getRandomValues(out);
    return out;
  }

  async function sha256(bytes) {
    const buf = await crypto.subtle.digest("SHA-256", bytes);
    return new Uint8Array(buf);
  }

  async function addressFromPk(pkBytes) {
    const digest = await sha256(pkBytes);
    // Encode 20 bytes (160 bits) -> 32 base32 chars
    let acc = 0;
    let bits = 0;
    let out = "h5q1";
    for (let i = 0; i < 20; i++) {
      acc = (acc << 8) | digest[i];
      bits += 8;
      while (bits >= 5) {
        bits -= 5;
        out += BECH32_CHARS[(acc >>> bits) & 31];
      }
    }
    if (bits > 0) {
      out += BECH32_CHARS[(acc << (5 - bits)) & 31];
    }
    return out;
  }

  function shortAddr(addr) {
    if (!addr || addr.length <= 18) return addr;
    return `${addr.slice(0, 11)}...${addr.slice(-6)}`;
  }

  function encodeTxMessage(tx) {
    const canonical = `H5TX|v2|from=${tx.from}|to=${tx.to}|amt=${tx.amountStr}|seq=${tx.seq}|memo=${tx.memo}`;
    return textEncoder.encode(canonical);
  }

  // =========================================================================
  // 3. WEB WORKER RPC CLIENT
  // =========================================================================
  const worker = new Worker("./worker.js", { type: "module" });
  let nextMsgId = 1;
  const pending = new Map();
  let busyOps = 0;

  const statusPillEl = document.getElementById("wasm-status");
  const statusTextEl = document.getElementById("wasm-status-text");

  function setEngineStatus(kind, text) {
    statusPillEl.className = `wasm-status-pill ${kind}`;
    statusTextEl.textContent = text;
  }

  worker.addEventListener("message", (ev) => {
    const { id, ok, result, error } = ev.data;
    const entry = pending.get(id);
    if (!entry) return;
    pending.delete(id);
    if (ok) entry.resolve(result);
    else entry.reject(new Error(error));
  });

  worker.addEventListener("error", (err) => {
    setEngineStatus("error", `Worker error: ${err.message}`);
  });

  function rpc(cmd, payload = {}, statusLabel = null) {
    const id = nextMsgId++;
    const p = new Promise((resolve, reject) => {
      pending.set(id, { resolve, reject });
    });
    if (statusLabel) {
      busyOps++;
      setEngineStatus("busy", statusLabel);
    }
    worker.postMessage({ id, cmd, payload });
    return p.finally(() => {
      if (statusLabel) {
        busyOps = Math.max(0, busyOps - 1);
        if (busyOps === 0) {
          setEngineStatus("ready", "Rust-WASM Worker Ready");
        }
      }
    });
  }

  // =========================================================================
  // 4. APPLICATION STATE
  // =========================================================================
  const state = {
    wasmReady: false,
    faucetSlot: null,
    faucetAddr: "",
    faucetPk: null,
    activeWallet: null, // { slot, pk, addr, chainCode, balance, hdChildren: [] }
    blocks: [],
    selectedBlockHeight: null,
    inspectedWire: null, // Uint8Array(207): pk68 || sig139
    pristineWire: null,
    txSeq: 1,
    precompTimer: null,
    precompReady: false,
    precompInFlight: false,
  };

  // DOM References
  const telWasmSize = document.getElementById("tel-wasm-size");
  const telInitMs = document.getElementById("tel-init-ms");
  const telKgMs = document.getElementById("tel-kg-ms");
  const telSignMs = document.getElementById("tel-sign-ms");
  const telVerifyMs = document.getElementById("tel-verify-ms");

  const walletQrCanvas = document.getElementById("wallet-qr-canvas");
  const walletQrMeta = document.getElementById("wallet-qr-meta");
  const walletBalanceEl = document.getElementById("wallet-balance");
  const walletAddrEl = document.getElementById("wallet-address");
  const walletPkEl = document.getElementById("wallet-pk-hex");
  const createWalletBtn = document.getElementById("create-wallet-btn");
  const faucetBtn = document.getElementById("faucet-btn");
  const copyAddrBtn = document.getElementById("copy-addr-btn");
  const copyPkBtn = document.getElementById("copy-pk-btn");
  const deriveHdBtn = document.getElementById("derive-hd-btn");
  const hdListEl = document.getElementById("hd-list");

  const sendTxForm = document.getElementById("send-tx-form");
  const txToInput = document.getElementById("tx-to");
  const txToErr = document.getElementById("tx-to-err");
  const txAmountInput = document.getElementById("tx-amount");
  const txAmountErr = document.getElementById("tx-amount-err");
  const txMemoInput = document.getElementById("tx-memo");
  const recipientChipsEl = document.getElementById("recipient-chips");
  const precompStatusEl = document.getElementById("precomp-status");
  const signBroadcastBtn = document.getElementById("sign-broadcast-btn");

  const chainHeightTag = document.getElementById("chain-height-tag");
  const blockFeedEl = document.getElementById("block-feed");
  const inspectorTxidTag = document.getElementById("inspector-txid-tag");
  const verdictBanner = document.getElementById("verdict-banner");
  const verdictBadge = document.getElementById("verdict-badge");
  const verdictDetail = document.getElementById("verdict-detail");
  const verdictTiming = document.getElementById("verdict-timing");
  const insAmount = document.getElementById("ins-amount");
  const insWeight = document.getElementById("ins-weight");
  const insFrom = document.getElementById("ins-from");
  const insTo = document.getElementById("ins-to");
  const insBlockhash = document.getElementById("ins-blockhash");
  const insMemo = document.getElementById("ins-memo");
  const txQrCanvas = document.getElementById("tx-qr-canvas");
  const txQrMeta = document.getElementById("tx-qr-meta");
  const verifyWasmBtn = document.getElementById("verify-wasm-btn");
  const flipBitBtn = document.getElementById("flip-bit-btn");
  const restoreTxBtn = document.getElementById("restore-tx-btn");
  const copyTxBtn = document.getElementById("copy-tx-btn");
  const wireHexGrid = document.getElementById("wire-hex-grid");
  const scaleBarsEl = document.getElementById("scale-bars");

  // =========================================================================
  // 5. RENDERING FUNCTIONS
  // =========================================================================
  function renderScaleBars() {
    const schemes = [
      { name: "HumbertSign-2D v2", sub: "68 + 139 = 207 B/tx", kb1000: 207, label: "207 KB (1.0×)", cls: "ok" },
      { name: "SQIsign R2 (NIST L1)", sub: "65 + 148 = 213 B/tx", kb1000: 213, label: "213 KB (1.03×)", cls: "accent" },
      { name: "ML-DSA-44 (FIPS 204)", sub: "1,312 + 2,420 = 3,732 B/tx", kb1000: 3732, label: "3.73 MB (18×)", cls: "warn" },
      { name: "SLH-DSA-128s (FIPS 205)", sub: "32 + 7,856 = 7,888 B/tx", kb1000: 7888, label: "7.89 MB (38×)", cls: "err" },
    ];
    const maxKb = 7888;
    const rows = schemes.map((s) => {
      const row = document.createElement("div");
      row.className = "scale-row";

      const left = document.createElement("div");
      const n = document.createElement("div");
      n.className = "scale-name";
      n.textContent = s.name;
      const sub = document.createElement("div");
      sub.className = "scale-sub";
      sub.textContent = s.sub;
      left.append(n, sub);

      const rail = document.createElement("div");
      rail.className = "bar-rail";
      const fill = document.createElement("div");
      fill.className = `bar-fill ${s.cls}`;
      const w = Math.max(1.8, (s.kb1000 / maxKb) * 100);
      fill.style.inlineSize = `${w.toFixed(2)}%`;
      rail.appendChild(fill);

      const stat = document.createElement("div");
      stat.className = "scale-stat";
      stat.textContent = s.label;

      row.append(left, rail, stat);
      return row;
    });
    scaleBarsEl.replaceChildren(...rows);
  }

  function renderWallet() {
    const w = state.activeWallet;
    if (!w) return;
    walletBalanceEl.textContent = `${w.balance.toLocaleString("en-US", { minimumFractionDigits: 2, maximumFractionDigits: 2 })} tH5`;
    walletAddrEl.textContent = w.addr;
    walletPkEl.textContent = toHex(w.pk);

    const qrPayload = `h5:${w.addr}|pk:${toHex(w.pk)}`;
    const qrBytes = textEncoder.encode(qrPayload);
    const qr = QR.encodeBytes(qrBytes);
    QR.renderToCanvas(walletQrCanvas, qr, 138);
    walletQrMeta.textContent = qr ? `V${qr.version}-L (${qr.size}×${qr.size}) · ${qrBytes.length} B` : "QR overflow";

    renderHdChildren();
    renderRecipientChips();
  }

  function renderHdChildren() {
    const w = state.activeWallet;
    if (!w) return;
    const rows = w.hdChildren.map((ch) => {
      const row = document.createElement("div");
      row.className = "hd-row";

      const pathEl = document.createElement("span");
      pathEl.className = "hd-path";
      pathEl.textContent = `m/${ch.index}`;

      const addrEl = document.createElement("span");
      addrEl.className = "hd-addr";
      addrEl.title = `${ch.addr} (pk: ${toHex(ch.pk).slice(0, 24)}..., derived in ${ch.ms.toFixed(1)} ms)`;
      addrEl.textContent = `${ch.addr} (${ch.ms.toFixed(1)} ms)`;

      const useBtn = document.createElement("button");
      useBtn.type = "button";
      useBtn.className = "btn-sm";
      useBtn.textContent = "Use";
      useBtn.addEventListener("click", () => {
        txToInput.value = ch.addr;
        clearFieldError(txToInput, txToErr);
      });

      row.append(pathEl, addrEl, useBtn);
      return row;
    });
    hdListEl.replaceChildren(...rows);
  }

  function renderRecipientChips() {
    const chips = [];
    const w = state.activeWallet;
    if (w && w.hdChildren.length > 0) {
      chips.push({ label: "HD m/0", addr: w.hdChildren[0].addr });
      if (w.hdChildren.length > 1) {
        chips.push({ label: "HD m/1", addr: w.hdChildren[1].addr });
      }
    }
    if (state.faucetAddr) {
      chips.push({ label: "Faucet Vault", addr: state.faucetAddr });
    }

    const els = chips.map((c) => {
      const b = document.createElement("button");
      b.type = "button";
      b.className = "btn-sm";
      b.textContent = c.label;
      b.addEventListener("click", () => {
        txToInput.value = c.addr;
        clearFieldError(txToInput, txToErr);
      });
      return b;
    });
    recipientChipsEl.replaceChildren(...els);
  }

  function renderBlockFeed() {
    chainHeightTag.textContent = `Height #${Math.max(0, state.blocks.length - 1)} · ${state.blocks.length} block${state.blocks.length === 1 ? "" : "s"}`;
    const items = state.blocks.toReversed().map((blk) => {
      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = `block-item${blk.height === state.selectedBlockHeight ? " selected" : ""}`;
      btn.setAttribute("role", "option");
      btn.setAttribute("aria-selected", String(blk.height === state.selectedBlockHeight));

      const h = document.createElement("span");
      h.className = "block-height";
      h.textContent = `#${blk.height}`;

      const meta = document.createElement("div");
      meta.className = "block-meta";
      const title = document.createElement("div");
      title.className = "block-title";
      title.textContent = `${blk.height === 0 ? "Genesis" : "TX"}: ${blk.tx.amountStr} tH5 → ${shortAddr(blk.tx.to)}`;
      const sub = document.createElement("div");
      sub.className = "block-sub";
      sub.textContent = `hash ${blk.blockHashHex.slice(0, 16)}... · sign ${blk.signMs.toFixed(1)} ms`;
      meta.append(title, sub);

      const badge = document.createElement("span");
      badge.className = "block-badge";
      badge.textContent = `${blk.tx.pk.length + blk.tx.sig.length} B`;

      btn.append(h, meta, badge);
      btn.addEventListener("click", () => selectBlock(blk.height));
      return btn;
    });
    blockFeedEl.replaceChildren(...items);
  }

  function sectionClassForByte(i) {
    if (i < 68) return "sec-pk";
    if (i === 68) return "sec-hdr";
    if (i < 137) return "sec-aux";
    if (i < 191) return "sec-mat";
    return "sec-dual";
  }

  function renderWireGrid() {
    const wire = state.inspectedWire;
    const orig = state.pristineWire;
    if (!wire || !orig) {
      wireHexGrid.replaceChildren();
      return;
    }

    const cells = [];
    for (let i = 0; i < wire.length; i++) {
      const btn = document.createElement("button");
      btn.type = "button";
      const changed = wire[i] !== orig[i];
      btn.className = `hex-byte ${sectionClassForByte(i)}${changed ? " flipped" : ""}`;
      btn.textContent = wire[i].toString(16).padStart(2, "0");
      btn.title = `Byte ${i} (0x${i.toString(16).padStart(2, "0")}) — click to flip bit 0`;
      btn.addEventListener("click", () => {
        wire[i] ^= 0x01;
        runInspectorVerify();
      });
      cells.push(btn);
    }
    wireHexGrid.replaceChildren(...cells);

    let tampered = false;
    for (let i = 0; i < wire.length; i++) {
      if (wire[i] !== orig[i]) {
        tampered = true;
        break;
      }
    }
    restoreTxBtn.hidden = !tampered;
  }

  function renderInspectorStatic(blk) {
    inspectorTxidTag.textContent = `TX #${blk.height} · ${blk.txidHex.slice(0, 12)}...`;
    insAmount.textContent = `${blk.tx.amountStr} tH5`;
    insWeight.textContent = `${blk.tx.pk.length} + ${blk.tx.sig.length} = ${blk.tx.pk.length + blk.tx.sig.length} B`;
    insFrom.textContent = shortAddr(blk.tx.from);
    insFrom.title = blk.tx.from;
    insTo.textContent = shortAddr(blk.tx.to);
    insTo.title = blk.tx.to;
    insBlockhash.textContent = `${blk.blockHashHex.slice(0, 14)}...`;
    insBlockhash.title = blk.blockHashHex;
    insMemo.textContent = blk.tx.memo || "(empty)";

    // Render live scannable QR code of the complete signed TX payload
    const txPayload = JSON.stringify({
      v: 2,
      from: blk.tx.from,
      to: blk.tx.to,
      amt: blk.tx.amountStr,
      seq: blk.tx.seq,
      memo: blk.tx.memo,
      pk: toHex(blk.tx.pk),
      sig: toHex(blk.tx.sig),
    });
    const qrBytes = textEncoder.encode(txPayload);
    const qr = QR.encodeBytes(qrBytes);
    QR.renderToCanvas(txQrCanvas, qr, 154);
    txQrMeta.textContent = qr ? `TX QR V${qr.version}-L · ${qrBytes.length} B` : "QR overflow";
  }

  // =========================================================================
  // 6. CORE WORKFLOWS (RUST-WASM)
  // =========================================================================
  async function scheduleBackgroundPrecomp() {
    if (!state.wasmReady || state.precompInFlight || state.precompReady) return;
    if (state.precompTimer) clearTimeout(state.precompTimer);
    state.precompTimer = setTimeout(async () => {
      if (state.precompInFlight || state.precompReady || busyOps > 0) return;
      state.precompInFlight = true;
      precompStatusEl.textContent = "Commit pool: precomputing 1 fresh commitment in Worker...";
      try {
        const res = await rpc("precompute_commit", { nonce: randomBytes(32) });
        if (res.ok) {
          state.precompReady = true;
          precompStatusEl.textContent = `Commit pool: 1 fresh com ready (${res.precompMs.toFixed(0)} ms in background)`;
        }
      } catch {
        precompStatusEl.textContent = "Commit pool: on-demand mode";
      } finally {
        state.precompInFlight = false;
      }
    }, 120);
  }

  async function selectBlock(height) {
    const blk = state.blocks.find((b) => b.height === height);
    if (!blk) return;
    state.selectedBlockHeight = height;
    state.pristineWire = new Uint8Array(blk.tx.pk.length + blk.tx.sig.length);
    state.pristineWire.set(blk.tx.pk, 0);
    state.pristineWire.set(blk.tx.sig, blk.tx.pk.length);
    state.inspectedWire = state.pristineWire.slice();

    renderBlockFeed();
    renderInspectorStatic(blk);
    await runInspectorVerify();
  }

  async function runInspectorVerify() {
    const blk = state.blocks.find((b) => b.height === state.selectedBlockHeight);
    if (!blk || !state.inspectedWire) return;
    renderWireGrid();

    const pk = state.inspectedWire.slice(0, 68);
    const sig = state.inspectedWire.slice(68);
    let pkMatches = blk.tx.pk && blk.tx.pk.length === pk.length;
    if (pkMatches) {
      for (let i = 0; i < pk.length; i++) {
        if (pk[i] !== blk.tx.pk[i]) {
          pkMatches = false;
          break;
        }
      }
    }
    const cachedSlot = pkMatches && Number.isInteger(blk.tx.signerSlot) ? blk.tx.signerSlot : -1;

    const res = await rpc(
      "verify_tx",
      { pk, msg: blk.tx.msgBytes, sig, cachedSlot },
      "Verifying 207 B sig in Rust-WASM..."
    );

    telVerifyMs.textContent = `${res.ms.toFixed(1)} ms (${res.meta.warm_cache ? "warm" : "cold"})`;

    if (res.valid) {
      verdictBanner.className = "verdict-banner valid";
      verdictBadge.className = "badge badge-ok";
      verdictBadge.textContent = "PASS · CRYPTOGRAPHICALLY VALID";
      verdictDetail.textContent = `Rust-WASM verified 207 B HumbertSign-2D v2 (e_ver=${res.meta.e_ver}, piv=${res.meta.piv}, n_vanish=${res.meta.n_vanish}/36).`;
      verdictTiming.textContent = `${res.ms.toFixed(2)} ms (${res.meta.warm_cache ? "warm pk" : "cold pk"})`;
    } else {
      verdictBanner.className = "verdict-banner invalid";
      verdictBadge.className = "badge badge-err";
      verdictBadge.textContent = "REJECT · FORGERY / TAMPER DETECTED";
      verdictDetail.textContent = `Rust-WASM rejected signature: ${res.meta.error || "verification failed"}.`;
      verdictTiming.textContent = `${res.ms.toFixed(2)} ms`;
    }
  }

  async function deriveNextHdChild() {
    const w = state.activeWallet;
    if (!w) return;
    const idx = w.hdChildren.length;
    const res = await rpc(
      "derive_hd_pub",
      { pk: w.pk, chainCode: w.chainCode, index: idx },
      `Deriving HD m/${idx} in Rust-WASM...`
    );
    const addr = await addressFromPk(res.childPk);
    w.hdChildren.push({ index: idx, pk: res.childPk, addr, ms: res.ms });
    renderHdChildren();
    renderRecipientChips();
  }

  async function createNewActiveWallet(isInitialBoot = false) {
    createWalletBtn.disabled = true;
    try {
      const seed = randomBytes(32);
      const kgRes = await rpc("keygen", { seed }, "Generating 68 B PQ keypair in Rust-WASM...");
      telKgMs.textContent = `${kgRes.ms.toFixed(1)} ms`;
      const addr = await addressFromPk(kgRes.pk);
      const cc = await sha256(new Uint8Array([...kgRes.pk, 0x48, 0x44]));

      state.activeWallet = {
        slot: kgRes.slot,
        pk: kgRes.pk,
        addr,
        chainCode: cc,
        balance: 1000.0,
        hdChildren: [],
      };

      // Derive initial watch-only HD child m/0 and m/1 directly in Rust-WASM
      await deriveNextHdChild();
      await deriveNextHdChild();
      renderWallet();

      if (isInitialBoot) {
        await mintGenesisBlock();
      } else {
        txToInput.value = state.activeWallet.hdChildren[0].addr;
        clearFieldError(txToInput, txToErr);
      }

      scheduleBackgroundPrecomp();
    } finally {
      createWalletBtn.disabled = false;
    }
  }

  async function mintGenesisBlock() {
    // Genesis Faucet keypair (real Rust-WASM keygen + real 139 B signature!)
    const fSeed = await sha256(textEncoder.encode("HumbertWallet-Genesis-Faucet-2026"));
    const fKg = await rpc("keygen", { seed: fSeed }, "Minting Genesis Block #0 in Rust-WASM...");
    state.faucetSlot = fKg.slot;
    state.faucetPk = fKg.pk;
    state.faucetAddr = await addressFromPk(fKg.pk);
    renderRecipientChips();

    const w = state.activeWallet;
    txToInput.value = w.hdChildren[0].addr;

    const tx = {
      from: state.faucetAddr,
      to: w.addr,
      amountStr: "1000.00",
      seq: 0,
      memo: "Genesis Faucet Allocation",
      pk: state.faucetPk,
      signerSlot: state.faucetSlot,
    };
    tx.msgBytes = encodeTxMessage(tx);

    const nonce = await sha256(textEncoder.encode("Genesis-Nonce-2026"));
    const sRes = await rpc(
      "sign_tx",
      { slot: state.faucetSlot, msg: tx.msgBytes, nonce, usePrecomp: false },
      "Signing Genesis TX in Rust-WASM..."
    );
    tx.sig = sRes.sig;
    telSignMs.textContent = `${sRes.ms.toFixed(1)} ms`;

    const txid = await sha256(new Uint8Array([...tx.pk, ...tx.sig, ...tx.msgBytes]));
    const blockHash = await sha256(new Uint8Array([...new Uint8Array(32), ...txid]));

    state.blocks.push({
      height: 0,
      tx,
      txidHex: toHex(txid),
      blockHashHex: toHex(blockHash),
      signMs: sRes.ms,
      meta: sRes.meta,
    });
    await selectBlock(0);
  }

  // =========================================================================
  // 7. FORM VALIDATION & SUBMISSION (Modern Web Guidance: forms)
  // =========================================================================
  function setFieldError(input, errEl, message) {
    input.setCustomValidity(message);
    input.setAttribute("aria-invalid", "true");
    errEl.textContent = message;
    errEl.hidden = false;
  }

  function clearFieldError(input, errEl) {
    input.setCustomValidity("");
    input.removeAttribute("aria-invalid");
    errEl.textContent = "";
    errEl.hidden = true;
  }

  function validateRecipient() {
    const val = txToInput.value.trim();
    if (!val) {
      setFieldError(txToInput, txToErr, "Enter a recipient address (e.g. h5q1...).");
      return false;
    }
    if (!/^h5q1[a-z0-9]{12,}$/.test(val)) {
      setFieldError(txToInput, txToErr, "Address must start with h5q1 followed by lowercase Bech32 characters.");
      return false;
    }
    clearFieldError(txToInput, txToErr);
    return true;
  }

  function validateAmount() {
    const raw = txAmountInput.value.trim();
    const num = Number(raw);
    const maxBal = state.activeWallet ? state.activeWallet.balance : 0;
    if (!raw || !Number.isFinite(num) || num <= 0) {
      setFieldError(txAmountInput, txAmountErr, "Enter an amount greater than 0.");
      return false;
    }
    if (num > maxBal + 1e-9) {
      setFieldError(txAmountInput, txAmountErr, `Insufficient balance (${maxBal.toFixed(2)} tH5 available).`);
      return false;
    }
    clearFieldError(txAmountInput, txAmountErr);
    return true;
  }

  txToInput.addEventListener("input", () => clearFieldError(txToInput, txToErr));
  txToInput.addEventListener("blur", () => {
    if (txToInput.value.trim().length > 0) validateRecipient();
  });

  txAmountInput.addEventListener("input", () => clearFieldError(txAmountInput, txAmountErr));
  txAmountInput.addEventListener("blur", () => {
    if (txAmountInput.value.trim().length > 0) validateAmount();
  });

  sendTxForm.addEventListener("submit", async (e) => {
    e.preventDefault();
    if (!state.wasmReady || !state.activeWallet) return;

    const okTo = validateRecipient();
    const okAmt = validateAmount();
    if (!okTo) {
      txToInput.focus();
      return;
    }
    if (!okAmt) {
      txAmountInput.focus();
      return;
    }

    const w = state.activeWallet;
    const recipient = txToInput.value.trim();
    const amountNum = Number(txAmountInput.value.trim());
    const amountStr = amountNum.toFixed(2);
    const memo = txMemoInput.value.trim();
    const seq = state.txSeq++;

    signBroadcastBtn.disabled = true;
    const origText = signBroadcastBtn.textContent;
    signBroadcastBtn.textContent = "Signing 139 B in Rust-WASM...";

    try {
      const tx = {
        from: w.addr,
        to: recipient,
        amountStr,
        seq,
        memo,
        pk: w.pk,
        signerSlot: w.slot,
      };
      tx.msgBytes = encodeTxMessage(tx);

      const sRes = await rpc(
        "sign_tx",
        { slot: w.slot, msg: tx.msgBytes, nonce: randomBytes(32), usePrecomp: true },
        "Signing TX in Rust-WASM..."
      );
      tx.sig = sRes.sig;
      if (sRes.meta.used_precomp) {
        state.precompReady = false;
        precompStatusEl.textContent = "Commit pool: consumed 1 precomputed com; refilling...";
      }
      telSignMs.textContent = `${sRes.ms.toFixed(1)} ms${sRes.meta.used_precomp ? " (pre)" : ""}`;

      w.balance = Math.max(0, w.balance - amountNum);
      renderWallet();

      const prevHashHex = state.blocks[state.blocks.length - 1].blockHashHex;
      const prevHashBytes = new Uint8Array(prevHashHex.match(/.{2}/g).map((x) => parseInt(x, 16)));
      const txid = await sha256(new Uint8Array([...tx.pk, ...tx.sig, ...tx.msgBytes]));
      const blockHash = await sha256(new Uint8Array([...prevHashBytes, ...txid]));

      const height = state.blocks.length;
      state.blocks.push({
        height,
        tx,
        txidHex: toHex(txid),
        blockHashHex: toHex(blockHash),
        signMs: sRes.ms,
        meta: sRes.meta,
      });

      txMemoInput.value = `PQ Settlement #${seq + 1}`;
      await selectBlock(height);
      scheduleBackgroundPrecomp();
    } finally {
      signBroadcastBtn.textContent = origText;
      signBroadcastBtn.disabled = false;
    }
  });

  // =========================================================================
  // 8. BUTTON HANDLERS
  // =========================================================================
  createWalletBtn.addEventListener("click", () => createNewActiveWallet(false));
  faucetBtn.addEventListener("click", () => {
    if (!state.activeWallet) return;
    state.activeWallet.balance += 500.0;
    renderWallet();
  });
  deriveHdBtn.addEventListener("click", () => deriveNextHdChild());

  verifyWasmBtn.addEventListener("click", () => runInspectorVerify());
  flipBitBtn.addEventListener("click", () => {
    if (!state.inspectedWire) return;
    // Flip a random bit inside the 139 B signature (offsets 68..206)
    const sigLen = state.inspectedWire.length - 68;
    const byteIdx = 68 + Math.floor(Math.random() * sigLen);
    const bitIdx = Math.floor(Math.random() * 8);
    state.inspectedWire[byteIdx] ^= 1 << bitIdx;
    runInspectorVerify();
  });
  restoreTxBtn.addEventListener("click", () => {
    if (!state.pristineWire) return;
    state.inspectedWire = state.pristineWire.slice();
    runInspectorVerify();
  });

  function wireCopy(btn, getter, resetLabel) {
    btn.addEventListener("click", () => {
      const txt = getter();
      if (!txt) return;
      navigator.clipboard?.writeText(txt).then(() => {
        btn.textContent = "Copied";
        setTimeout(() => { btn.textContent = resetLabel; }, 1200);
      });
    });
  }
  wireCopy(copyAddrBtn, () => state.activeWallet?.addr || "", "Copy");
  wireCopy(copyPkBtn, () => (state.activeWallet ? toHex(state.activeWallet.pk) : ""), "Copy PK");
  wireCopy(copyTxBtn, () => (state.inspectedWire ? toHex(state.inspectedWire) : ""), "Copy TX Hex");

  // =========================================================================
  // 9. BOOT
  // =========================================================================
  async function boot() {
    renderScaleBars();
    try {
      const wasmUrl = new URL("./humbertsign_2d_v2.wasm", import.meta.url).href;
      const info = await rpc("init", { wasmUrl }, "Initializing Rust-WASM context...");
      telWasmSize.textContent = `${(info.wasmBytes / 1024).toFixed(1)} KB`;
      telInitMs.textContent = `${info.initMs.toFixed(1)} ms`;
      state.wasmReady = true;

      await createNewActiveWallet(true);

      createWalletBtn.disabled = false;
      faucetBtn.disabled = false;
      deriveHdBtn.disabled = false;
      signBroadcastBtn.disabled = false;
      verifyWasmBtn.disabled = false;
      flipBitBtn.disabled = false;
      copyTxBtn.disabled = false;
      setEngineStatus("ready", "Rust-WASM Worker Ready");
    } catch (err) {
      setEngineStatus("error", `WASM init failed: ${err.message}`);
      verdictBanner.className = "verdict-banner invalid";
      verdictBadge.className = "badge badge-err";
      verdictBadge.textContent = "INIT ERROR";
      verdictDetail.textContent = err.message;
    }
  }

  boot();
})();
