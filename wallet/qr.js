// Zero-dependency ISO/IEC 18004 QR Code encoder (Byte mode, Versions 1..40, ECC-L)
// Adapted cleanly from pqc2027/index.html for HumbertSign-2D v2 Wallet & Block Explorer.

export const QR = (() => {
  const ECC_PER_BLK_L = [
    0, 7, 10, 15, 20, 26, 18, 20, 24, 30, 18, 20, 24, 26, 30, 22, 24, 28, 30, 28, 28,
    28, 28, 30, 30, 26, 28, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30,
  ];
  const NUM_BLKS_L = [
    0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 4, 4, 4, 4, 4, 6, 6, 6, 6, 7, 8,
    8, 9, 9, 10, 12, 12, 12, 13, 14, 15, 16, 17, 18, 19, 19, 20, 21, 22, 24, 25,
  ];

  function rawModules(ver) {
    let r = (16 * ver + 128) * ver + 64;
    if (ver >= 2) {
      const na = Math.floor(ver / 7) + 2;
      r -= (25 * na - 10) * na - 55;
      if (ver >= 7) r -= 36;
    }
    return r;
  }

  function dataCodewordsL(ver) {
    return Math.floor(rawModules(ver) / 8) - ECC_PER_BLK_L[ver] * NUM_BLKS_L[ver];
  }

  function minVersionForBytes(byteLen) {
    for (let v = 1; v <= 40; v++) {
      const capBits = dataCodewordsL(v) * 8;
      const ccBits = v <= 9 ? 8 : 16;
      if (4 + ccBits + byteLen * 8 <= capBits) return v;
    }
    return -1;
  }

  function gfMul(x, y) {
    let z = 0;
    for (let i = 7; i >= 0; i--) {
      z = (z << 1) ^ ((z >>> 7) * 0x11d);
      z ^= ((y >>> i) & 1) * x;
    }
    return z;
  }

  function rsDivisor(deg) {
    const res = new Uint8Array(deg);
    res[deg - 1] = 1;
    let root = 1;
    for (let i = 0; i < deg; i++) {
      for (let j = 0; j < deg; j++) {
        res[j] = gfMul(res[j], root);
        if (j + 1 < deg) res[j] ^= res[j + 1];
      }
      root = gfMul(root, 0x02);
    }
    return res;
  }

  function rsRemainder(data, div) {
    const res = new Uint8Array(div.length);
    for (let i = 0; i < data.length; i++) {
      const factor = data[i] ^ res[0];
      res.copyWithin(0, 1);
      res[res.length - 1] = 0;
      for (let j = 0; j < div.length; j++) {
        res[j] ^= gfMul(div[j], factor);
      }
    }
    return res;
  }

  function alignmentCoords(ver) {
    if (ver === 1) return [];
    const numAlign = Math.floor(ver / 7) + 2;
    const step = ver === 32 ? 26 : Math.ceil((ver * 4 + 4) / (numAlign * 2 - 2)) * 2;
    const res = [6];
    const size = ver * 4 + 17;
    for (let pos = size - 7; res.length < numAlign; pos -= step) {
      res.splice(1, 0, pos);
    }
    return res;
  }

  function encodeBytes(bytes) {
    const ver = minVersionForBytes(bytes.length);
    if (ver < 0) return null;
    const size = ver * 4 + 17;
    const dataCapCw = dataCodewordsL(ver);
    const capBits = dataCapCw * 8;

    const bb = [];
    function pushBits(val, len) {
      for (let i = len - 1; i >= 0; i--) bb.push((val >>> i) & 1);
    }
    pushBits(0b0100, 4);
    pushBits(bytes.length, ver <= 9 ? 8 : 16);
    for (let i = 0; i < bytes.length; i++) pushBits(bytes[i], 8);
    pushBits(0, Math.min(4, capBits - bb.length));
    while (bb.length % 8 !== 0) bb.push(0);
    for (let pad = 0xec; bb.length < capBits; pad ^= 0xec ^ 0x11) {
      pushBits(pad, 8);
    }

    const dataCw = new Uint8Array(dataCapCw);
    for (let i = 0; i < bb.length; i++) {
      dataCw[i >>> 3] |= bb[i] << (7 - (i & 7));
    }

    const numBlocks = NUM_BLKS_L[ver];
    const blockEccLen = ECC_PER_BLK_L[ver];
    const rawCodewords = Math.floor(rawModules(ver) / 8);
    const numShortBlocks = numBlocks - (rawCodewords % numBlocks);
    const shortBlockLen = Math.floor(rawCodewords / numBlocks);
    const div = rsDivisor(blockEccLen);

    const blocks = [];
    let k = 0;
    for (let i = 0; i < numBlocks; i++) {
      const datLen = shortBlockLen - blockEccLen + (i < numShortBlocks ? 0 : 1);
      const dat = dataCw.slice(k, k + datLen);
      k += datLen;
      const ecc = rsRemainder(dat, div);
      blocks.push({ dat, ecc });
    }

    const allCw = [];
    const maxDatLen = shortBlockLen - blockEccLen + 1;
    for (let i = 0; i < maxDatLen; i++) {
      for (let j = 0; j < numBlocks; j++) {
        if (i < blocks[j].dat.length) allCw.push(blocks[j].dat[i]);
      }
    }
    for (let i = 0; i < blockEccLen; i++) {
      for (let j = 0; j < numBlocks; j++) {
        allCw.push(blocks[j].ecc[i]);
      }
    }

    const modules = Array.from({ length: size }, () => new Uint8Array(size));
    const isFunc = Array.from({ length: size }, () => new Uint8Array(size));

    function setFunc(x, y, dark) {
      modules[y][x] = dark ? 1 : 0;
      isFunc[y][x] = 1;
    }

    for (let i = 0; i < size; i++) {
      setFunc(6, i, i % 2 === 0);
      setFunc(i, 6, i % 2 === 0);
    }

    function drawFinder(cx, cy) {
      for (let dy = -4; dy <= 4; dy++) {
        for (let dx = -4; dx <= 4; dx++) {
          const xx = cx + dx;
          const yy = cy + dy;
          if (xx >= 0 && xx < size && yy >= 0 && yy < size) {
            const d = Math.max(Math.abs(dx), Math.abs(dy));
            setFunc(xx, yy, d !== 2 && d !== 4);
          }
        }
      }
    }
    drawFinder(3, 3);
    drawFinder(size - 4, 3);
    drawFinder(3, size - 4);

    const coords = alignmentCoords(ver);
    for (let i = 0; i < coords.length; i++) {
      for (let j = 0; j < coords.length; j++) {
        const skip =
          (i === 0 && j === 0) ||
          (i === 0 && j === coords.length - 1) ||
          (i === coords.length - 1 && j === 0);
        if (skip) continue;
        const cx = coords[i];
        const cy = coords[j];
        for (let dy = -2; dy <= 2; dy++) {
          for (let dx = -2; dx <= 2; dx++) {
            setFunc(cx + dx, cy + dy, Math.max(Math.abs(dx), Math.abs(dy)) !== 1);
          }
        }
      }
    }

    function drawFormatBits(mask) {
      const data = (0b01 << 3) | mask;
      let rem = data;
      for (let i = 0; i < 10; i++) rem = (rem << 1) ^ ((rem >>> 9) * 0x537);
      const bits = ((data << 10) | rem) ^ 0x5412;

      for (let i = 0; i <= 5; i++) setFunc(8, i, ((bits >>> i) & 1) !== 0);
      setFunc(8, 7, ((bits >>> 6) & 1) !== 0);
      setFunc(8, 8, ((bits >>> 7) & 1) !== 0);
      setFunc(7, 8, ((bits >>> 8) & 1) !== 0);
      for (let i = 9; i < 15; i++) setFunc(14 - i, 8, ((bits >>> i) & 1) !== 0);

      for (let i = 0; i < 8; i++) setFunc(size - 1 - i, 8, ((bits >>> i) & 1) !== 0);
      for (let i = 8; i < 15; i++) setFunc(8, size - 15 + i, ((bits >>> i) & 1) !== 0);
      setFunc(8, size - 8, true);
    }
    drawFormatBits(0);

    if (ver >= 7) {
      let rem = ver;
      for (let i = 0; i < 12; i++) rem = (rem << 1) ^ ((rem >>> 11) * 0x1f25);
      const bits = (ver << 12) | rem;
      for (let i = 0; i < 18; i++) {
        const bit = ((bits >>> i) & 1) !== 0;
        const a = size - 11 + (i % 3);
        const b = Math.floor(i / 3);
        setFunc(a, b, bit);
        setFunc(b, a, bit);
      }
    }

    let bitIdx = 0;
    const totalBits = allCw.length * 8;
    for (let right = size - 1; right >= 1; right -= 2) {
      if (right === 6) right = 5;
      for (let vert = 0; vert < size; vert++) {
        for (let j = 0; j < 2; j++) {
          const x = right - j;
          const upward = ((right + 1) & 2) === 0;
          const y = upward ? size - 1 - vert : vert;
          if (!isFunc[y][x] && bitIdx < totalBits) {
            modules[y][x] = (allCw[bitIdx >>> 3] >>> (7 - (bitIdx & 7))) & 1;
            bitIdx++;
          }
        }
      }
    }

    function applyMask(mask) {
      for (let y = 0; y < size; y++) {
        for (let x = 0; x < size; x++) {
          if (isFunc[y][x]) continue;
          let inv = false;
          switch (mask) {
            case 0: inv = (x + y) % 2 === 0; break;
            case 1: inv = y % 2 === 0; break;
            case 2: inv = x % 3 === 0; break;
            case 3: inv = (x + y) % 3 === 0; break;
            case 4: inv = (Math.floor(x / 3) + Math.floor(y / 2)) % 2 === 0; break;
            case 5: inv = ((x * y) % 2) + ((x * y) % 3) === 0; break;
            case 6: inv = (((x * y) % 2) + ((x * y) % 3)) % 2 === 0; break;
            case 7: inv = (((x + y) % 2) + ((x * y) % 3)) % 2 === 0; break;
          }
          if (inv) modules[y][x] ^= 1;
        }
      }
    }

    function penaltyScore() {
      let score = 0;
      for (let y = 0; y < size; y++) {
        let runColor = modules[y][0];
        let runLen = 1;
        for (let x = 1; x < size; x++) {
          if (modules[y][x] === runColor) {
            runLen++;
            if (runLen === 5) score += 3;
            else if (runLen > 5) score += 1;
          } else {
            runColor = modules[y][x];
            runLen = 1;
          }
        }
      }
      for (let x = 0; x < size; x++) {
        let runColor = modules[0][x];
        let runLen = 1;
        for (let y = 1; y < size; y++) {
          if (modules[y][x] === runColor) {
            runLen++;
            if (runLen === 5) score += 3;
            else if (runLen > 5) score += 1;
          } else {
            runColor = modules[y][x];
            runLen = 1;
          }
        }
      }
      for (let y = 0; y < size - 1; y++) {
        for (let x = 0; x < size - 1; x++) {
          const c = modules[y][x];
          if (c === modules[y][x + 1] && c === modules[y + 1][x] && c === modules[y + 1][x + 1]) {
            score += 3;
          }
        }
      }
      let dark = 0;
      for (let y = 0; y < size; y++) for (let x = 0; x < size; x++) dark += modules[y][x];
      const k = Math.floor(Math.abs(dark * 20 - size * size * 10) / (size * size));
      score += k * 10;
      return score;
    }

    let bestMask = 0;
    let bestPenalty = Infinity;
    for (let m = 0; m < 8; m++) {
      applyMask(m);
      drawFormatBits(m);
      const p = penaltyScore();
      if (p < bestPenalty) {
        bestPenalty = p;
        bestMask = m;
      }
      applyMask(m);
    }
    applyMask(bestMask);
    drawFormatBits(bestMask);

    return { version: ver, size, mask: bestMask, modules };
  }

  function renderToCanvas(canvas, qr, cssPx = 180) {
    if (!qr) return;
    const quiet = 3;
    const total = qr.size + quiet * 2;
    const dpr = Math.max(2, Math.ceil((typeof window !== "undefined" ? window.devicePixelRatio : 2) || 2));
    const targetPx = cssPx * dpr;
    const scale = Math.max(1, Math.floor(targetPx / total));
    const pxSize = total * scale;
    canvas.width = pxSize;
    canvas.height = pxSize;
    const ctx = canvas.getContext("2d");
    ctx.fillStyle = "#ffffff";
    ctx.fillRect(0, 0, pxSize, pxSize);
    ctx.fillStyle = "#0a0b0e";
    for (let y = 0; y < qr.size; y++) {
      for (let x = 0; x < qr.size; x++) {
        if (qr.modules[y][x]) {
          ctx.fillRect((x + quiet) * scale, (y + quiet) * scale, scale, scale);
        }
      }
    }
  }

  return { encodeBytes, renderToCanvas };
})();
