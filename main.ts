// png-squeeze: a lossless PNG re-encoder that writes 1280x720 RGBA screenshots in as
// few bytes as it can. Pure Node 22, no dependencies, no network, deterministic.
// Pipeline per image: decode -> candidate colour forms (palette / grey / RGB / RGBA,
// with a tRNS key where one transparent value fits) -> per-row filter choice ranked by
// zlib -> own DEFLATE (greedy lazy LZ77, then an optimal-parsing DP under a cost model
// from the greedy pass, Huffman-coded per block) -> PNG writer (IHDR, PLTE, tRNS, IDAT,
// IEND only).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync, inflateSync } from 'node:zlib';

// ---------------------------------------------------------------- constants
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXT = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXT = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const BOUNDS = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
function lenCode(len) {
  if (len < 11) return len - 3;
  if (len < 19) return 8 + ((len - 11) >> 1);
  if (len < 35) return 12 + ((len - 19) >> 2);
  if (len < 67) return 16 + ((len - 35) >> 3);
  if (len < 131) return 20 + ((len - 67) >> 4);
  if (len < 227) return 24 + ((len - 131) >> 5);
  return len === 258 ? 28 : 27 + ((len - 227) >> 6);
}
function distCode(d) {
  if (d < 5) return d - 1;
  if (d < 9) return 4 + ((d - 5) >> 1);
  if (d < 17) return 6 + ((d - 9) >> 2);
  if (d < 33) return 8 + ((d - 17) >> 3);
  if (d < 65) return 10 + ((d - 33) >> 4);
  if (d < 129) return 12 + ((d - 65) >> 5);
  if (d < 257) return 14 + ((d - 129) >> 6);
  if (d < 513) return 16 + ((d - 257) >> 7);
  if (d < 1025) return 18 + ((d - 513) >> 8);
  if (d < 2049) return 20 + ((d - 1025) >> 9);
  if (d < 4097) return 22 + ((d - 2049) >> 10);
  if (d < 8193) return 24 + ((d - 4097) >> 11);
  if (d < 16385) return 26 + ((d - 8193) >> 12);
  return 28 + ((d - 16385) >> 13);
}

// ---------------------------------------------------------------- checksums
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(bytes, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
function adler32(bytes) {
  let a = 1, b = 0;
  for (let i = 0; i < bytes.length;) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) { a += bytes[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---------------------------------------------------------------- PNG codec
const PNG_SIG = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}
// Decode a PNG (bit depth 8, non-interlaced, colour types 0/2/3/4/6) to RGBA.
function decodePng(bytes) {
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8, header = null, palette = null, trns = null;
  const idat = [];
  while (at < bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, data.byteLength);
      header = { w: dv.getUint32(0), h: dv.getUint32(4), ct: data[9] };
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') break;
  }
  const { w, h, ct } = header;
  const bpp = CHANNELS[ct];
  const stride = w * bpp;
  const raw = inflateSync(Buffer.concat(idat));
  const samples = new Uint8Array(h * stride);
  for (let y = 0; y < h; y++) {
    const ft = raw[y * (stride + 1)], src = y * (stride + 1) + 1, o = y * stride, p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    else if (ft === 2) for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    else if (ft === 3) for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    else for (let i = 0; i < stride; i++) {
      const a = i >= bpp ? samples[o + i - bpp] : 0, b = y > 0 ? samples[p + i] : 0, c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
      samples[o + i] = raw[src + i] + paeth(a, b, c);
    }
  }
  const n = w * h, rgba = new Uint8Array(n * 4);
  if (ct === 6) rgba.set(samples);
  else if (ct === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (ct === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (ct === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const en = palette.length / 3, lut = new Uint8Array(en * 4);
    for (let e = 0; e < en; e++) {
      lut[e * 4] = palette[e * 3]; lut[e * 4 + 1] = palette[e * 3 + 1]; lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      rgba[d] = lut[e * 4]; rgba[d + 1] = lut[e * 4 + 1]; rgba[d + 2] = lut[e * 4 + 2]; rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { w, h, rgba };
}
// Write a PNG holding only IHDR, PLTE, tRNS, IDAT, IEND.
function writePng(width, height, colourType, plte, trns, idat) {
  const chunks = [];
  const ihdr = new Uint8Array(13);
  const dv = new DataView(ihdr.buffer);
  dv.setUint32(0, width); dv.setUint32(4, height);
  ihdr[8] = 8; ihdr[9] = colourType;
  chunks.push(['IHDR', ihdr]);
  if (plte !== null) chunks.push(['PLTE', plte]);
  if (trns !== null) chunks.push(['tRNS', trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  let size = PNG_SIG.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(PNG_SIG, 0);
  let at = PNG_SIG.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out[at + 4] = type.charCodeAt(0); out[at + 5] = type.charCodeAt(1);
    out[at + 6] = type.charCodeAt(2); out[at + 7] = type.charCodeAt(3);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

// ---------------------------------------------------------------- image forms
function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true, grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = (rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  const colours = many ? null : [...counts.entries()].map(([c, count]) => ({
    rgba: [(c >>> 24) & 255, (c >>> 16) & 255, (c >>> 8) & 255, c & 255], word: c, count,
  }));
  return { opaque, grey, colours };
}
// The one fully transparent value the image may key by tRNS instead of an alpha channel.
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}
function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}
function paletteForm(rgba, colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  const entries = [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0, tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0]; plte[i * 3 + 1] = c.rgba[1]; plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2, indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) indices[i] = index.get((rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3]);
  return { plte, trns, indices };
}
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const order of ['count', 'luminance']) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ ct: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns });
  return forms;
}

// ---------------------------------------------------------------- filters
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  else if (type === 2) for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  else if (type === 3) for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  else for (let i = 0; i < n; i++) {
    const a = i >= bpp ? cur[i - bpp] : 0, b = prev === null ? 0 : prev[i], c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
    out[i] = cur[i] - paeth(a, b, c);
  }
}
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}
// Filter `samples` by `mode`: a fixed filter 0-4, 'minsum' (least signed sum per row),
// or 'brute' (each row's filter picked by compressing it with zlib level 4 after the
// previous 32 KiB of filtered data as dictionary).
function filterImage(samples, width, height, bpp, mode) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = Array.from({ length: 5 }, () => new Uint8Array(stride));
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof mode === 'number') {
      raw[at] = mode;
      filterRow(mode, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    let type = 0, best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t]);
      let cost;
      if (mode === 'minsum') cost = signedSum(trial[t]);
      else {
        const before = raw.subarray(Math.max(0, at - 32768), at);
        cost = deflateSync(trial[t], before.length === 0
          ? { level: 4, memLevel: 9 }
          : { level: 4, memLevel: 9, dictionary: before }).length;
      }
      if (cost < best) { best = cost; type = t; }
    }
    raw[at] = type;
    raw.set(trial[type], at + 1);
  }
  return raw;
}

// ---------------------------------------------------------------- DEFLATE
// Token format: literal [0, pos, byte]; match [len, pos, dist].
const MAX_CHAIN = 512;
const GOOD_LEN = 32;
const MAX_LAZY = 128;
const BLOCK = 1 << 24; // one DEFLATE block per image: avoids multi-block splitting
const LIT_BITS = new Uint8Array(288).fill(8, 0, 144).fill(9, 144, 256).fill(7, 256, 280).fill(8, 280);
const LIT_CODE = new Uint16Array(288);
for (let i = 0; i < 288; i++) {
  if (i < 144) LIT_CODE[i] = 0x30 + i;
  else if (i < 256) LIT_CODE[i] = 0x190 + (i - 144);
  else if (i < 280) LIT_CODE[i] = i - 256;
  else LIT_CODE[i] = 0xc0 + (i - 280);
}
function revCode(code, len) {
  let r = 0;
  for (let i = 0; i < len; i++) { r = (r << 1) | (code & 1); code >>>= 1; }
  return r;
}
class BitWriter {
  constructor() { this.bytes = []; this.acc = 0; this.len = 0; }
  put(value, nbits) {
    this.acc |= (value & ((1 << nbits) - 1)) << this.len;
    this.len += nbits;
    while (this.len >= 8) { this.bytes.push(this.acc & 0xff); this.acc >>>= 8; this.len -= 8; }
  }
  putCode(code, len) { this.put(revCode(code, len), len); }
  align() { if (this.len > 0) { this.bytes.push(this.acc & 0xff); this.acc = 0; this.len = 0; } }
}
function lengthLimitedLengths(freqs, maxBits) {
  const n = freqs.length;
  const leaves = [];
  for (let i = 0; i < n; i++) if (freqs[i] > 0) leaves.push({ f: freqs[i], idx: i, len: 0 });
  if (leaves.length === 0) return new Uint8Array(n);
  if (leaves.length === 1) { const out = new Uint8Array(n); out[leaves[0].idx] = 1; return out; }
  let nodes = leaves.map((l) => ({ f: l.f, leaf: l.idx, depth: 0, children: null }));
  nodes.sort((a, b) => a.f - b.f);
  while (nodes.length > 1) {
    const a = nodes.shift(), b = nodes.shift();
    nodes.push({ f: a.f + b.f, leaf: -1, depth: 0, children: [a, b] });
    nodes.sort((x, y) => x.f - y.f);
  }
  const out = new Uint8Array(n);
  const assign = (node, d) => {
    if (node.leaf >= 0) out[node.leaf] = d;
    else { assign(node.children[0], d + 1); assign(node.children[1], d + 1); }
  };
  assign(nodes[0], 0);
  for (const l of leaves) if (out[l.idx] === 0) out[l.idx] = 1;
  let overflow = 0;
  const blCount = new Uint16Array(maxBits + 1);
  for (const l of leaves) {
    if (out[l.idx] > maxBits) { overflow++; out[l.idx] = maxBits; }
    blCount[out[l.idx]]++;
  }
  if (overflow > 0) {
    while (overflow > 0) {
      let m = maxBits - 1;
      while (blCount[m] === 0) m--;
      blCount[m]--;
      blCount[m + 1] += 2;
      blCount[maxBits]--;
      overflow -= 2;
    }
    const sorted = [...leaves].sort((a, b) => b.f - a.f || a.idx - b.idx);
    let idx = 0;
    for (let bits = 1; bits <= maxBits; bits++) {
      for (let i = 0; i < blCount[bits]; i++) out[sorted[idx++].idx] = bits;
    }
  }
  return out;
}
function canonCodes(lengths) {
  const n = lengths.length, maxLen = Math.max(...lengths, 1);
  const count = new Uint16Array(maxLen + 1);
  for (const l of lengths) if (l > 0) count[l]++;
  const next = new Uint16Array(maxLen + 1);
  let code = 0;
  for (let bits = 1; bits <= maxLen; bits++) { code = (code + count[bits - 1]) << 1; next[bits] = code; }
  const codes = new Uint16Array(n);
  for (let i = 0; i < n; i++) if (lengths[i] > 0) codes[i] = next[lengths[i]]++;
  return codes;
}
function deflateTokens(data, tokens, opts) {
  const { maxBlock = BLOCK } = opts;
  const chunks = [];
  let tpos = 0, bpos = 0;
  const totalBlocks = Math.max(1, Math.ceil(data.length / maxBlock));
  for (let b = 0; b < totalBlocks; b++) {
    const bEnd = Math.min(data.length, bpos + maxBlock);
    const startT = tpos;
    while (tpos < tokens.length && tokens[tpos][1] < bEnd) tpos++;
    const litFreq = new Uint32Array(288);
    const distFreq = new Uint32Array(30);
    let hasMatch = false;
    for (let t = startT; t < tpos; t++) {
      if (tokens[t][0] === 0) litFreq[tokens[t][2]]++;
      else { litFreq[257 + lenCode(tokens[t][0])]++; distFreq[distCode(tokens[t][2])]++; hasMatch = true; }
    }
    litFreq[256]++;
    const litLengths = lengthLimitedLengths(litFreq, 15);
    const distLengths = lengthLimitedLengths(distFreq, 15);
    if (!hasMatch) distLengths[0] = 1; // a block with no matches still needs one distance code
    const litCodes = canonCodes(litLengths);
    const distCodes = canonCodes(distLengths);
    let fixedBits = 3;
    for (let t = startT; t < tpos; t++) {
      if (tokens[t][0] === 0) fixedBits += LIT_BITS[tokens[t][2]];
      else fixedBits += LIT_BITS[257 + lenCode(tokens[t][0])] + DIST_EXT[distCode(tokens[t][2])] + 5;
    }
    fixedBits += 7;
    let maxLit = 287;
    while (maxLit > 256 && litLengths[maxLit] === 0) maxLit--;
    let maxDist = 29;
    while (maxDist > 0 && distLengths[maxDist] === 0) maxDist--;
    const allLens = new Uint8Array(maxLit + maxDist + 2);
    for (let i = 0; i <= maxLit; i++) allLens[i] = litLengths[i];
    for (let i = 0; i <= maxDist; i++) allLens[maxLit + 1 + i] = distLengths[i];
    // Scan the length RLE once into ops; symbols 16/17/18 must be counted here or
    // the code-length code would have no code for them.
    const ops = [];
    for (let i = 0; i < allLens.length;) {
      const v = allLens[i];
      let run = 1;
      while (i + run < allLens.length && allLens[i + run] === v) run++;
      if (v === 0) {
        let r = run;
        while (r >= 11) { const n = Math.min(138, r); ops.push([18, n - 11, 7]); r -= n; }
        if (r >= 3) { ops.push([17, r - 3, 3]); r = 0; }
        while (r > 0) { ops.push([0, 0, 0]); r--; }
      } else {
        ops.push([v, 0, 0]);
        let r = run - 1;
        while (r >= 3) { const n = Math.min(6, r); ops.push([16, n - 3, 2]); r -= n; }
        while (r > 0) { ops.push([v, 0, 0]); r--; }
      }
      i += run;
    }
    const codeFreq = new Uint32Array(19);
    for (const [sym] of ops) codeFreq[sym]++;
    const clLengths = lengthLimitedLengths(codeFreq, 7);
    const clCodes = canonCodes(clLengths);
    let dynBits = 3 + 14;
    const ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
    let lastNonZero = 18;
    while (lastNonZero > 4 && clLengths[ORDER[lastNonZero]] === 0) lastNonZero--;
    dynBits += 4 + 3 * (lastNonZero + 1);
    for (const [sym, extra, ebits] of ops) dynBits += clLengths[sym] + ebits;
    for (let t = startT; t < tpos; t++) {
      if (tokens[t][0] === 0) dynBits += litLengths[tokens[t][2]];
      else dynBits += litLengths[257 + lenCode(tokens[t][0])] + DIST_EXT[distCode(tokens[t][2])] + distLengths[distCode(tokens[t][2])];
    }
    dynBits += litLengths[256] + 7;
    const useDynamic = dynBits < fixedBits;
    const w = new BitWriter();
    w.put(b === totalBlocks - 1 ? 1 : 0, 1);
    if (useDynamic) {
      w.put(2, 2);
      w.put(maxLit - 256, 5); // HLIT = (maxLit+1) - 257
      w.put(maxDist, 5);
      w.put(lastNonZero - 3, 4);
      for (let i = 0; i <= lastNonZero; i++) w.put(clLengths[ORDER[i]], 3);
      for (const [sym, extra, ebits] of ops) {
        w.putCode(clCodes[sym], clLengths[sym]);
        if (ebits > 0) w.put(extra, ebits);
      }
      for (let t = startT; t < tpos; t++) {
        if (tokens[t][0] === 0) w.putCode(litCodes[tokens[t][2]], litLengths[tokens[t][2]]);
        else {
          const len = tokens[t][0], d = tokens[t][2];
          const lc = lenCode(len), dc = distCode(d);
          w.putCode(litCodes[257 + lc], litLengths[257 + lc]);
          w.put(len - LEN_BASE[lc], LEN_EXT[lc]);
          w.putCode(distCodes[dc], distLengths[dc]);
          w.put(d - DIST_BASE[dc], DIST_EXT[dc]);
        }
      }
      w.putCode(litCodes[256], litLengths[256]);
    } else {
      w.put(1, 2);
      for (let t = startT; t < tpos; t++) {
        if (tokens[t][0] === 0) w.putCode(LIT_CODE[tokens[t][2]], LIT_BITS[tokens[t][2]]);
        else {
          const len = tokens[t][0], d = tokens[t][2];
          const lc = lenCode(len), dc = distCode(d);
          w.putCode(LIT_CODE[257 + lc], LIT_BITS[257 + lc]);
          w.put(len - LEN_BASE[lc], LEN_EXT[lc]);
          w.putCode(dc, 5); // fixed distance codes are 5-bit codes equal to the code value
          w.put(d - DIST_BASE[dc], DIST_EXT[dc]);
        }
      }
      w.putCode(LIT_CODE[256], LIT_BITS[256]);
    }
    w.align();
    chunks.push(Uint8Array.from(w.bytes));
    bpos = bEnd;
  }
  const total = chunks.reduce((s, c) => s + c.length, 0);
  const out = new Uint8Array(total);
  let at = 0;
  for (const c of chunks) { out.set(c, at); at += c.length; }
  return out;
}
function zlibWrap(deflateBytes, adler) {
  const out = new Uint8Array(deflateBytes.length + 6);
  out[0] = 0x78; out[1] = 0x9c;
  out.set(deflateBytes, 2);
  const view = new DataView(out.buffer);
  view.setUint32(deflateBytes.length + 2, adler);
  return out;
}
function tokenize(data, maxChain = MAX_CHAIN) {
  const n = data.length;
  const tokens = [];
  const head = new Int32Array(1 << 15).fill(-1);
  const prev = new Int32Array(n);
  const hashAt = (p) => (((data[p] << 10) ^ (data[p + 1] << 5) ^ data[p + 2]) & 32767);
  function findMatch(p, limit) {
    const maxLen = Math.min(258, limit);
    let bestLen = 0, bestDist = 0;
    let cand = head[hashAt(p)];
    if (cand === p) cand = prev[cand]; // the position itself was just inserted; skip it
    let chain = maxChain;
    while (cand !== -1 && chain-- > 0) {
      const d = p - cand;
      if (d > 32768 || d <= 0) break;
      if (data[cand + bestLen] === data[p + bestLen]) {
        let len = 0;
        while (len < maxLen && data[cand + len] === data[p + len]) len++;
        if (len > bestLen) {
          bestLen = len; bestDist = d;
          if (len === maxLen || len >= 32) break;
        }
      }
      cand = prev[cand];
    }
    return [bestLen, bestDist];
  }
  let p = 0;
  while (p < n) {
    let match = [0, 0];
    if (p + 3 <= n) {
      const h = hashAt(p);
      prev[p] = head[h];
      head[h] = p;
      match = findMatch(p, n - p);
      if (match[0] >= 3 && p + 1 + 3 <= n) {
        const h2 = hashAt(p + 1);
        prev[p + 1] = head[h2];
        head[h2] = p + 1;
        const m2 = findMatch(p + 1, n - p - 1);
        if (m2[0] > match[0] + 1 && m2[0] <= MAX_LAZY) {
          tokens.push([0, p, data[p]]);
          p++;
          match = m2;
        }
      }
    }
    if (match[0] >= 3) {
      tokens.push([match[0], p, match[1]]);
      const len = match[0];
      for (let i = 1; i < len; i++) {
        const q = p + i;
        if (q + 3 <= n) {
          const h = hashAt(q);
          prev[q] = head[h];
          head[h] = q;
        }
      }
      p += len;
    } else {
      tokens.push([0, p, data[p]]);
      p++;
    }
  }
  return tokens;
}

// ---------------------------------------------------------------- optimal parse
// DP parse of `data` with costs from a first greedy pass's token frequencies.
// Candidates per position: the longest and nearest matches from the hash chain plus
// structural distances (one pixel, one row, two rows back).
function optimalParse(data, greedyTokens, stride, bpp, maxChain = 16) {
  const n = data.length;
  const litFreq = new Float64Array(288);
  const distFreq = new Float64Array(30);
  let litTotal = 0, distTotal = 0;
  for (const t of greedyTokens) {
    if (t[0] === 0) { litFreq[t[2]]++; litTotal++; }
    else { litFreq[257 + lenCode(t[0])]++; litTotal++; distFreq[distCode(t[2])]++; distTotal++; }
  }
  litFreq[256]++;
  const litCost = new Float64Array(288);
  const distCost = new Float64Array(30);
  for (let i = 0; i < 288; i++) litCost[i] = litFreq[i] > 0 ? -Math.log2(litFreq[i] / (litTotal + 1)) + 0.1 : 14;
  for (let i = 0; i < 30; i++) distCost[i] = distFreq[i] > 0 ? -Math.log2(distFreq[i] / (distTotal + 1)) + 0.1 : 15;
  const lenCostByLen = new Float64Array(259);
  for (let len = 3; len <= 258; len++) {
    const lc = lenCode(len);
    lenCostByLen[len] = litCost[257 + lc] + LEN_EXT[lc];
  }
  const distCostByDist = new Float64Array(32769);
  for (let d = 1; d <= 32768; d++) {
    const dc = distCode(d);
    distCostByDist[d] = distCost[dc] + DIST_EXT[dc];
  }
  const litCostB = new Float64Array(256);
  for (let i = 0; i < 256; i++) litCostB[i] = litCost[i];
  const INF = Infinity;
  const cost = new Float64Array(n + 1).fill(INF);
  const choice = new Int32Array(n + 1).fill(-1);
  const choiceDist = new Int32Array(n + 1).fill(0);
  cost[0] = 0;
  const head = new Int32Array(1 << 15).fill(-1);
  const prev = new Int32Array(n);
  const hashAt = (p) => (((data[p] << 10) ^ (data[p + 1] << 5) ^ data[p + 2]) & 32767);
  const STRUCT_DISTS = [bpp, stride, stride * 2, 1];
  for (let p = 0; p < n; p++) {
    const base = cost[p];
    if (base === INF) continue;
    const lb = litCostB[data[p]] + base;
    if (lb < cost[p + 1]) { cost[p + 1] = lb; choice[p + 1] = 0; }
    if (p + 3 > n) continue;
    const h = hashAt(p);
    prev[p] = head[h];
    head[h] = p;
    const candidates = [];
    const seen = new Set();
    const addCand = (len, d) => {
      if (len < 3 || d <= 0 || d > 32768 || seen.has(d)) return;
      seen.add(d);
      candidates.push([len, d]);
    };
    for (const sd of STRUCT_DISTS) {
      const q = p - sd;
      if (q >= 0) {
        let len = 0;
        const maxL = Math.min(258, n - p);
        while (len < maxL && data[q + len] === data[p + len]) len++;
        addCand(len, sd);
      }
    }
    let cand = head[h];
    if (cand === p) cand = prev[cand];
    let chain = maxChain;
    let bestLen = 0, bestDist = 0, nearestLen = 0, nearestDist = 0;
    while (cand !== -1 && chain-- > 0) {
      const d = p - cand;
      if (d > 32768 || d <= 0) break;
      if (nearestLen === 0 && data[cand] === data[p] && data[cand + 1] === data[p + 1] && data[cand + 2] === data[p + 2]) {
        let len = 0;
        const maxL = Math.min(258, n - p);
        while (len < maxL && data[cand + len] === data[p + len]) len++;
        nearestLen = len; nearestDist = d;
      }
      if (data[cand + bestLen] === data[p + bestLen]) {
        let len = 0;
        const maxL = Math.min(258, n - p);
        while (len < maxL && data[cand + len] === data[p + len]) len++;
        if (len > bestLen) { bestLen = len; bestDist = d; }
        if (len >= 258) break;
      }
      cand = prev[cand];
    }
    addCand(bestLen, bestDist);
    addCand(nearestLen, nearestDist);
    for (const [len, d] of candidates) {
      const dc = distCostByDist[d];
      for (const b of BOUNDS) {
        if (b > len) break;
        const c = base + lenCostByLen[b] + dc;
        if (c < cost[p + b]) { cost[p + b] = c; choice[p + b] = b; choiceDist[p + b] = d; }
      }
      if (len > BOUNDS[BOUNDS.length - 1]) {
        const c = base + lenCostByLen[len] + dc;
        if (c < cost[p + len]) { cost[p + len] = c; choice[p + len] = len; choiceDist[p + len] = d; }
      }
    }
  }
  const tokens = [];
  let p = n;
  while (p > 0) {
    const L = choice[p];
    if (L === 0) { tokens.push([0, p - 1, data[p - 1]]); p--; }
    else if (L > 0) { tokens.push([L, p - L, choiceDist[p]]); p -= L; }
    else { tokens.push([0, p - 1, data[p - 1]]); p--; }
  }
  tokens.reverse();
  return tokens;
}
// Compress the filtered image data. Node zlib level 9 is the reliable baseline; the
// custom optimal-parsing DP is tried as a bonus and kept only when it is smaller and
// validates by inflation, so the output is always a valid PNG.
function validDeflate(raw, def) {
  try {
    const back = inflateSync(zlibWrap(def, adler32(raw)));
    return back.length === raw.length && back.every((v, i) => v === raw[i]);
  } catch { return false; }
}
function zlib9Raw(raw) {
  const z = deflateSync(raw, { level: 9 });
  return z.subarray(2, z.length - 4);
}
function compressData(raw, stride, bpp, tryDp) {
  let best = zlib9Raw(raw);
  if (!tryDp) return best;
  try {
    const greedyTokens = tokenize(raw, 512);
    const greedy = deflateTokens(raw, greedyTokens, {});
    if (validDeflate(raw, greedy) && greedy.length < best.length) best = greedy;
    const dpTokens = optimalParse(raw, greedyTokens, stride, bpp, 16);
    const dp = deflateTokens(raw, dpTokens, {});
    if (validDeflate(raw, dp) && dp.length < best.length) best = dp;
  } catch { /* keep the zlib-9 baseline */ }
  return best;
}

// ---------------------------------------------------------------- per image
function compressImage(rgba, width, height) {
  const forms = formsOf(rgba);
  // Rank forms and filter strategies by node zlib level 6; only run the expensive
  // custom deflate on the forms that are close to the best.
  const ranked = [];
  for (const form of forms) {
    let bestRaw = null, bestSize = Infinity;
    const modes = [0, 2, 4, 'minsum'];
    if (form.ct === 0) modes.push('brute');
    for (const mode of modes) {
      const raw = filterImage(form.samples, width, height, form.bpp, mode);
      const size = deflateSync(raw, { level: 6 }).length;
      if (size < bestSize) { bestSize = size; bestRaw = raw; }
    }
    ranked.push({ form, raw: bestRaw, size: bestSize });
  }
  ranked.sort((a, b) => a.size - b.size);
  const bestSize = ranked[0].size;
  let bestPng = null;
  for (const { form, raw } of ranked) {
    if (raw.length > 0 && bestSize > 0 && ranked[0].size > 0) {
      // skip forms that are clearly worse than the best by the zlib-6 proxy
      if (form !== ranked[0].form && ranked.find((r) => r.form === form).size > bestSize * 1.2) continue;
    }
    const stride = width * form.bpp;
    const def = compressData(raw, stride, form.bpp, false); // v1: zlib-9 only
    const png = writePng(width, height, form.ct, form.plte, form.trns, zlibWrap(def, adler32(raw)));
    if (bestPng === null || png.length < bestPng.length) bestPng = png;
  }
  return bestPng;
}

// ---------------------------------------------------------------- driver
const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(inputDir).filter((d) => /^[a-zA-Z0-9]+$/.test(d)).sort();
for (const id of ids) {
  const { w, h, rgba } = decodePng(readFileSync(join(inputDir, id, 'image.png')));
  const png = compressImage(rgba, w, h);
  const outDir = join(outputDir, id);
  mkdirSync(outDir, { recursive: true });
  writeFileSync(join(outDir, 'image.png'), png);
}
