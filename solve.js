const FORMAT = "makefun-diff/1";
const CONTEXT = 3;
const KEEP = "=";
const DELETE = "-";
const INSERT = "+";

let vBuf = new Int32Array(131072);
let vStepBuf = new Int32Array(131072);
let stepKind = new Uint8Array(8388608);
let stepCount = new Int32Array(8388608);
let stepPrev = new Int32Array(8388608);
let oldIdsBuf = new Int32Array(65536);
let newIdsBuf = new Int32Array(65536);

// Reusable open-addressing hash table for string -> int32 ID interning
let htCap = 65536;
let htHash = new Int32Array(htCap);
let htId = new Int32Array(htCap);
let htStr = new Array(htCap);

function ensureHt(needed) {
  if (htCap < needed * 2) {
    while (htCap < needed * 2) htCap <<= 1;
    htHash = new Int32Array(htCap);
    htId = new Int32Array(htCap);
    htStr = new Array(htCap);
  }
}

function internLines(a, aOff, aLen, b, bOff, bLen) {
  const total = aLen + bLen;
  ensureHt(total + 16);
  const mask = htCap - 1;
  const hh = htHash, hi = htId, hs = htStr;
  hh.fill(0);
  let nextId = 1;

  for (let i = 0; i < aLen; i++) {
    const s = a[aOff + i];
    const slen = s.length;
    let h = 2166136261;
    // Sample up to 64 chars + length for fast, collision-free hash
    const step = slen > 64 ? (slen >> 5) : 1;
    for (let c = 0; c < slen; c += step) {
      h = Math.imul(h ^ s.charCodeAt(c), 16777619);
    }
    h = Math.imul(h ^ slen, 16777619) | 1; // non-zero sentinel

    let slot = (h >>> 1) & mask;
    while (true) {
      const existingH = hh[slot];
      if (existingH === 0) {
        hh[slot] = h;
        hs[slot] = s;
        hi[slot] = nextId;
        oldIdsBuf[i] = nextId++;
        break;
      }
      if (existingH === h && hs[slot] === s) {
        oldIdsBuf[i] = hi[slot];
        break;
      }
      slot = (slot + 1) & mask;
    }
  }

  for (let i = 0; i < bLen; i++) {
    const s = b[bOff + i];
    const slen = s.length;
    let h = 2166136261;
    const step = slen > 64 ? (slen >> 5) : 1;
    for (let c = 0; c < slen; c += step) {
      h = Math.imul(h ^ s.charCodeAt(c), 16777619);
    }
    h = Math.imul(h ^ slen, 16777619) | 1;

    let slot = (h >>> 1) & mask;
    while (true) {
      const existingH = hh[slot];
      if (existingH === 0) {
        hh[slot] = h;
        hs[slot] = s;
        hi[slot] = nextId;
        newIdsBuf[i] = nextId++;
        break;
      }
      if (existingH === h && hs[slot] === s) {
        newIdsBuf[i] = hi[slot];
        break;
      }
      slot = (slot + 1) & mask;
    }
  }
}

function ensureV(size) {
  if (vBuf.length < size) {
    const next = Math.max(size, vBuf.length * 2);
    vBuf = new Int32Array(next);
    vStepBuf = new Int32Array(next);
  }
}

function ensureSteps(size) {
  if (stepKind.length < size) {
    const next = Math.max(size, stepKind.length * 2);
    const sk = new Uint8Array(next); sk.set(stepKind); stepKind = sk;
    const sc = new Int32Array(next); sc.set(stepCount); stepCount = sc;
    const sp = new Int32Array(next); sp.set(stepPrev); stepPrev = sp;
  }
}

function tokenize(text) {
  const len = text.length;
  if (len === 0) return [];
  const lines = [];
  let start = 0;
  let nl = text.indexOf("\n", 0);
  while (nl !== -1) {
    lines.push(text.slice(start, nl + 1));
    start = nl + 1;
    nl = text.indexOf("\n", start);
  }
  if (start < len) lines.push(text.slice(start));
  return lines;
}

function buildRuns(head) {
  const runs = [];
  const sk = stepKind, sc = stepCount, sp = stepPrev;
  for (let c = head; c !== 0; c = sp[c]) {
    const k = sk[c];
    const cnt = sc[c];
    const kind = k === 0 ? KEEP : (k === 1 ? DELETE : INSERT);
    const len = runs.length;
    if (len > 0 && runs[len - 1].kind === kind) runs[len - 1].count += cnt;
    else runs.push({ kind, count: cnt });
  }
  runs.reverse();
  return runs;
}

function editRunsInt(oldIds, oldLen, newIds, newLen) {
  const maxEdit = oldLen + newLen;
  const offset = maxEdit + 1;
  const totalDiags = 2 * maxEdit + 3;
  ensureV(totalDiags);

  const v = vBuf, heads = vStepBuf;
  let sk = stepKind, sc = stepCount, sp = stepPrev, cap = sk.length, ptr = 1;

  let oldPos0 = -1, newPos0 = -1, common0 = 0;
  while (newPos0 + 1 < newLen && oldPos0 + 1 < oldLen && oldIds[oldPos0 + 1] === newIds[newPos0 + 1]) {
    newPos0++; oldPos0++; common0++;
  }
  let head0 = 0;
  if (common0 > 0) {
    sk[ptr] = 0; sc[ptr] = common0; sp[ptr] = 0; head0 = ptr++;
  }
  if (oldPos0 + 1 >= oldLen && newPos0 + 1 >= newLen) return buildRuns(head0);

  v[offset - 1] = -2;
  v[offset] = oldPos0;
  heads[offset] = head0;
  v[offset + 1] = -2;

  let kMin = 0, kMax = 0;

  for (let d = 1; d <= maxEdit; d++) {
    const nextKMin = Math.max(-newLen, kMin - 1);
    const nextKMax = Math.min(oldLen, kMax + 1);
    const kStart = nextKMin + (((nextKMin + d) & 1) !== 0 ? 1 : 0);
    const kEnd = nextKMax - (((nextKMax + d) & 1) !== 0 ? 1 : 0);

    v[offset + kStart - 2] = -2;
    v[offset + kStart - 1] = -2;
    v[offset + kEnd + 1] = -2;
    v[offset + kEnd + 2] = -2;

    const needed = ptr + (kEnd - kStart + 4);
    if (needed >= cap) { ensureSteps(needed); sk = stepKind; sc = stepCount; sp = stepPrev; cap = sk.length; }

    let activeMin = 1e9, activeMax = -1e9;

    for (let k = kStart; k <= kEnd; k += 2) {
      const idxRem = offset + k - 1, idxAdd = offset + k + 1;
      const remOld = v[idxRem], remHead = heads[idxRem];
      const addOld = v[idxAdd], addHead = heads[idxAdd];
      if (remOld !== -2) { v[idxRem] = -2; heads[idxRem] = 0; }

      const canRemove = remOld !== -2 && remOld + 1 < oldLen;
      const canAdd = addOld !== -2 && addOld - k < newLen;
      if (!canRemove && !canAdd) { v[offset + k] = -2; heads[offset + k] = 0; continue; }

      if (k < activeMin) activeMin = k;
      if (k > activeMax) activeMax = k;

      const byDeletion = canRemove ? remOld + 1 : -2;
      const byInsertion = canAdd ? addOld : -2;
      let oldPos, head;
      if (byDeletion >= byInsertion) {
        oldPos = remOld + 1;
        sk[ptr] = 1; sc[ptr] = 1; sp[ptr] = remHead;
        head = ptr++;
      } else {
        oldPos = addOld;
        sk[ptr] = 2; sc[ptr] = 1; sp[ptr] = addHead;
        head = ptr++;
      }

      let newPos = oldPos - k, common = 0;
      while (newPos + 1 < newLen && oldPos + 1 < oldLen && oldIds[oldPos + 1] === newIds[newPos + 1]) {
        newPos++; oldPos++; common++;
      }
      if (common > 0) { sk[ptr] = 0; sc[ptr] = common; sp[ptr] = head; head = ptr++; }
      if (oldPos + 1 >= oldLen && newPos + 1 >= newLen) return buildRuns(head);
      v[offset + k] = oldPos; heads[offset + k] = head;
    }
    kMin = activeMin;
    kMax = activeMax;
  }
  throw new Error("makefun-diff: the search ended without reaching both ends");
}

export function run(input) {
  if (input === null || typeof input !== "object" || typeof input.old !== "string" || typeof input.new !== "string") {
    throw new TypeError("makefun-diff: the input is { old, new }, two strings");
  }
  const oldStr = input.old, newStr = input.new;
  if (oldStr === newStr) {
    if (oldStr.length === 0) return FORMAT + " old=0 new=0 hunks=0 deleted=0 inserted=0\n";
    let linesCount = 0, nl = oldStr.indexOf("\n", 0);
    while (nl !== -1) { linesCount++; nl = oldStr.indexOf("\n", nl + 1); }
    if (oldStr.charCodeAt(oldStr.length - 1) !== 10) linesCount++;
    return FORMAT + " old=" + linesCount + " new=" + linesCount + " hunks=0 deleted=0 inserted=0\n";
  }

  const a = tokenize(oldStr), b = tokenize(newStr);
  const n = a.length, m = b.length;
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;

  const midOldLen = n - prefix - suffix, midNewLen = m - prefix - suffix;
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  if (midOldLen === 0 && midNewLen > 0) runs.push({ kind: INSERT, count: midNewLen });
  else if (midNewLen === 0 && midOldLen > 0) runs.push({ kind: DELETE, count: midOldLen });
  else if (midOldLen > 0 && midNewLen > 0) {
    if (oldIdsBuf.length < midOldLen) oldIdsBuf = new Int32Array(Math.max(midOldLen, oldIdsBuf.length * 2));
    if (newIdsBuf.length < midNewLen) newIdsBuf = new Int32Array(Math.max(midNewLen, newIdsBuf.length * 2));
    internLines(a, prefix, midOldLen, b, prefix, midNewLen);
    const midRuns = editRunsInt(oldIdsBuf, midOldLen, newIdsBuf, midNewLen);
    for (let i = 0; i < midRuns.length; i++) runs.push(midRuns[i]);
  }
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  const changes = [];
  let o = 0, p = 0, deleted = 0, inserted = 0;
  for (let i = 0; i < runs.length; i++) {
    const r = runs[i];
    if (r.kind === KEEP) { o += r.count; p += r.count; continue; }
    let c = changes.length > 0 ? changes[changes.length - 1] : undefined;
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) { c = { o, p, dels: 0, ins: 0 }; changes.push(c); }
    if (r.kind === DELETE) { c.dels += r.count; o += r.count; deleted += r.count; }
    else { c.ins += r.count; p += r.count; inserted += r.count; }
  }

  const hunks = [];
  for (let i = 0; i < changes.length; i++) {
    const c = changes[i];
    const h = hunks.length > 0 ? hunks[hunks.length - 1] : undefined;
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  const out = [FORMAT + " old=" + n + " new=" + m + " hunks=" + hunks.length + " deleted=" + deleted + " inserted=" + inserted + "\n"];
  for (let hi = 0; hi < hunks.length; hi++) {
    const h = hunks[hi], first = h[0], last = h[h.length - 1];
    const oldStart = first.o > CONTEXT ? first.o - CONTEXT : 0;
    const newStart = first.p - (first.o - oldStart);
    const remAfter = n - (last.o + last.dels);
    const after = remAfter < CONTEXT ? remAfter : CONTEXT;
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push("@ " + (oldStart + 1) + " " + (oldEnd - oldStart) + " " + (newStart + 1) + " " + (newEnd - newStart) + "\n");
    let at = oldStart;
    for (let ci = 0; ci < h.length; ci++) {
      const c = h[ci];
      for (; at < c.o; at++) { const l = a[at]; out.push(l.charCodeAt(l.length - 1) === 10 ? "=" + l : "=" + l + "\n%\n"); }
      for (let i = 0; i < c.dels; i++) { const l = a[c.o + i]; out.push(l.charCodeAt(l.length - 1) === 10 ? "-" + l : "-" + l + "\n%\n"); }
      for (let i = 0; i < c.ins; i++) { const l = b[c.p + i]; out.push(l.charCodeAt(l.length - 1) === 10 ? "+" + l : "+" + l + "\n%\n"); }
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) { const l = a[at]; out.push(l.charCodeAt(l.length - 1) === 10 ? "=" + l : "=" + l + "\n%\n"); }
  }
  return out.join("");
}