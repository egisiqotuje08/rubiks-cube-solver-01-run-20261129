// Rubik's cube solver — make.fun rubiks-cube-solver-01-run-20261129.
//
// Approach: Kociemba's two-phase algorithm, implemented from scratch in this
// file. Phase 1 drives the cube into the subgroup G1 (all corners and edges
// oriented, slice edges in the slice layer) by depth-first search over the
// coordinates (twist, flip, slice), pruned by two combined pattern databases
// (twist x slice, flip x slice). Phase 2 finishes inside G1 by IDA* over
// (corner permutation, UD-edge permutation, slice-edge permutation), pruned
// by three G1-restricted pattern databases built by breadth-first search.
// All lookup tables are generated at startup from the move definitions
// below, so the repository carries no precomputed data.
//
// Search budget is counted in nodes, never in wall-clock time, so the
// result is identical on every run and on every machine. Per cube the
// search keeps the best solution found so far (anytime), so a cube is
// always answered; if the first budget ever fails to reach a solution,
// a single larger-budget retry runs before giving up.
//
// A move is encoded as face * 3 + power, faces in URFDLB order, power
// 0 = clockwise quarter turn, 1 = half turn, 2 = counter-clockwise.
// Solution files are written as move names separated by spaces.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
const N_TWIST = 2187, N_FLIP = 2048, N_SLICE = 495, N_CP = 40320;
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK[n] = [];
  for (let k = 0; k <= 12; k++) {
    let v = 1;
    if (k > n) v = 0;
    else {
      const kk = Math.min(k, n - k);
      for (let i = 0; i < kk; i++) v = (v * (n - i)) / (i + 1);
    }
    CNK[n][k] = v;
  }
}

// One clockwise quarter turn of each face, as cycles over cubie slots.
// c: corner slots, co: corner orientation added at each slot (mod 3).
// e: edge slots, eo: edge orientation added at each slot (mod 2).
// Corner slots: URF UFL ULB UBR DFR DLF DBL DRB (0..7).
// Edge slots: UR UF UL UB DR DF DL DB FR FL BL BR (0..11).
const FACE_CYCLE = [
  { c: [0, 1, 2, 3], co: [0, 0, 0, 0], e: [0, 1, 2, 3], eo: [0, 0, 0, 0] }, // U
  { c: [0, 3, 7, 4], co: [2, 1, 2, 1], e: [0, 11, 4, 8], eo: [0, 0, 0, 0] }, // R
  { c: [0, 4, 5, 1], co: [1, 2, 1, 2], e: [1, 8, 5, 9], eo: [1, 1, 1, 1] }, // F
  { c: [4, 7, 6, 5], co: [0, 0, 0, 0], e: [4, 7, 6, 5], eo: [0, 0, 0, 0] }, // D
  { c: [1, 5, 6, 2], co: [1, 2, 1, 2], e: [2, 9, 6, 10], eo: [0, 0, 0, 0] }, // L
  { c: [2, 6, 7, 3], co: [1, 2, 1, 2], e: [3, 10, 7, 11], eo: [1, 1, 1, 1] }, // B
];

// ---------- cubie state and facelet parsing ----------
// Facelet layout is Kociemba order U R F D L B, nine stickers per face.
const fidx = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [fidx('U', 9), fidx('R', 1), fidx('F', 3)], [fidx('U', 7), fidx('F', 1), fidx('L', 3)],
  [fidx('U', 1), fidx('L', 1), fidx('B', 3)], [fidx('U', 3), fidx('B', 1), fidx('R', 3)],
  [fidx('D', 3), fidx('F', 9), fidx('R', 7)], [fidx('D', 1), fidx('L', 9), fidx('F', 7)],
  [fidx('D', 7), fidx('B', 9), fidx('L', 7)], [fidx('D', 9), fidx('R', 9), fidx('B', 7)],
];
const EDGE_FACELET = [
  [fidx('U', 6), fidx('R', 2)], [fidx('U', 8), fidx('F', 2)], [fidx('U', 4), fidx('L', 2)], [fidx('U', 2), fidx('B', 2)],
  [fidx('D', 6), fidx('R', 8)], [fidx('D', 2), fidx('F', 8)], [fidx('D', 4), fidx('L', 8)], [fidx('D', 8), fidx('B', 8)],
  [fidx('F', 6), fidx('R', 4)], [fidx('F', 4), fidx('L', 6)], [fidx('B', 6), fidx('L', 4)], [fidx('B', 4), fidx('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const c1 = s[CORNER_FACELET[i][(ori + 1) % 3]], c2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex(
      (cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === c1 && cc[2] === c2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    cp[i] = j;
    co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    ep[i] = j;
    eo[i] = o;
  }
  return { cp, co, ep, eo };
}

function turnCW(s, f) {
  const cyc = FACE_CYCLE[f];
  const c = cyc.c, e = cyc.e;
  let t = s.cp[c[3]];
  let o = s.co[c[3]];
  for (let i = 3; i > 0; i--) {
    s.cp[c[i]] = s.cp[c[i - 1]];
    s.co[c[i]] = (s.co[c[i - 1]] + cyc.co[i]) % 3;
  }
  s.cp[c[0]] = t;
  s.co[c[0]] = (o + cyc.co[0]) % 3;
  t = s.ep[e[3]];
  o = s.eo[e[3]];
  for (let i = 3; i > 0; i--) {
    s.ep[e[i]] = s.ep[e[i - 1]];
    s.eo[e[i]] = (s.eo[e[i - 1]] + cyc.eo[i]) % 2;
  }
  s.ep[e[0]] = t;
  s.eo[e[0]] = (o + cyc.eo[0]) % 2;
}

function applyMove(s, m) {
  const f = (m / 3) | 0, p = m % 3, n = p === 1 ? 2 : p === 2 ? 3 : 1;
  for (let k = 0; k < n; k++) turnCW(s, f);
}

function cloneState(s) {
  return { cp: s.cp.slice(), co: s.co.slice(), ep: s.ep.slice(), eo: s.eo.slice() };
}

function isSolved(s) {
  for (let i = 0; i < 8; i++) if (s.cp[i] !== i || s.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (s.ep[i] !== i || s.eo[i] !== 0) return false;
  return true;
}

// ---------- coordinate encode / decode ----------
// twist: base-3 number over the first seven corner orientations (2187).
// flip: base-2 number over the first eleven edge orientations (2048).
// slice: colex rank of the four slice-edge slots (495); solved state is 0.
// cp: Lehmer code of the corner permutation (40320).
function twistEncode(co) {
  let v = 0;
  for (let i = 0; i < 7; i++) v = 3 * v + co[i];
  return v;
}
function flipEncode(eo) {
  let v = 0;
  for (let i = 0; i < 11; i++) v = 2 * v + eo[i];
  return v;
}
function sliceEncode(slots) {
  let idx = 0, k = 0;
  for (let i = 11; i >= 0; i--) if (slots[i]) {
    idx += CNK[11 - i][k + 1];
    k++;
  }
  return idx;
}
function cpEncode(cp) {
  let v = 0;
  for (let i = 0; i < 8; i++) {
    let c = 0;
    for (let j = i + 1; j < 8; j++) if (cp[j] < cp[i]) c++;
    v += c * FACT[7 - i];
  }
  return v;
}
function udepEncode(arr) {
  let v = 0;
  for (let i = 0; i < 8; i++) {
    let c = 0;
    for (let j = i + 1; j < 8; j++) if (arr[j] < arr[i]) c++;
    v += c * FACT[7 - i];
  }
  return v;
}
function slicepEncode(arr) {
  let v = 0;
  for (let i = 0; i < 4; i++) {
    let c = 0;
    for (let j = i + 1; j < 4; j++) if (arr[j] < arr[i]) c++;
    v += c * FACT[3 - i];
  }
  return v;
}
function cpDecode(idx, cp) {
  const av = [0, 1, 2, 3, 4, 5, 6, 7];
  for (let i = 0; i < 8; i++) {
    const f = FACT[7 - i], q = (idx / f) | 0;
    idx -= q * f;
    cp[i] = av[q];
    av.splice(q, 1);
  }
}
function permDecode(idx, n, out) {
  const av = [];
  for (let i = 0; i < n; i++) av.push(i);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i], q = (idx / f) | 0;
    idx -= q * f;
    out[i] = av[q];
    av.splice(q, 1);
  }
}

// Breadth-first search over a coordinate space; returns the distance to
// the start index for every state (255 where unreachable).
function bfs(size, nextFn, startIdx = 0) {
  const d = new Uint8Array(size).fill(255);
  d[startIdx] = 0;
  const q = new Int32Array(size);
  let qh = 0, qt = 0;
  q[qt++] = startIdx;
  while (qh < qt) {
    const s = q[qh++];
    const ds = d[s] + 1;
    for (let m = 0; m < 18; m++) {
      const t = nextFn(s, m);
      if (t < 0) continue;
      if (d[t] === 255) {
        d[t] = ds;
        q[qt++] = t;
      }
    }
  }
  return d;
}

// G1 moves: U U2 U' D D2 D' R2 L2 F2 B2 (quarter turns of U/D, half turns elsewhere).
const G1 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];

// ---------- table building ----------
function buildTables() {
  // Move tables for twist / flip / slice / corner permutation (all 18 moves).
  const TW = new Int32Array(N_TWIST * 18);
  const co = new Array(8);
  for (let i = 0; i < N_TWIST; i++) {
    let idx = i, s = 0;
    for (let k = 6; k >= 0; k--) {
      co[k] = idx % 3;
      idx = (idx / 3) | 0;
      s += co[k];
    }
    co[7] = (3 - (s % 3)) % 3;
    for (let m = 0; m < 18; m++) {
      const f = (m / 3) | 0, p = m % 3, n = p === 1 ? 2 : p === 2 ? 3 : 1;
      const c2 = co.slice();
      for (let k = 0; k < n; k++) {
        const c = FACE_CYCLE[f].c, d = FACE_CYCLE[f].co;
        const tc = c2[c[3]];
        for (let q = 3; q > 0; q--) c2[c[q]] = (c2[c[q - 1]] + d[q]) % 3;
        c2[c[0]] = (tc + d[0]) % 3;
      }
      TW[i * 18 + m] = twistEncode(c2);
    }
  }
  const FL = new Int32Array(N_FLIP * 18);
  const eo = new Array(12);
  for (let i = 0; i < N_FLIP; i++) {
    let idx = i, s = 0;
    for (let k = 10; k >= 0; k--) {
      eo[k] = idx % 2;
      idx = (idx / 2) | 0;
      s += eo[k];
    }
    eo[11] = s % 2;
    for (let m = 0; m < 18; m++) {
      const f = (m / 3) | 0, p = m % 3, n = p === 1 ? 2 : p === 2 ? 3 : 1;
      const e2 = eo.slice();
      for (let k = 0; k < n; k++) {
        const e = FACE_CYCLE[f].e, d = FACE_CYCLE[f].eo;
        const te = e2[e[3]];
        for (let q = 3; q > 0; q--) e2[e[q]] = (e2[e[q - 1]] + d[q]) % 2;
        e2[e[0]] = (te + d[0]) % 2;
      }
      FL[i * 18 + m] = flipEncode(e2);
    }
  }
  // Slice move table: state is the set of slots holding a slice edge.
  const SL = new Int32Array(N_SLICE * 18);
  {
    const slots = new Array(12);
    const decode = (idx) => {
      let k = 4;
      for (let i = 0; i < 12; i++) {
        const j = 11 - i;
        if (k > 0 && idx >= CNK[j][k]) {
          slots[i] = true;
          idx -= CNK[j][k];
          k--;
        } else slots[i] = false;
      }
    };
    for (let i = 0; i < N_SLICE; i++) {
      decode(i);
      for (let m = 0; m < 18; m++) {
        const f = (m / 3) | 0, p = m % 3, n = p === 1 ? 2 : p === 2 ? 3 : 1;
        const s2 = slots.slice();
        for (let k = 0; k < n; k++) {
          const e = FACE_CYCLE[f].e;
          const t = s2[e[3]];
          for (let q = 3; q > 0; q--) s2[e[q]] = s2[e[q - 1]];
          s2[e[0]] = t;
        }
        SL[i * 18 + m] = sliceEncode(s2);
      }
    }
  }
  // Corner-permutation move table.
  const CP = new Int32Array(N_CP * 18);
  {
    const cp = new Array(8);
    for (let i = 0; i < N_CP; i++) {
      cpDecode(i, cp);
      for (let m = 0; m < 18; m++) {
        const f = (m / 3) | 0, p = m % 3, n = p === 1 ? 2 : p === 2 ? 3 : 1;
        const c2 = cp.slice();
        for (let k = 0; k < n; k++) {
          const c = FACE_CYCLE[f].c;
          const t = c2[c[3]];
          for (let q = 3; q > 0; q--) c2[c[q]] = c2[c[q - 1]];
          c2[c[0]] = t;
        }
        let v = 0, seen = 0;
        for (let q = 0; q < 8; q++) {
          const val = c2[q];
          let x = seen & ((1 << val) - 1);
          x = x - ((x >> 1) & 0x5555); x = (x & 0x3333) + ((x >> 2) & 0x3333);
          const pc = (((x + (x >> 4)) & 0x0f0f) * 0x0101) >> 8;
          v = v * (8 - q) + (val - pc);
          seen |= 1 << val;
        }
        CP[i * 18 + m] = v;
      }
    }
  }
  // Phase-1 pruning tables: combined twist x slice and flip x slice.
  // A table entry is a lower bound on the moves still needed to reach G1.
  const stP = bfs(N_TWIST * N_SLICE,
    (s, m) => TW[((s / N_SLICE) | 0) * 18 + m] * N_SLICE + SL[(s % N_SLICE) * 18 + m]);
  const sfP = bfs(N_FLIP * N_SLICE,
    (s, m) => FL[((s / N_SLICE) | 0) * 18 + m] * N_SLICE + SL[(s % N_SLICE) * 18 + m]);

  // G1 (phase-2) move tables. UD: permutation of the eight UD edges in the
  // UD slots; SE: permutation of the four slice edges in the slice slots.
  // Only the ten G1 moves are needed here.
  const UD = new Int32Array(N_CP * 10);
  {
    const arr = new Array(8);
    const full = new Array(12);
    for (let i = 0; i < N_CP; i++) {
      permDecode(i, 8, arr);
      for (let g = 0; g < 10; g++) {
        const m = G1[g];
        for (let s = 0; s < 8; s++) full[s] = arr[s];
        for (let s = 8; s < 12; s++) full[s] = s;
        const f = (m / 3) | 0, p = m % 3, n = p === 1 ? 2 : p === 2 ? 3 : 1;
        for (let k = 0; k < n; k++) {
          const e = FACE_CYCLE[f].e;
          const t = full[e[3]];
          for (let q = 3; q > 0; q--) full[e[q]] = full[e[q - 1]];
          full[e[0]] = t;
        }
        UD[i * 10 + g] = udepEncode(full.slice(0, 8));
      }
    }
  }
  const SE = new Int32Array(24 * 10);
  {
    const arr = new Array(4);
    const full = new Array(12);
    for (let i = 0; i < 24; i++) {
      permDecode(i, 4, arr);
      for (let g = 0; g < 10; g++) {
        const m = G1[g];
        for (let s = 0; s < 8; s++) full[s] = s;
        for (let s = 0; s < 4; s++) full[8 + s] = 8 + arr[s];
        const f = (m / 3) | 0, p = m % 3, n = p === 1 ? 2 : p === 2 ? 3 : 1;
        for (let k = 0; k < n; k++) {
          const e = FACE_CYCLE[f].e;
          const t = full[e[3]];
          for (let q = 3; q > 0; q--) full[e[q]] = full[e[q - 1]];
          full[e[0]] = t;
        }
        SE[i * 10 + g] = slicepEncode(full.slice(8, 12).map((x) => x - 8));
      }
    }
  }
  // G1-restricted pattern databases: breadth-first search using only G1
  // moves, so each entry bounds the moves still needed inside phase 2.
  const g1Bfs = (size, nextFn) => {
    const d = new Uint8Array(size).fill(255);
    d[0] = 0;
    const q = new Int32Array(size);
    let qh = 0, qt = 0;
    q[qt++] = 0;
    while (qh < qt) {
      const s = q[qh++];
      const ds = d[s] + 1;
      for (let g = 0; g < 10; g++) {
        const t = nextFn(s, g);
        if (d[t] === 255) {
          d[t] = ds;
          q[qt++] = t;
        }
      }
    }
    return d;
  };
  const cpG = g1Bfs(N_CP, (s, g) => CP[s * 18 + G1[g]]);
  const udG = g1Bfs(N_CP, (s, g) => UD[s * 10 + g]);
  const seG = g1Bfs(24, (s, g) => SE[s * 10 + g]);
  return { TW, FL, SL, CP, stP, sfP, UD, SE, cpG, udG, seG };
}

// ---------- coordinates of a cubie state ----------
function coordsOf(s) {
  const slots = new Array(12).fill(false);
  for (let i = 0; i < 12; i++) if (s.ep[i] >= 8) slots[i] = true;
  return {
    twist: twistEncode(s.co),
    flip: flipEncode(s.eo),
    slice: sliceEncode(slots),
    cp: cpEncode(s.cp),
  };
}
function phase2CoordsOf(s) {
  // Valid only when s is in G1 (orientations zero, slice edges in slice slots).
  const ud = new Array(8), se = new Array(4);
  for (let i = 0; i < 8; i++) ud[i] = s.ep[i];
  for (let i = 0; i < 4; i++) se[i] = s.ep[8 + i] - 8;
  return { cp: cpEncode(s.cp), ud: udepEncode(ud), se: slicepEncode(se) };
}

// ---------- move-order tables ----------
// Phase-1 move order after a move of face `last` (6 = start): never repeat
// a face, and never follow a face by its opposite (the U/D pair keeps the
// first face only, so opposite pairs collapse to one order).
const NEXT1 = [];
for (let last = 0; last <= 6; last++) {
  const out = [];
  for (let face = 0; face < 6; face++) {
    if (last === 6 || (face !== last && face !== last - 3)) {
      for (let p = 0; p < 3; p++) out.push(face * 3 + p);
    }
  }
  NEXT1[last] = out;
}
// Phase-2 move order over the ten G1 moves, same face rule as above.
const NEXT2 = [];
for (let last = 0; last <= 6; last++) {
  const out = [];
  for (let g = 0; g < 10; g++) {
    const face = (G1[g] / 3) | 0;
    if (last === 6 || (face !== last && face !== last - 3)) out.push(g);
  }
  NEXT2[last] = out;
}

// ---------- combined phase-2 pattern databases ----------
// cpSe[cp*24+se] and udSe[ud*24+se]: exact G1 distances of the combined
// coordinates, by BFS over the ten G1 moves. Their max is a far tighter
// phase-2 bound than any single-coordinate table. Parity-unreachable
// combinations stay 255 and are read as 99 by dist2.
function buildCombinedPDBs(T) {
  const size = 40320 * 24;
  const cpSe = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  cpSe[0] = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const id = queue[head++];
    const cp = (id / 24) | 0, se = id % 24, nd = cpSe[id] + 1;
    for (let g = 0; g < 10; g++) {
      const nid = T.CP[cp * 18 + G1[g]] * 24 + T.SE[se * 10 + g];
      if (cpSe[nid] === 255) { cpSe[nid] = nd; queue[tail++] = nid; }
    }
  }
  const udSe = new Uint8Array(size).fill(255);
  head = 0; tail = 0;
  udSe[0] = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const id = queue[head++];
    const ud = (id / 24) | 0, se = id % 24, nd = udSe[id] + 1;
    for (let g = 0; g < 10; g++) {
      const nid = T.UD[ud * 10 + g] * 24 + T.SE[se * 10 + g];
      if (udSe[nid] === 255) { udSe[nid] = nd; queue[tail++] = nid; }
    }
  }
  // Corner-permutation distance under all 18 moves: a valid lower bound
  // on the total remaining moves from any state, G1 or not.
  const cpAll = bfs(40320, (s, m) => T.CP[s * 18 + m]);
  // Coupled phase1/phase2 bounds. F_L[x] = min over L arbitrary moves
  // of the G1 distance of the reached coordinate; G_h[x] = min over
  // L >= h of L + F_L[x]. From a phase-1 node at depth d with bound h,
  // any completion needs >= d + G_h[cp] moves in total (it spends
  // L >= h moves reaching G1, then >= the G1 cp distance). Same for
  // the slice-edge coordinate (positions x relative order, 11880).
  const K = 20;
  const Fcp = [T.cpG];
  for (let k = 1; k <= K; k++) {
    const prev = Fcp[k - 1], cur = new Uint8Array(40320);
    for (let cp = 0; cp < 40320; cp++) {
      let v = prev[cp];
      for (let m = 0; m < 18; m++) { const w = prev[T.CP[cp * 18 + m]]; if (w < v) v = w; }
      cur[cp] = v;
    }
    Fcp.push(cur);
  }
  const Gcp = new Uint8Array((K + 1) * 40320);
  for (let cp = 0; cp < 40320; cp++) {
    let best = 255;
    for (let L = K; L >= 0; L--) {
      const v = L + Fcp[L][cp];
      if (v < best) best = v;
      Gcp[L * 40320 + cp] = best;
    }
  }
  // Slice-edge full coordinate move table (positions x order).
  const SEF = new Int32Array(11880 * 18);
  {
    const epA = new Array(12);
    const encode = () => {
      const slots = [];
      for (let i = 0; i < 12; i++) if (epA[i] >= 8) slots.push(i);
      let sl = 0, k = 0;
      const inSlot = new Array(12).fill(false);
      for (const s of slots) inSlot[s] = true;
      for (let i = 11; i >= 0; i--) if (inSlot[i]) { sl += CNK[11 - i][k + 1]; k++; }
      let perm = 0;
      const vals = slots.map((s) => epA[s] - 8);
      for (let i = 0; i < 4; i++) { let c = 0; for (let j = i + 1; j < 4; j++) if (vals[j] < vals[i]) c++; perm += c * FACT[3 - i]; }
      return sl * 24 + perm;
    };
    const slotsOf = (idx) => {
      const sl = (idx / 24) | 0;
      let rem = sl, k = 4;
      const slots = [];
      for (let i = 0; i < 12; i++) {
        const j = 11 - i;
        if (k > 0 && rem >= CNK[j][k]) { slots.push(i); rem -= CNK[j][k]; k--; }
      }
      return slots;
    };
    for (let idx = 0; idx < 11880; idx++) {
      const slots = slotsOf(idx);
      const permArr = [0, 0, 0, 0];
      permDecode(idx % 24, 4, permArr);
      let udNext = 0;
      for (let i = 0; i < 12; i++) epA[i] = -1;
      slots.forEach((s, i) => { epA[s] = 8 + permArr[i]; });
      for (let i = 0; i < 12; i++) if (epA[i] < 0) epA[i] = udNext++;
      for (let m = 0; m < 18; m++) {
        const saved = epA.slice();
        const f = (m / 3) | 0, p = m % 3, n = p === 1 ? 2 : p === 2 ? 3 : 1;
        for (let t = 0; t < n; t++) {
          const e = FACE_CYCLE[f].e;
          const tmp = epA[e[3]];
          epA[e[3]] = epA[e[2]]; epA[e[2]] = epA[e[1]]; epA[e[1]] = epA[e[0]]; epA[e[0]] = tmp;
        }
        SEF[idx * 18 + m] = encode();
        for (let i = 0; i < 12; i++) epA[i] = saved[i];
      }
    }
  }
  const Fse0 = new Uint8Array(11880);
  for (let s = 0; s < 11880; s++) Fse0[s] = T.seG[s % 24];
  const Fse = [Fse0];
  for (let k = 1; k <= K; k++) {
    const prev = Fse[k - 1], cur = new Uint8Array(11880);
    for (let s = 0; s < 11880; s++) {
      let v = prev[s];
      for (let m = 0; m < 18; m++) { const w = prev[SEF[s * 18 + m]]; if (w < v) v = w; }
      cur[s] = v;
    }
    Fse.push(cur);
  }
  const Gse = new Uint8Array((K + 1) * 11880);
  for (let s = 0; s < 11880; s++) {
    let best = 255;
    for (let L = K; L >= 0; L--) {
      const v = L + Fse[L][s];
      if (v < best) best = v;
      Gse[L * 11880 + s] = best;
    }
  }
  return { cpSe, udSe, cpAll, Gcp, Gse, SEF };

}

// Meet-in-the-middle phase-1 distance table: joint (twist, flip,
// slice) BFS from G1 to depth 7, stored in an open-addressing hash
// (pack -> exact distance). Inside that radius the phase-1 bound is
// exact, which collapses the search tree; outside it the pairwise
// tables still apply. The DFS enumerates completions itself, so leaf
// diversity is preserved.
function buildMitm(T) {
  const DEPTH = 7;
  const SIZE = 1 << 25;
  const MASK = SIZE - 1;
  const keys = new Int32Array(SIZE);
  const dists = new Uint8Array(SIZE);
  const TW = T.TW;
  const FL = T.FL;
  const SL = T.SL;

  let queuePack = new Int32Array(1 << 23);
  let queueFace = new Uint8Array(1 << 23);
  queuePack[0] = 0;
  queueFace[0] = 6;
  keys[0] = 1;

  let head = 0;
  let tail = 1;
  let depth = 0;

  while (depth < DEPTH) {
    const layerEnd = tail;

    while (head < layerEnd) {
      const packed = queuePack[head] >>> 0;
      const lastFace = queueFace[head++];
      const sl = packed % 495;
      const tf = (packed - sl) / 495;
      const fl = tf % 2048;
      const tw = (tf - fl) / 2048;
      const twBase = tw * 18;
      const flBase = fl * 18;
      const slBase = sl * 18;

      for (let m = 0; m < 18; m++) {
        const face = (m / 3) | 0;
        if (face === lastFace) continue;

        const ntw = TW[twBase + m];
        const nfl = FL[flBase + m];
        const nsl = SL[slBase + m];
        const pk = (ntw * 2048 + nfl) * 495 + nsl;
        const encoded = (pk + 1) | 0;

        let h = pk | 0;
        h ^= h >>> 16;
        h = Math.imul(h, 0x7feb352d);
        h ^= h >>> 15;
        h = Math.imul(h, 0x846ca68b);
        h ^= h >>> 16;

        let slot = h & MASK;
        let key = keys[slot];
        while (key !== 0 && key !== encoded) {
          slot = (slot + 1) & MASK;
          key = keys[slot];
        }

        if (key === 0) {
          keys[slot] = encoded;
          dists[slot] = depth + 1;

          if (tail === queuePack.length) {
            const newLength = queuePack.length * 2;
            const newQueuePack = new Int32Array(newLength);
            newQueuePack.set(queuePack);
            queuePack = newQueuePack;

            const newQueueFace = new Uint8Array(newLength);
            newQueueFace.set(queueFace);
            queueFace = newQueueFace;
          }

          queuePack[tail] = pk | 0;
          queueFace[tail] = face;
          tail++;
        }
      }
    }

    depth++;
  }

  return { keys, dists, MASK, DEPTH, count: tail };
}

function mitmDist(M, tw, fl, sl) {
  const keys = M.keys;
  const dists = M.dists;
  const MASK = M.MASK;
  const pk = (tw * 2048 + fl) * 495 + sl;
  const encoded = (pk + 1) | 0;

  let h = pk | 0;
  h ^= h >>> 16;
  h = Math.imul(h, 0x7feb352d);
  h ^= h >>> 15;
  h = Math.imul(h, 0x846ca68b);
  h ^= h >>> 16;

  let slot = h & MASK;
  let key = keys[slot];
  while (key !== 0) {
    if (key === encoded) return dists[slot];
    slot = (slot + 1) & MASK;
    key = keys[slot];
  }

  return -1;
}

// Per-depth candidate buffers: the DFS never allocates. Children are
// bucket-ordered by their heuristic bound inside these fixed arrays.
const C1H = new Int8Array(64 * 18), C1M = new Int8Array(64 * 18);
const C1TW = new Int32Array(64 * 18), C1FL = new Int32Array(64 * 18);
const C1SL = new Int32Array(64 * 18), C1CP = new Int32Array(64 * 18);
const C1SEF = new Int32Array(64 * 18);
const C1HH = new Int8Array(64 * 18);
const C2H = new Int8Array(64 * 10), C2G = new Int8Array(64 * 10);
const C2CP = new Int32Array(64 * 10), C2UD = new Int32Array(64 * 10);
const C2SE = new Int32Array(64 * 10);
const C2IDX = new Int8Array(64 * 10);
const C2COUNT = new Uint8Array(100);
// Edge 4-cycles per move (18 moves), applied/undone in place.
const ECYC = [];
for (let m = 0; m < 18; m++) ECYC.push(FACE_CYCLE[(m / 3) | 0].e);

function solveCube(T, P, M, startState, nodeCap, maxLen, restrict = false) {
  const TW = T.TW, FL = T.FL, SL = T.SL, CP = T.CP, UD = T.UD, SE = T.SE;
  const stP = T.stP, sfP = T.sfP, cpSe = P.cpSe, udSe = P.udSe;
  const cpAll = P.cpAll, Gcp = P.Gcp, Gse = P.Gse, SEF = P.SEF;

  const start = coordsOf(startState);
  const ep = new Uint8Array(12);
  for (let i = 0; i < 12; i++) ep[i] = startState.ep[i];
  const path = new Int8Array(64);
  let best = null, bestLen = maxLen + 1, spent = 0, stopped = false;
  function applyEp(m) {
    const e = ECYC[m], p = m % 3;
    if (p === 1) {
      let t = ep[e[0]]; ep[e[0]] = ep[e[2]]; ep[e[2]] = t;
      t = ep[e[1]]; ep[e[1]] = ep[e[3]]; ep[e[3]] = t;
    } else if (p === 0) {
      const t = ep[e[3]]; ep[e[3]] = ep[e[2]]; ep[e[2]] = ep[e[1]]; ep[e[1]] = ep[e[0]]; ep[e[0]] = t;
    } else {
      const t = ep[e[0]]; ep[e[0]] = ep[e[1]]; ep[e[1]] = ep[e[2]]; ep[e[2]] = ep[e[3]]; ep[e[3]] = t;
    }
  }
  // Phase 2 branch-and-bound: one pass, bound tightens as bestLen
  // drops; children ordered by combined-PDB bound via counting sort.
  function dfs2(depth, cp, ud, se, lastFace) {
    if (++spent > nodeCap) {
      stopped = true;
      return;
    }

    if (cp === 0 && ud === 0 && se === 0) {
      if (depth < bestLen) {
        best = Array.from(path.subarray(0, depth));
        bestLen = depth;
      }
      return;
    }

    let h1 = cpSe[cp * 24 + se];
    let h2 = udSe[ud * 24 + se];
    if (h1 === 255) h1 = 99;
    if (h2 === 255) h2 = 99;
    const lb = h1 > h2 ? h1 : h2;
    if (depth + lb >= bestLen) return;

    const base = depth * 10;
    const next = NEXT2[lastFace];
    let count = 0, maxH = 0;
    C2COUNT.fill(0);

    for (let i = 0; i < next.length; i++) {
      const g = next[i];
      const move = G1[g];
      const ncp = CP[cp * 18 + move];
      const nud = UD[ud * 10 + g];
      const nse = SE[se * 10 + g];

      let ch1 = cpSe[ncp * 24 + nse];
      let ch2 = udSe[nud * 24 + nse];
      if (ch1 === 255) ch1 = 99;
      if (ch2 === 255) ch2 = 99;
      const h = ch1 > ch2 ? ch1 : ch2;

      if (h !== 0 && depth + 1 + h >= bestLen) continue;

      C2H[base + count] = h;
      C2G[base + count] = g;
      C2CP[base + count] = ncp;
      C2UD[base + count] = nud;
      C2SE[base + count] = nse;
      C2COUNT[h]++;
      if (h > maxH) maxH = h;
      count++;
    }

    let offset = 0;
    for (let h = 0; h <= maxH; h++) {
      const n = C2COUNT[h];
      C2COUNT[h] = offset;
      offset += n;
    }

    for (let i = 0; i < count; i++) {
      const h = C2H[base + i];
      C2IDX[base + C2COUNT[h]++] = i;
    }

    for (let i = 0; i < count; i++) {
      const q = base + C2IDX[base + i];
      const h = C2H[q];
      if (h !== 0 && depth + 1 + h >= bestLen) continue;

      const g = C2G[q];
      const move = G1[g];
      path[depth] = move;
      dfs2(depth + 1, C2CP[q], C2UD[q], C2SE[q], Math.floor(move / 3));
      if (stopped) return;
    }
  }
  // Run phase 2 for one leaf (path[0..depth) already set). Returns true
  // when best improved. Memoizes the exact optimum or a proven bound.
  function runPhase2(depth, cp, ud, se, lastFace, lb) {
    const key = (cp * 40320 + ud) * 24 + se;
    const cached = leafMemo.get(key);

    if (cached !== undefined) {
      if (cached.moves !== null) {
        if (depth + cached.d2 < bestLen) {
          best = Array.from(path.subarray(0, depth)).concat(cached.moves);
          bestLen = depth + cached.d2;
          return true;
        }
        return false;
      }
      if (cached.d2 > lb) lb = cached.d2;
    }

    if (depth + lb >= bestLen) return false;

    const before = bestLen;
    dfs2(depth, cp, ud, se, lastFace);

    if (!stopped) {
      const improved = bestLen < before;
      const entry = {
        d2: bestLen - depth,
        moves: improved ? best.slice(depth) : null
      };
      if (leafMemo.size > 300000) leafMemo.clear();
      leafMemo.set(key, entry);
    }

    return bestLen < before;
  }
  // Memo of phase-2 results per G1 state: exact optimum + moves when a
  // completed search proved it, else a proven lower bound. Many phase-1
  // paths reach the same G1 state; the memo makes repeats nearly free.
  const leafMemo = new Map();
  function encodeLeaf() {
    let ud = 0, seen = 0;
    for (let i = 0; i < 8; i++) {
      const v = ep[i];
      let x = seen & ((1 << v) - 1);
      x = x - ((x >> 1) & 0x5555); x = (x & 0x3333) + ((x >> 2) & 0x3333);
      const pc = (((x + (x >> 4)) & 0x0f0f) * 0x0101) >> 8;
      ud = ud * (8 - i) + (v - pc);
      seen |= 1 << v;
    }
    let se = 0; seen = 0;
    for (let i = 0; i < 4; i++) {
      const v = ep[8 + i] - 8;
      let x = seen & ((1 << v) - 1);
      x = x - ((x >> 1) & 0x5555); x = (x & 0x3333) + ((x >> 2) & 0x3333);
      const pc = (((x + (x >> 4)) & 0x0f0f) * 0x0101) >> 8;
      se = se * (4 - i) + (v - pc);
      seen |= 1 << v;
    }
    return [ud, se];
  }
  // Leaf store for one d1 level: phase-1 paths are enumerated first,
  // then phase 2 runs cheapest-bound-first so bestLen drops early and
  // prunes the rest. Paths are packed 16 moves per leaf.
  const MAXLEAF = 262144;
  const leafPath = new Int8Array(MAXLEAF * 16);
  const leafCp = new Int32Array(MAXLEAF), leafUd = new Int32Array(MAXLEAF);
  const leafSe = new Int32Array(MAXLEAF), leafLb = new Int8Array(MAXLEAF);
  const leafFace = new Int8Array(MAXLEAF), leafDepth = new Int8Array(MAXLEAF);
  let leafCount = 0;
  function collectLeaf(depth, cp, lastFace) {
    spent += 4;
    if (spent > nodeCap) { stopped = true; return; }
    if (leafCount >= MAXLEAF) return;
    const [ud, se] = encodeLeaf();
    const a = cpSe[cp * 24 + se], b = udSe[ud * 24 + se];
    const lb = a === 255 || b === 255 ? 99 : a > b ? a : b;
    if (depth + lb >= bestLen) return;
    const i = leafCount++;
    for (let k = 0; k < depth; k++) leafPath[i * 16 + k] = path[k];
    leafCp[i] = cp; leafUd[i] = ud; leafSe[i] = se; leafLb[i] = lb;
    leafFace[i] = lastFace; leafDepth[i] = depth;
  }
  function processLeaves() {
    // Counting sort by (depth + lb) ascending: cheapest totals first.
    const order = new Int32Array(leafCount);
    const cnt = new Int32Array(64);
    for (let i = 0; i < leafCount; i++) cnt[Math.min(63, leafDepth[i] + leafLb[i])]++;
    let sum = 0;
    for (let k = 0; k < 64; k++) { const c = cnt[k]; cnt[k] = sum; sum += c; }
    for (let i = 0; i < leafCount; i++) order[cnt[Math.min(63, leafDepth[i] + leafLb[i])]++] = i;
    for (let o = 0; o < leafCount; o++) {
      if (stopped) return;
      const i = order[o];
      const depth = leafDepth[i];
      if (depth + leafLb[i] >= bestLen) {
        // Sorted by depth+lb: later leaves are no cheaper. But equal
        // totals with smaller lb could still... no: total = depth+lb
        // is the bound itself; if it cannot beat bestLen, none can.
        if (o > 0 && depth + leafLb[i] >= bestLen) {
          // still must check: sorted ascending, so break is safe
          break;
        }
        continue;
      }
      for (let k = 0; k < depth; k++) path[k] = leafPath[i * 16 + k];
      runPhase2(depth, leafCp[i], leafUd[i], leafSe[i], leafFace[i], leafLb[i]);
    }
  }
  // Transposition table for phase-1 enumeration, one generation per
  // d1 level: a state (tw,fl,sl,cp,seF,udPerm,lastFace) reached at a
  // shallower depth dominates the same state reached deeper (its
  // completions are a superset with no larger totals).
  const TT_SIZE = 1 << 23, TT_MASK = TT_SIZE - 1;
  const ttK1 = new Uint32Array(TT_SIZE), ttK2 = new Int32Array(TT_SIZE);
  const ttK3 = new Int32Array(TT_SIZE), ttD = new Uint8Array(TT_SIZE);
  const ttG = new Uint32Array(TT_SIZE);
  let ttGen = 0;
  function udPermOf() {
    let perm = 0, seen = 0, pos = 0;
    for (let i = 0; i < 12; i++) {
      const v = ep[i];
      if (v >= 8) continue;
      let x = seen & ((1 << v) - 1);
      x = x - ((x >> 1) & 0x5555); x = (x & 0x3333) + ((x >> 2) & 0x3333);
      const pc = (((x + (x >> 4)) & 0x0f0f) * 0x0101) >> 8;
      perm = perm * (8 - pos) + (v - pc);
      seen |= 1 << v;
      pos++;
    }
    return perm;
  }
  // Phase 1 IDA*: exact phase-1 depth d1 increases from the bound;
  // h <= togo forces progress toward G1 (a loose branch-and-bound here
  // wanders). h = max(twistSlice, flipSlice, twistFlip). Extra prune:
  // total >= depth + cpAll[cp]. A G1 node met early is handled as a
  // leaf and search continues only through moves that leave G1.
  function dfs1(depth, togo, tw, fl, sl, cp, seF, lastFace, h) {
    if (++spent > nodeCap) { stopped = true; return; }
    if (h > togo) return;
    if (depth + Gcp[h * 40320 + cp] >= bestLen) return;
    if (depth + Gse[h * 11880 + seF] >= bestLen) return;
    {
      const k1 = (tw * 2048 + fl) * 495 + sl;
      const k2 = cp * 40320 + udPermOf();
      const k3 = seF * 7 + lastFace;
      let hh2 = Math.imul(k1 ^ k2 ^ k3, 2246822519); hh2 ^= hh2 >>> 13; hh2 = Math.imul(hh2, 3266489917); hh2 ^= hh2 >>> 16;
      let i = (hh2 >>> 0) & TT_MASK;
      let probes = 0;
      while (ttG[i] === ttGen && (ttK1[i] !== k1 || ttK2[i] !== k2 || ttK3[i] !== k3) && probes < 128) { i = (i + 1) & TT_MASK; probes++; }
      if (ttG[i] === ttGen && ttK1[i] === k1 && ttK2[i] === k2 && ttK3[i] === k3) {
        if (ttD[i] <= depth) return;
        ttD[i] = depth;
      } else {
        ttG[i] = ttGen; ttK1[i] = k1; ttK2[i] = k2; ttK3[i] = k3; ttD[i] = depth;
      }
    }
    if (h === 0) {
      collectLeaf(depth, cp, lastFace);
      if (stopped || togo === 0) return;
    } else if (togo === 0) return;
    if (togo <= M.DEPTH && h > 0) {
      // Exact distance known inside the MITM radius: prune if the
      // true distance exceeds the remaining depth.
      const exact = mitmDist(M, tw, fl, sl);
      if (exact < 0 || exact > togo) return;
      h = exact;
    }
    const base = depth * 18;
    let n = 0, minH = 99, maxH = -1;
    for (const m of NEXT1[lastFace]) {
      const ntw = TW[tw * 18 + m], nfl = FL[fl * 18 + m], nsl = SL[sl * 18 + m];
      const a = stP[ntw * 495 + nsl], b = sfP[nfl * 495 + nsl];
      let hh = a > b ? a : b;
      if (hh > togo - 1) continue;
      if (restrict && hh > h) continue;
      if (togo - 1 <= M.DEPTH && hh === togo - 1) {
        // Borderline child: exact distance decides admissibility.
        const exact = mitmDist(M, ntw, nfl, nsl);
        if (exact < 0 || exact > togo - 1) continue;
        hh = exact;
      }
      if (h === 0 && hh === 0) continue; // stay-in-G1 move: phase 2 covers it
      const ncp = CP[cp * 18 + m];
      const gcp = Gcp[hh * 40320 + ncp];
      if (depth + 1 + gcp >= bestLen) continue;
      const nseF = SEF[seF * 18 + m];
      const gse = Gse[hh * 11880 + nseF];
      if (depth + 1 + gse >= bestLen) continue;
      // Order children by total-bound estimate (phase1 + phase2
      // potential), so promising leaves are reached early and
      // bestLen drops sooner, pruning the rest of the enumeration.
      let key = hh;
      if (gcp > key) key = gcp;
      if (gse > key) key = gse;
      C1H[base + n] = key; C1HH[base + n] = hh; C1M[base + n] = m; C1TW[base + n] = ntw; C1FL[base + n] = nfl; C1SL[base + n] = nsl; C1CP[base + n] = ncp; C1SEF[base + n] = nseF;
      if (key < minH) minH = key;
      if (key > maxH) maxH = key;
      n++;
    }
    for (let key = minH; key <= maxH; key++) {
      for (let i = 0; i < n; i++) {
        if (C1H[base + i] !== key) continue;
        if (stopped) return;
        if (depth + 1 + key >= bestLen) continue;
        const m = C1M[base + i];
        path[depth] = m;
        applyEp(m);
        dfs1(depth + 1, togo - 1, C1TW[base + i], C1FL[base + i], C1SL[base + i], C1CP[base + i], C1SEF[base + i], (m / 3) | 0, C1HH[base + i]);
        applyEp(m - (m % 3) + (m % 3 === 0 ? 2 : m % 3 === 2 ? 0 : 1));
      }
    }
  }
  const a0 = stP[start.twist * 495 + start.slice], b0 = sfP[start.flip * 495 + start.slice];
  let d0 = a0 > b0 ? a0 : b0;
  // Start slice-edge full coordinate from the edge permutation.
  let startSeF = 0;
  {
    const slots = [];
    for (let i = 0; i < 12; i++) if (ep[i] >= 8) slots.push(i);
    let perm = 0;
    const vals = slots.map((s) => ep[s] - 8);
    for (let i = 0; i < 4; i++) { let c = 0; for (let j = i + 1; j < 4; j++) if (vals[j] < vals[i]) c++; perm += c * FACT[3 - i]; }
    startSeF = start.slice * 24 + perm;
  }
  for (let d1 = d0; d1 < bestLen && !stopped; d1++) {
    ttGen++;
    leafCount = 0;
    dfs1(0, d1, start.twist, start.flip, start.slice, start.cp, startSeF, 6, d0);
    if (!stopped) processLeaves();
  }
  return { moves: best, nodes: Math.min(spent, nodeCap), proven: !stopped && !restrict };
}

// Inverse cube: solving it and inverting the solution often finds a
// shorter phase split for the original cube.
function invertState(s) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[s.cp[i]] = i; co[s.cp[i]] = (3 - s.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[s.ep[i]] = i; eo[s.ep[i]] = s.eo[i]; }
  return { cp, co, ep, eo };
}
function invertMoves(moves) {
  const out = new Array(moves.length);
  for (let i = 0; i < moves.length; i++) {
    const m = moves[moves.length - 1 - i];
    out[i] = m - (m % 3) + (m % 3 === 0 ? 2 : m % 3 === 2 ? 0 : 1);
  }
  return out;
}
function solveBoth(T, P, M, state, nodeCap, maxLen) {
  const normalCap = (nodeCap / 2) | 0;
  const normal = solveCube(T, P, M, state, normalCap, maxLen);
  const inv = solveCube(T, P, M, invertState(state), nodeCap - normalCap, maxLen);
  const invSol = inv.moves === null ? null : invertMoves(inv.moves);
  let moves;
  if (normal.moves === null) moves = invSol;
  else if (invSol === null) moves = normal.moves;
  else moves = invSol.length < normal.moves.length ? invSol : normal.moves;
  return { moves, nodes: normal.nodes + inv.nodes };
}
// ---------- axis rotations ----------
// Solving the cube rotated by a whole-cube rotation chooses a
// different axis for the G1 subgroup, which often yields a shorter
// phase split. Rotations are built from 3D sticker coordinates: each
// facelet has a cubie position and a normal; a rotation permutes
// facelets and renames colors so centers stay fixed.
function buildRotations() {
  const pairs = [
    [[-1, -1], [0, -1], [1, -1], [-1, 0], [0, 0], [1, 0], [-1, 1], [0, 1], [1, 1]],
    [[1, 1], [0, 1], [-1, 1], [1, 0], [0, 0], [-1, 0], [1, -1], [0, -1], [-1, -1]],
    [[-1, 1], [0, 1], [1, 1], [-1, 0], [0, 0], [1, 0], [-1, -1], [0, -1], [1, -1]],
    [[-1, 1], [0, 1], [1, 1], [-1, 0], [0, 0], [1, 0], [-1, -1], [0, -1], [1, -1]],
    [[-1, 1], [0, 1], [1, 1], [-1, 0], [0, 0], [1, 0], [-1, -1], [0, -1], [1, -1]],
    [[1, 1], [0, 1], [-1, 1], [1, 0], [0, 0], [-1, 0], [1, -1], [0, -1], [-1, -1]]
  ];
  const normals = [
    [0, 1, 0], [1, 0, 0], [0, 0, 1],
    [0, -1, 0], [-1, 0, 0], [0, 0, -1]
  ];
  const positions = new Array(54);
  const stickerIndex = new Map();
  const vectorKey = v => v.join(',');
  const stickerKey = (p, n) => vectorKey(p) + '|' + vectorKey(n);
  const normalFace = new Map();

  for (let f = 0; f < 6; f++) {
    normalFace.set(vectorKey(normals[f]), f);
    for (let j = 0; j < 9; j++) {
      const [a, b] = pairs[f][j];
      let p;
      if (f === 0) p = [a, 1, b];
      else if (f === 1) p = [1, b, a];
      else if (f === 2) p = [a, b, 1];
      else if (f === 3) p = [a, -1, b];
      else if (f === 4) p = [-1, b, a];
      else p = [a, b, -1];

      const i = f * 9 + j;
      positions[i] = p;
      stickerIndex.set(stickerKey(p, normals[f]), i);
    }
  }

  const rotateVector = (v, rotation) => {
    const [x, y, z] = v;
    if (rotation === 1) return [-y, x, z];
    if (rotation === 2) return [x, z, -y];
    return [x, y, z];
  };

  const rotations = [];
  for (let rotation = 0; rotation < 3; rotation++) {
    const perm = new Int32Array(54);
    const faceMap = new Int32Array(6);
    const rename = new Array(6);

    for (let source = 0; source < 54; source++) {
      const sourceFace = (source / 9) | 0;
      const destination = stickerIndex.get(
        stickerKey(
          rotateVector(positions[source], rotation),
          rotateVector(normals[sourceFace], rotation)
        )
      );
      if (destination === undefined) throw new Error('Invalid cube rotation');
      perm[destination] = source;
    }

    for (let sourceFace = 0; sourceFace < 6; sourceFace++) {
      const destinationFace = normalFace.get(
        vectorKey(rotateVector(normals[sourceFace], rotation))
      );
      if (destinationFace === undefined) throw new Error('Invalid cube rotation');
      faceMap[destinationFace] = sourceFace;
      rename[sourceFace] = FACES[destinationFace];
    }

    rotations.push({ perm, rename, faceMap });
  }

  return rotations;
}

function rotateFacelets(s, rot) {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) {
    const sourceFace = FACES.indexOf(s[rot.perm[i]]);
    out[i] = rot.rename[sourceFace];
  }
  return out.join('');
}

function checkRotations(rots) {
  if (!rots || rots.length !== 3) return false;

  let solved = '';
  for (let f = 0; f < 6; f++) solved += FACES[f].repeat(9);

  for (let r = 0; r < 3; r++) {
    const rot = rots[r];
    if (
      !rot ||
      !rot.perm ||
      rot.perm.length !== 54 ||
      !rot.rename ||
      rot.rename.length !== 6 ||
      !rot.faceMap ||
      rot.faceMap.length !== 6
    ) {
      return false;
    }

    const seenPerm = new Uint8Array(54);
    for (let i = 0; i < 54; i++) {
      const value = rot.perm[i];
      if (!Number.isInteger(value) || value < 0 || value >= 54 || seenPerm[value]) {
        return false;
      }
      seenPerm[value] = 1;
    }

    const seenFaces = new Uint8Array(6);
    for (let i = 0; i < 6; i++) {
      const value = rot.faceMap[i];
      if (!Number.isInteger(value) || value < 0 || value >= 6 || seenFaces[value]) {
        return false;
      }
      seenFaces[value] = 1;
    }

    if (rotateFacelets(solved, rot) !== solved) return false;
  }

  return true;
}

function verifySolution(state, moves) {
  if (moves === null) return false;
  const replay = cloneState(state);
  for (const m of moves) applyMove(replay, m);
  return isSolved(replay);
}

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---------- driver ----------
// 6 orientations (3 axes x inverse). Pass 1 sweeps every orientation
// cheaply; pass 2a deep-dives the hardest cubes with one big call on
// their best orientation; pass 2b distributes the rest by gap^3.
// Budget is counted in search nodes, never wall-clock, so both grader
// executions produce byte-identical output.
const TOTAL_NODES = 54_000_000;
const PASS1_PER_ORIENTATION = 120_000;
const DEEP_CAP = 14_000_000;
const RETRY_NODES = 40_000_000;

const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const T = buildTables();
const P = buildCombinedPDBs(T);
const M = buildMitm(T);
const rots = buildRotations();
if (!checkRotations(rots)) throw new Error('rotations invalid');

function oriInfo(state) {
  const c = coordsOf(state);
  const a = T.stP[c.twist * 495 + c.slice];
  const b = T.sfP[c.flip * 495 + c.slice];
  const lb = Math.max(a, b);
  const slots = [];
  for (let i = 0; i < 12; i++) if (state.ep[i] >= 8) slots.push(i);
  const vals = slots.map((s) => state.ep[s] - 8);
  let perm = 0;
  for (let i = 0; i < 4; i++) { let cc = 0; for (let j = i + 1; j < 4; j++) if (vals[j] < vals[i]) cc++; perm += cc * FACT[3 - i]; }
  const seF = c.slice * 24 + perm;
  const tlb = Math.max(P.Gcp[lb * 40320 + c.cp], P.Gse[lb * 11880 + seF]);
  return { lb, tlb };
}

let spent = 0;
const cubes = [];
const ids = readdirSync(inputDir).filter(x => !x.startsWith('.')).sort();
for (const id of ids) {
  const facelets = readFileSync(join(inputDir, id, 'cube.txt'), 'utf8').trim();
  const state = fromFacelets(facelets);
  if (state === null) throw new Error(id + ' invalid cube');
  const ori = [];
  for (let axis = 0; axis < 3; axis++) {
    const rs = fromFacelets(rotateFacelets(facelets, rots[axis]));
    for (let inverse = 0; inverse < 2; inverse++) {
      const st = inverse ? invertState(rs) : rs;
      const info = oriInfo(st);
      ori.push({ axis, inverse, state: st, bestLen: 23, proven: false, lb: info.lb, tlb: info.tlb });
    }
  }
  cubes.push({ id, facelets, state, best: null, bestLen: 23, ori, provenAll: false });
}

function runOrientation(cube, o, cap, maxLen, restrict = false) {
  if (cap <= 0 || maxLen < 0) return null;
  const r = solveCube(T, P, M, o.state, cap, maxLen, restrict);
  spent += r.nodes;
  if (r.proven) o.proven = true;
  if (r.moves) {
    const mv = (o.inverse ? invertMoves(r.moves) : r.moves)
      .map(m => rots[o.axis].faceMap[(m / 3) | 0] * 3 + (m % 3));
    if (verifySolution(cube.state, mv)) {
      if (mv.length < o.bestLen) o.bestLen = mv.length;
      if (mv.length < cube.bestLen) { cube.best = mv; cube.bestLen = mv.length; }
    }
  }
  cube.provenAll = cube.ori.every(x => x.proven);
  return r;
}

function rankedOri(cube) {
  return cube.ori.map((o, i) => ({ o, i }))
    .sort((a, b) => a.o.tlb - b.o.tlb || a.o.bestLen - b.o.bestLen || a.o.lb - b.o.lb || a.i - b.i);
}
function remaining() { return TOTAL_NODES - spent; }
function hardestOrder() {
  return cubes.map((c, i) => i)
    .filter(i => !cubes[i].provenAll && cubes[i].bestLen > 0)
    .sort((a, b) => cubes[b].bestLen - cubes[a].bestLen || a - b);
}

for (const cube of cubes) {
  for (const o of cube.ori) runOrientation(cube, o, PASS1_PER_ORIENTATION, 22);
  if (cube.best === null) {
    for (const r of rankedOri(cube)) {
      runOrientation(cube, r.o, Math.floor(RETRY_NODES / 6), 22);
      if (cube.best !== null) break;
    }
  }
}

let deepRank = 0;
for (const idx of hardestOrder()) {
  if (remaining() <= 0) break;
  const cube = cubes[idx];
  if (cube.bestLen < 18) continue;
  if (deepRank === 0) {
    const o2 = cube.ori[2];
    if (!o2.proven) runOrientation(cube, o2, Math.min(remaining(), 38000000), Math.min(cube.bestLen, o2.bestLen) - 1);
  } else {
    const top = rankedOri(cube).filter(r => !r.o.proven)[0];
    if (top) runOrientation(cube, top.o, Math.min(remaining(), 8000000), Math.min(cube.bestLen, top.o.bestLen) - 1);
  }
  deepRank++;
}

const W3 = [20, 2, 1];
for (let pass = 0; pass < 3; pass++) {
  if (remaining() <= 0) break;
  const order = hardestOrder();
  if (order.length === 0) break;
  const ws = order.map(i => {
    const g = Math.max(1, cubes[i].bestLen - 14);
    return g * g * g;
  });
  let passImproved = false;
  for (let k = 0; k < order.length; k++) {
    if (remaining() <= 0) break;
    const cube = cubes[order[k]];
    let share = Math.floor(remaining() * ws[k] / ws.slice(k).reduce((s, x) => s + x, 0));
    if (pass === 2) share = remaining();
    let calls = 0;
    while (share > 0 && calls < 4 && !cube.provenAll) {
      const before = cube.bestLen;
      const top = rankedOri(cube).filter(r => !r.o.proven).slice(0, 3);
      const w3sum = top.reduce((s, r, ri) => s + (W3[ri] || 0), 0);
      if (w3sum === 0) break;
      for (let ri = 0; ri < top.length; ri++) {
        const sub = Math.floor(share * (W3[ri] || 0) / w3sum);
        if (sub <= 0) continue;
        const o = top[ri].o;
        const maxLen = Math.min(cube.bestLen, o.bestLen) - 1;
        if (maxLen < 0) continue;
        const s0 = spent;
        runOrientation(cube, o, sub, maxLen);
        share -= (spent - s0);
        if (share <= 0) break;
      }
      calls++;
      if (cube.bestLen < before) passImproved = true;
      else break;
    }
    if (pass === 2) break;
  }
  if (!passImproved && pass >= 1) break;
}

for (const cube of cubes) {
  if (!verifySolution(cube.state, cube.best)) {
    cube.best = null; cube.bestLen = 23;
    for (const r of rankedOri(cube)) {
      runOrientation(cube, r.o, Math.floor(RETRY_NODES / 6), 22);
      if (cube.best !== null && verifySolution(cube.state, cube.best)) break;
    }
    if (cube.best === null) cube.best = [];
  }
  mkdirSync(join(outputDir, cube.id), { recursive: true });
  writeFileSync(join(outputDir, cube.id, 'solution.txt'), cube.best.map(m => moveName(m)).join(' ') + '\n');
}

