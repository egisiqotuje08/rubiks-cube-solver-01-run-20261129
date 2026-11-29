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
        CP[i * 18 + m] = cpEncode(c2);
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

// ---------- two-phase solver ----------
// Returns { moves, nodes }: the best move list found within the node
// budget (null when none), and the nodes spent. The search walks phase-1
// depth upward and, at every G1 leaf, runs a bounded phase-2 search for
// the shortest completion; the best total length found so far is kept,
// so the result only improves as the budget is spent.
function solveTwoPhase(T, startState, opts = {}) {
  const maxLen = opts.maxLen ?? 22;
  const nodeCap = opts.nodes ?? Infinity;
  const start = coordsOf(startState);
  const dist1 = (tw, fl, sl) => {
    const a = T.stP[tw * N_SLICE + sl], b = T.sfP[fl * N_SLICE + sl];
    return a > b ? a : b;
  };
  const dist2 = (cp, ud, se) => {
    const a = T.cpG[cp], b = T.udG[ud], c = T.seG[se];
    return a > b ? (a > c ? a : c) : (b > c ? b : c);
  };
  const path = new Int8Array(64);
  let best = null, bestLen = maxLen + 1;
  let spent = 0, stop = false;

  function phase2(depth, togo, cp, ud, se, last) {
    if (++spent > nodeCap) {
      stop = true;
      return false;
    }
    if (togo === 0) return dist2(cp, ud, se) === 0;
    if (dist2(cp, ud, se) > togo) return false;
    for (const g of NEXT2[last]) {
      path[depth] = G1[g];
      if (phase2(depth + 1, togo - 1, T.CP[cp * 18 + G1[g]], T.UD[ud * 10 + g], T.SE[se * 10 + g], (G1[g] / 3) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }
  function startPhase2(d1) {
    const leaf = cloneState(startState);
    for (let i = 0; i < d1; i++) applyMove(leaf, path[i]);
    const p2 = phase2CoordsOf(leaf);
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const d2min = dist2(p2.cp, p2.ud, p2.se);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, p2.cp, p2.ud, p2.se, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        return;
      }
      if (stop) return;
    }
  }
  function phase1(depth, togo, tw, fl, sl, last) {
    if (++spent > nodeCap) {
      stop = true;
      return;
    }
    if (togo === 0) {
      if (dist1(tw, fl, sl) === 0) startPhase2(depth);
      return;
    }
    if (dist1(tw, fl, sl) > togo) return;
    for (const m of NEXT1[last]) {
      path[depth] = m;
      phase1(depth + 1, togo - 1, T.TW[tw * 18 + m], T.FL[fl * 18 + m], T.SL[sl * 18 + m], (m / 3) | 0);
      if (stop) return;
    }
  }
  for (let d1 = 0; d1 < bestLen && !stop; d1++) phase1(0, d1, start.twist, start.flip, start.slice, 6);
  return { moves: best, nodes: Math.min(spent, nodeCap) };
}

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---------- driver ----------
const NODES_PER_CUBE = 60_000_000;
const RETRY_NODES = 250_000_000;

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const T = buildTables();
for (const id of readdirSync(I).sort()) {
  const cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
  let { moves } = solveTwoPhase(T, cube, { maxLength: 22, nodes: NODES_PER_CUBE });
  if (moves === null) {
    // Rare safety net: a first solution is guaranteed within phase-1
    // depth 12, which the larger budget covers in full.
    ({ moves } = solveTwoPhase(T, cube, { maxLength: 22, nodes: RETRY_NODES }));
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), (moves ?? []).map(moveName).join(' ') + '\n');
}
