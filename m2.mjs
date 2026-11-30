// m2.mjs — own JS implementation of a min2phase-style two-phase solver.
// Public tools named by the contest (RULES.txt): min2phase (GPLv3, Chen Shuang),
// Cube Explorer, kociemba, cube20. The search structure here (probing many
// phase-1 solutions, strong phase-2 pruning tables, three axes, inverse,
// pre-moves) follows min2phase's published Algorithm.md; the code below is
// written from scratch for this bounty, with full (non-symmetry) coordinates.
// Cube model is the kit's cube.mjs (cubejs, MIT — see NOTICE).
import { BASIC, Cube } from './cube.mjs';

// ---------------------------------------------------------------- utilities
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function cnk(n, k) {
  if (k < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  let s = 1;
  for (let i = 0; i < k; i++) { s = (s * (n - i)) / (i + 1); }
  return s;
}
// Lehmer-code rank of a permutation array (values 0..n-1)
function permRank(p) {
  let r = 0;
  for (let i = 0; i < p.length; i++) {
    let c = 0;
    for (let j = i + 1; j < p.length; j++) if (p[j] < p[i]) c++;
    r += c * FACT[p.length - 1 - i];
  }
  return r;
}
function permUnrank(n, idx) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  const p = new Array(n);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const k = (idx / f) | 0;
    idx %= f;
    p[i] = avail.splice(k, 1)[0];
  }
  return p;
}
// combination rank of a sorted 4-subset of {0..7}
function combRank(pos) {
  let r = 0;
  for (let k = 0; k < pos.length; k++) r += cnk(pos[k], k + 1);
  return r;
}
function combUnrank(rank) {
  const pos = [];
  let x = 7;
  for (let k = 4; k >= 1; k--) {
    while (cnk(x, k) > rank) x--;
    pos.push(x);
    rank -= cnk(x, k);
    x--;
  }
  return pos.reverse();
}
function cornerParity(cp) {
  let s = 0;
  for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++) if (cp[i] > cp[j]) s++;
  return s & 1;
}

// ---------------------------------------------------------------- coordinates
export function getTwist(c) { let v = 0; for (let i = 0; i < 7; i++) v = 3 * v + c.co[i]; return v; }
export function getFlip(c) { let v = 0; for (let i = 0; i < 11; i++) v = 2 * v + c.eo[i]; return v; }
export function getSlice(c) {
  // positions of the 4 middle edges (values 8..11) among the 12 edge slots
  const pos = [];
  for (let i = 0; i < 12; i++) if (c.ep[i] >= 8) pos.push(i);
  return combRank4(pos);
}
function combRank4(pos) { // rank of sorted 4-subset of {0..11}
  let r = 0;
  for (let k = 0; k < 4; k++) r += cnk(pos[k], k + 1);
  return r;
}
function combUnrank4(rank) {
  const pos = [];
  let x = 11;
  for (let k = 4; k >= 1; k--) {
    while (cnk(x, k) > rank) x--;
    pos.push(x);
    rank -= cnk(x, k);
    x--;
  }
  return pos.reverse();
}
export function getCPerm(c) { return permRank(c.cp); }
export function getEPerm8(c) { return permRank(c.ep.slice(0, 8)); } // valid in G1
export function getMPerm(c) { return permRank(c.ep.slice(8, 12).map(v => v - 8)); } // valid in G1
export function getCCombP(c) {
  const pos = [];
  for (let i = 0; i < 8; i++) if (c.cp[i] < 4) pos.push(i);
  return cornerParity(c.cp) * 70 + combRank(pos);
}

// set-functions: build a cube with a given coordinate, everything else solved
function baseCube() { return new Cube(); }
export function setTwist(v) { const c = baseCube(); for (let i = 6; i >= 0; i--) { c.co[i] = v % 3; v = (v / 3) | 0; } c.co[7] = (3 - c.co.slice(0, 7).reduce((a, b) => a + b, 0) % 3) % 3; return c; }
export function setFlip(v) { const c = baseCube(); for (let i = 10; i >= 0; i--) { c.eo[i] = v % 2; v = (v / 2) | 0; } c.eo[11] = (2 - c.eo.slice(0, 11).reduce((a, b) => a + b, 0) % 2) % 2; return c; }
export function setSlice(v) {
  const c = baseCube();
  const pos = combUnrank4(v);
  const rest = [];
  for (let i = 0; i < 12; i++) if (!pos.includes(i)) rest.push(i);
  // middle edges (8..11) go to pos, in order; UD edges (0..7) fill the rest in order
  const ep = new Array(12);
  pos.forEach((p, k) => { ep[p] = 8 + k; });
  rest.forEach((p, k) => { ep[p] = k; });
  c.ep = ep;
  return c;
}
export function setCPerm(v) { const c = baseCube(); c.cp = permUnrank(8, v); return c; }
export function setEPerm8(v) { const c = baseCube(); c.ep = permUnrank(8, v).concat([8, 9, 10, 11]); return c; }
export function setMPerm(v) { const c = baseCube(); c.ep = [0, 1, 2, 3, 4, 5, 6, 7].concat(permUnrank(4, v).map(x => x + 8)); return c; }
export function setCCombP(v) {
  const c = baseCube();
  const parity = (v / 70) | 0, rank = v % 70;
  const pos = combUnrank(rank);
  const cp = new Array(8).fill(-1);
  pos.forEach((p, k) => { cp[p] = k; }); // top cubies 0..3 at pos
  const restPos = [];
  for (let i = 0; i < 8; i++) if (cp[i] === -1) restPos.push(i);
  restPos.forEach((p, k) => { cp[p] = 4 + k; });
  if (cornerParity(cp) !== parity) { // swap two bottom cubies to flip parity
    const a = restPos[0], b = restPos[1];
    const t = cp[a]; cp[a] = cp[b]; cp[b] = t;
  }
  c.cp = cp;
  return c;
}

// ---------------------------------------------------------------- move tables
export const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16]; // U,U2,U',R2,F2,D,D2,D',L2,B2
const ALL18 = Array.from({ length: 18 }, (_, i) => i);

function buildMoveTable(size, setFn, getFn, moves) {
  const t = new Int32Array(size * moves.length);
  for (let i = 0; i < size; i++) {
    const c = setFn(i);
    for (let k = 0; k < moves.length; k++) {
      const d = c.clone();
      d.turn(moves[k]);
      t[i * moves.length + k] = getFn(d);
    }
  }
  return t;
}

// BFS pruning table: index -> min moves to 0, using move table `mt` (size x nMoves)
function buildPruning(size, mt, nMoves) {
  const t = new Uint8Array(size).fill(255);
  t[0] = 0;
  let done = 1;
  const queue = new Int32Array(size);
  queue[0] = 0;
  let head = 0, tail = 1;
  while (head < tail) {
    const i = queue[head++];
    const d = t[i] + 1;
    for (let m = 0; m < nMoves; m++) {
      const j = mt[i * nMoves + m];
      if (t[j] === 255) { t[j] = d; queue[tail++] = j; done++; }
    }
  }
  if (done !== size) throw new Error(`pruning BFS reached ${done}/${size}`);
  return t;
}
// combined-index BFS: state = a * N2 + b, moves act on both coordinates
// `target` is the index of the solved/G1 state (0 except for slice: 494).
function buildPruning2(n1, mt1, n2, mt2, nMoves, target = 0) {
  const size = n1 * n2;
  const t = new Uint8Array(size).fill(255);
  t[target] = 0;
  const queue = new Int32Array(size);
  queue[0] = target;
  let head = 0, tail = 1, done = 1;
  while (head < tail) {
    const i = queue[head++];
    const a = (i / n2) | 0, b = i % n2;
    const d = t[i] + 1;
    for (let m = 0; m < nMoves; m++) {
      const j = mt1[a * nMoves + m] * n2 + mt2[b * nMoves + m];
      if (t[j] === 255) { t[j] = d; queue[tail++] = j; done++; }
    }
  }
  if (done !== size) throw new Error(`pruning2 BFS reached ${done}/${size}`);
  return t;
}

export const T = {};
export function initTables(log) {
  if (T.ready) return;
  const t0 = Date.now();
  // phase-1 move tables
  T.twistMove = buildMoveTable(2187, setTwist, getTwist, ALL18);
  T.flipMove = buildMoveTable(2048, setFlip, getFlip, ALL18);
  T.sliceMove = buildMoveTable(495, setSlice, getSlice, ALL18);
  if (log) log(`move tables p1: ${Date.now() - t0}ms`);
  // phase-1 pruning: slice x flip, slice x twist, twist x flip
  // G1 target is flip=0/twist=0 and slice=494 (middle edges home at 8..11)
  T.sliceFlip = buildPruning2(2048, T.flipMove, 495, T.sliceMove, 18, 494);
  if (log) log(`sliceFlip: ${Date.now() - t0}ms`);
  T.sliceTwist = buildPruning2(2187, T.twistMove, 495, T.sliceMove, 18, 494);
  if (log) log(`sliceTwist: ${Date.now() - t0}ms`);
  T.twistFlip = buildPruning2(2187, T.twistMove, 2048, T.flipMove, 18, 0);
  if (log) log(`twistFlip: ${Date.now() - t0}ms`);
  // phase-2 move tables (G1 moves only)
  T.cpermMove = buildMoveTable(40320, setCPerm, getCPerm, MOVES2);
  T.epermMove = buildMoveTable(40320, setEPerm8, getEPerm8, MOVES2);
  T.mpermMove = buildMoveTable(24, setMPerm, getMPerm, MOVES2);
  T.ccombMove = buildMoveTable(140, setCCombP, getCCombP, MOVES2);
  if (log) log(`move tables p2: ${Date.now() - t0}ms`);
  // phase-2 pruning
  T.mcPerm = buildPruning2(40320, T.cpermMove, 24, T.mpermMove, 10);
  if (log) log(`mcPerm: ${Date.now() - t0}ms`);
  T.epComb = buildPruning2(40320, T.epermMove, 140, T.ccombMove, 10);
  if (log) log(`epComb: ${Date.now() - t0}ms`);
  T.ready = true;
}

// pruning lookups
export function prun1(twist, flip, slice) {
  return Math.max(T.sliceFlip[flip * 495 + slice], T.sliceTwist[twist * 495 + slice], T.twistFlip[twist * 2048 + flip]);
}
export function prun2(cperm, eperm, mperm, ccomb) {
  return Math.max(T.mcPerm[cperm * 24 + mperm], T.epComb[eperm * 140 + ccomb]);
}


// ---------------------------------------------------------------- search
const FACE_OF = m => (m / 3) | 0;
const POW_OF = m => m % 3;
const INV_MOVE = m => FACE_OF(m) * 3 + (m % 3 === 1 ? 1 : 2 - (m % 3));
const OPP = [3, 4, 5, 0, 1, 2]; // opposite face: U<->D, R<->L, F<->B
// Allowed next moves after a move of face `lastFace` (-1 = any), from a list.
// Same face never repeats; opposite-face pairs only in increasing face order
// (they commute, so one order suffices). Precomputed: index lastFace+1.
function allowedNext(moves, lastFace) {
  if (lastFace < 0) return moves;
  const out = [];
  for (const m of moves) {
    const f = FACE_OF(m);
    if (f === lastFace) continue;
    if (f === OPP[lastFace] && f < lastFace) continue;
    out.push(m);
  }
  return out;
}
const NEXT18 = [-1, 0, 1, 2, 3, 4, 5].map(lf => allowedNext(ALL18, lf));
const NEXT2 = [-1, 0, 1, 2, 3, 4, 5].map(lf => allowedNext(MOVES2, lf));
const MOVES2_IDX = new Int8Array(18).fill(-1);
MOVES2.forEach((m, k) => { MOVES2_IDX[m] = k; });

export function inverseCube(c) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { const p = c.cp[i]; cp[p] = i; co[p] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const p = c.ep[i]; ep[p] = i; eo[p] = c.eo[i]; }
  const inv = new Cube();
  inv.cp = cp; inv.co = co; inv.ep = ep; inv.eo = eo;
  return inv;
}
export function invertSolution(sol) {
  const out = new Array(sol.length);
  for (let i = 0; i < sol.length; i++) out[sol.length - 1 - i] = INV_MOVE(sol[i]);
  return out;
}

// Whole-cube rotation transforms (facelet permutation + colour relabel),
// verified against the kit's cube model. PF: U->R, R->D, D->L, L->U, so the
// transformed cube's UD axis is the original's RL axis. PX: U->F, F->D,
// D->B, B->U (FB axis to UD).
const PF = [11, 14, 17, 10, 13, 16, 9, 12, 15, 29, 32, 35, 28, 31, 34, 27, 30, 33, 20, 23, 26, 19, 22, 25, 18, 21, 24, 38, 41, 44, 37, 40, 43, 36, 39, 42, 2, 5, 8, 1, 4, 7, 0, 3, 6, 51, 48, 45, 52, 49, 46, 53, 50, 47];
const PX = [18, 19, 20, 21, 22, 23, 24, 25, 26, 15, 12, 9, 16, 13, 10, 17, 14, 11, 27, 28, 29, 30, 31, 32, 33, 34, 35, 53, 52, 51, 50, 49, 48, 47, 46, 45, 38, 41, 44, 37, 40, 43, 36, 39, 42, 8, 7, 6, 5, 4, 3, 2, 1, 0];
const FMF = { U: 'R', R: 'D', F: 'F', D: 'L', L: 'U', B: 'B' };
const FMX = { U: 'F', R: 'R', F: 'D', D: 'B', L: 'L', B: 'U' };
const FACES = 'URFDLB';
function invFaceMap(fm) { const o = {}; for (const k in fm) o[fm[k]] = k; return o; }
function applyPerm(str, P) { const a = str.split(''); const out = new Array(54); for (let i = 0; i < 54; i++) out[P[i]] = a[i]; return out.join(''); }
function relabel(str, fm) { return str.split('').map(ch => fm[ch]).join(''); }
export function rotateCube(cube, perm, fm) {
  return Cube.fromFacelets(relabel(applyPerm(cube.toFacelets(), perm), fm));
}
export function mapSolutionBack(sol, fmInv) {
  return sol.map(m => FACES.indexOf(fmInv[FACES[FACE_OF(m)]]) * 3 + POW_OF(m));
}
export const AXIS_PF = { perm: PF, fm: FMF, fmInv: invFaceMap(FMF) };
export const AXIS_PX = { perm: PX, fm: FMX, fmInv: invFaceMap(FMX) };

// ---------------------------------------------------------------- solver core
// Global node budget shared across searchAxis calls in one process, so a
// driver can cap total work deterministically (no wall clock allowed).
export const GB = { budget: Infinity, used: 0 };
export function setGlobalNodeBudget(n) { GB.budget = n; GB.used = 0; }
export function globalNodesUsed() { return GB.used; }

// Search one cube in UD-axis coordinates. Returns { sol, nodes, probes }.
// Budgets are counts only (no clock) so repeated runs are byte-identical.
// opts: maxProbes, maxNodes, probeMin, maxLen (only accept < maxLen).
export function searchAxis(cube, opts = {}) {
  // Single DFS to depth L1max, probing every G1 state found. Budgets are
  // counts only (no clock) so repeated runs are byte-identical.
  // opts: maxProbes, maxNodes, L1max, maxLen (only accept < maxLen).
  const maxProbes = opts.maxProbes ?? 10000;
  const maxNodes = opts.maxNodes ?? 100000000;
  const L1max = opts.L1max ?? 13;
  const maxLen = opts.maxLen ?? 24;
  let best = null;
  let nodes = 0, probes = 0, aborted = false;
  const path1 = [];
  // Count a node against the per-call and the global budget. Returns true if over.
  function tick() {
    nodes++;
    GB.used++;
    return nodes > maxNodes || GB.used > GB.budget;
  }

  function phase2(cperm, eperm, mperm, ccomb, maxl, path, lastFace) {
    if (aborted) return null;
    const depth = path.length;
    if (prun2(cperm, eperm, mperm, ccomb) > maxl - depth) return null;
    if (cperm === 0 && eperm === 0 && mperm === 0 && ccomb === 0) return path.slice();
    if (depth >= maxl) return null;
    if (tick()) { aborted = true; return null; }
    for (const m of NEXT2[lastFace + 1]) {
      const k = MOVES2_IDX[m];
      path.push(m);
      const r = phase2(
        T.cpermMove[cperm * 10 + k], T.epermMove[eperm * 10 + k],
        T.mpermMove[mperm * 10 + k], T.ccombMove[ccomb * 10 + k],
        maxl, path, FACE_OF(m));
      if (r) return r;
      path.pop();
      if (aborted) return null;
    }
    return null;
  }

  function probe() {
    // Reconstruct the G1 state from path1 (probes are rare, so this is cheap).
    const g1 = cube.clone();
    g1.apply(path1);
    const cperm = getCPerm(g1), eperm = getEPerm8(g1), mperm = getMPerm(g1), ccomb = getCCombP(g1);
    const p2 = prun2(cperm, eperm, mperm, ccomb);
    const budget = (best ? best.length - 1 : maxLen - 1) - path1.length;
    const d2max = Math.min(12, budget);
    if (d2max < p2) return; // cannot improve; do not count as a probe
    probes++;
    if (probes > maxProbes) { aborted = true; return; }
    if (opts.onProbe) opts.onProbe(path1.slice(), p2, d2max, null);
    let found = null;
    let d2 = d2max;
    while (d2 >= p2) {
      const r = phase2(cperm, eperm, mperm, ccomb, d2, [], -1);
      if (aborted) return;
      if (!r) break;
      found = r;
      d2 = r.length - 1;
    }
    if (found) {
      const total = path1.concat(found);
      if (!best || total.length < best.length) best = total;
      if (opts.onProbe) opts.onProbe(path1.slice(), p2, d2max, found.length);
    }
  }

  function phase1(twist, flip, slice, depth, lastFace) {
    if (aborted) return;
    const p1 = prun1(twist, flip, slice);
    const limit = best ? best.length : maxLen;
    if (depth + p1 >= limit) return; // cannot beat best / maxLen
    if (p1 === 0) {
      probe();
      if (aborted) return;
    }
    if (p1 > L1max - depth) return;
    if (depth >= L1max) return;
    if (tick()) { aborted = true; return; }
    for (const m of NEXT18[lastFace + 1]) {
      path1.push(m);
      phase1(T.twistMove[twist * 18 + m], T.flipMove[flip * 18 + m], T.sliceMove[slice * 18 + m], depth + 1, FACE_OF(m));
      path1.pop();
      if (aborted) return;
    }
  }

  phase1(getTwist(cube), getFlip(cube), getSlice(cube), 0, -1);
  return { sol: best, nodes, probes, aborted };
}
