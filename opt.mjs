// opt.mjs — exact-optimal-oriented two-phase solver, written fresh in this session.
// Reuses the coordinate/pruning-table generators from ../solver/m2.mjs (own prior
// work) and the cubie model from ../solver/cube.mjs. Search core is new:
//  - phase-1 DFS maintains twist/flip/slice/cperm by table lookup and the edge
//    permutation in a preallocated per-depth stack (no Cube.clone per G1 node).
//  - at a G1 node, phase-2 is a single exact IDA* (increasing depth from the
//    pruning lower bound), run only when the pruning bound can beat the best.
//  - budgets are node counts only: deterministic, no clock, no randomness.
import { BASIC, Cube } from './cube.mjs';
import { T, initTables, MOVES2, getTwist, getFlip, getSlice, getCPerm, prun1, prun2 } from './m2.mjs';

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
export function permRank(p) {
  let r = 0;
  for (let i = 0; i < p.length; i++) {
    let c = 0;
    for (let j = i + 1; j < p.length; j++) if (p[j] < p[i]) c++;
    r += c * FACT[p.length - 1 - i];
  }
  return r;
}
export function permUnrank(n, idx) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  const p = new Array(n);
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i]; const k = (idx / f) | 0; idx %= f; p[i] = avail.splice(k, 1)[0]; }
  return p;
}
function cnk(n, k) { if (k < 0 || k > n) return 0; if (k > n - k) k = n - k; let s = 1; for (let i = 0; i < k; i++) s = (s * (n - i)) / (i + 1); return s; }
function combRank(pos) { let r = 0; for (let k = 0; k < pos.length; k++) r += cnk(pos[k], k + 1); return r; }
function cornerParity(cp) { let s = 0; for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++) if (cp[i] > cp[j]) s++; return s & 1; }

// ---- edge-permutation move tables: EP_MOVE[m][i] = index in old ep whose cubie lands in slot i
export const EP_MOVE = [];
{
  for (let m = 0; m < 18; m++) {
    const face = BASIC[(m / 3) | 0];
    const rep = (m % 3) + 1;
    let perm = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    for (let r = 0; r < rep; r++) {
      const np = new Array(12);
      for (let i = 0; i < 12; i++) np[i] = perm[face.ep[i]];
      perm = np;
    }
    EP_MOVE.push(Int8Array.from(perm));
  }
}
// For each move, the 4 edge slots that move (a cycle) and, for each, which
// saved slot its new cubie comes from. Lets the DFS update ep in place.
export const EP_AFF = [];
export const EP_SRC = [];
{
  for (let m = 0; m < 18; m++) {
    const pm = EP_MOVE[m];
    const aff = [];
    for (let i = 0; i < 12; i++) if (pm[i] !== i) aff.push(i);
    EP_AFF.push(Int8Array.from(aff));
    EP_SRC.push(Int8Array.from(aff.map(a => aff.indexOf(pm[a]))));
  }
}
// corner-permutation move table: CP_MOVE[cpRank][m] = cpRank after move m
export let CP_MOVE = null;
export function initCpMove() {
  if (CP_MOVE) return;
  CP_MOVE = new Int32Array(40320 * 18);
  for (let idx = 0; idx < 40320; idx++) {
    const cp = permUnrank(8, idx);
    for (let m = 0; m < 18; m++) {
      const face = BASIC[(m / 3) | 0];
      const rep = (m % 3) + 1;
      let cur = cp;
      for (let r = 0; r < rep; r++) {
        const np = new Array(8);
        for (let i = 0; i < 8; i++) np[i] = cur[face.cp[i]];
        cur = np;
      }
      CP_MOVE[idx * 18 + m] = permRank(cur);
    }
  }
}

const FACE_OF = m => (m / 3) | 0;
const OPP = [3, 4, 5, 0, 1, 2];
const ALL18 = Array.from({ length: 18 }, (_, i) => i);
function allowedNext(moves, lastFace) {
  if (lastFace < 0) return moves;
  const out = [];
  for (const m of moves) { const f = FACE_OF(m); if (f === lastFace) continue; if (f === OPP[lastFace] && f < lastFace) continue; out.push(m); }
  return out;
}
const NEXT18 = [-1, 0, 1, 2, 3, 4, 5].map(lf => allowedNext(ALL18, lf));
const NEXT2 = [-1, 0, 1, 2, 3, 4, 5].map(lf => allowedNext(MOVES2, lf));
const MOVES2_IDX = new Int8Array(18).fill(-1);
MOVES2.forEach((m, k) => { MOVES2_IDX[m] = k; });

// ---- exact phase-2 IDA*: shortest G1 sequence <= cap, or null. Node-counted.
// The node budget is cumulative across depth levels (one probe spends at most
// `budget` total, not per level). Always returns { sol, nodes } so callers can
// account for the nodes spent even when the probe fails.
export function phase2Exact(cp, ep, mp, cc, cap, budget) {
  const path = [];
  let nodes = 0;
  function dfs(c, e, m, co, depth, lastFace, limit) {
    if (prun2(c, e, m, co) > limit - depth) return null;
    if (c === 0 && e === 0 && m === 0 && co === 0) return path.slice();
    if (depth >= limit) return null;
    if (++nodes > budget) return null;
    for (const mv of NEXT2[lastFace + 1]) {
      const k = MOVES2_IDX[mv];
      path.push(mv);
      const r = dfs(T.cpermMove[c * 10 + k], T.epermMove[e * 10 + k], T.mpermMove[m * 10 + k], T.ccombMove[co * 10 + k], depth + 1, FACE_OF(mv), limit);
      if (r) return r;
      path.pop();
      if (nodes > budget) return null;
    }
    return null;
  }
  const lb = prun2(cp, ep, mp, cc);
  for (let d = lb; d <= cap; d++) {
    const r = dfs(cp, ep, mp, cc, 0, -1, d);
    if (r) return { sol: r, nodes };
    if (nodes > budget) break;
  }
  return { sol: null, nodes };
}

// ---- G1 coordinates from (cperm, ep array)
function g1Coords(cpRank, ep) {
  const cp = permUnrank(8, cpRank);
  const pos = [];
  for (let i = 0; i < 8; i++) if (cp[i] < 4) pos.push(i);
  const cc = cornerParity(cp) * 70 + combRank(pos);
  const ep8 = permRank(ep.slice(0, 8));
  const mp = permRank(ep.slice(8, 12).map(v => v - 8));
  return { ep8, mp, cc };
}

// ---- main search: one cube, one axis variant.
// opts: L1max, maxLen (only accept < maxLen), maxNodes, p2NodeBudget.
// Returns { sol, nodes, probes, p2calls, p2nodes }.
export function searchOpt(cube, opts = {}) {
  const L1max = opts.L1max ?? 13;
  const maxLen = opts.maxLen ?? 24;
  const maxNodes = opts.maxNodes ?? 100000000;
  const p2NodeBudget = opts.p2NodeBudget ?? 200000;
  let best = null;
  let nodes = 0, probes = 0, p2calls = 0, p2nodes = 0;
  let aborted = false;
  // Diagnostics: nodes at which `best` first reached each length; G1-state stats.
  const firstFound = {};
  let g1count = 0, minDLB = 99;
  const path1 = [];
  // Local aliases so the hot loop avoids property lookups on T.
  const twM = T.twistMove, flM = T.flipMove, slM = T.sliceMove;
  const sfT = T.sliceFlip, stT = T.sliceTwist, tfT = T.twistFlip;
  const ep = new Int8Array(12);
  for (let i = 0; i < 12; i++) ep[i] = cube.ep[i];
  const tmp4 = new Int8Array(4); // scratch for the 4-edge cycle (only live across one child call setup)
  function phase1(tw, fl, sl, cp, depth, lastFace) {
    if (aborted) return;
    const a = sfT[fl * 495 + sl], b = stT[tw * 495 + sl], c = tfT[tw * 2048 + fl];
    const p1 = a > b ? (a > c ? a : c) : (b > c ? b : c);
    const limit = best ? best.length : maxLen;
    if (depth + p1 >= limit) return;
    if (p1 === 0) {
      g1count++;
      const { ep8, mp, cc } = g1Coords(cp, ep);
      const lb2 = prun2(cp, ep8, mp, cc);
      if (depth + lb2 < minDLB) minDLB = depth + lb2;
      const cap = (best ? best.length - 1 : maxLen - 1) - depth;
      if (cap >= lb2) {
        probes++;
        p2calls++;
        const r = phase2Exact(cp, ep8, mp, cc, cap > 14 ? 14 : cap, p2NodeBudget);
        p2nodes += r.nodes;
        if (r.sol) {
          const total = path1.concat(r.sol);
          if (!best || total.length < best.length) {
            best = total;
            if (firstFound[best.length] === undefined) firstFound[best.length] = nodes;
          }
        }
      }
      if (aborted) return;
    }
    if (p1 > L1max - depth) return;
    if (depth >= L1max) return;
    if (++nodes > maxNodes) { aborted = true; return; }
    const moves = NEXT18[lastFace + 1];
    let order = moves;
    if (opts.orderMoves) {
      // Order children by their phase-1 pruning value (ascending): the most
      // promising branches first, so a truncated search finds short solutions
      // early. Costs extra lookups per node; only worth it under a node budget.
      const scored = [];
      for (let mi = 0; mi < moves.length; mi++) {
        const m = moves[mi];
        const a2 = sfT[flM[fl * 18 + m] * 495 + slM[sl * 18 + m]];
        const b2 = stT[twM[tw * 18 + m] * 495 + slM[sl * 18 + m]];
        const c2 = tfT[twM[tw * 18 + m] * 2048 + flM[fl * 18 + m]];
        scored.push([a2 > b2 ? (a2 > c2 ? a2 : c2) : (b2 > c2 ? b2 : c2), m]);
      }
      scored.sort((x, y) => x[0] - y[0]);
      order = scored.map(x => x[1]);
    }
    for (let mi = 0; mi < order.length; mi++) {
      const m = order[mi];
      const aff = EP_AFF[m], src = EP_SRC[m];
      const a0 = aff[0], a1 = aff[1], a2 = aff[2], a3 = aff[3];
      const t0 = ep[a0], t1 = ep[a1], t2 = ep[a2], t3 = ep[a3];
      tmp4[0] = t0; tmp4[1] = t1; tmp4[2] = t2; tmp4[3] = t3;
      ep[a0] = tmp4[src[0]]; ep[a1] = tmp4[src[1]]; ep[a2] = tmp4[src[2]]; ep[a3] = tmp4[src[3]];
      path1.push(m);
      phase1(twM[tw * 18 + m], flM[fl * 18 + m], slM[sl * 18 + m], CP_MOVE[cp * 18 + m], depth + 1, FACE_OF(m));
      path1.pop();
      ep[a0] = t0; ep[a1] = t1; ep[a2] = t2; ep[a3] = t3;
      if (aborted) return;
    }
  }

  initCpMove();
  phase1(getTwist(cube), getFlip(cube), getSlice(cube), getCPerm(cube), 0, -1);
  return { sol: best, nodes, probes, p2calls, p2nodes, aborted, firstFound, g1count, minDLB };
}
