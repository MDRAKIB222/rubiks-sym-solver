// opt3.mjs — resumable exact two-phase search (own code, written fresh in this session).
// Same search semantics as opt.mjs's searchOpt (phase-1 DFS to L1max with the
// max-of-three pruning tables, exact phase-2 IDA* at G1 states), but with an
// explicit stack instead of recursion, so a driver can run it in node quanta,
// pause/resume across variants, and share one global budget with no re-done work.
// No wall clock, no randomness: fully deterministic for fixed budgets.
import { BASIC, Cube } from './cube.mjs';
import { T, initTables, MOVES2, getTwist, getFlip, getSlice, getCPerm, prun1, prun2 } from './m2.mjs';
import { permRank, permUnrank, EP_AFF, EP_SRC, CP_MOVE, initCpMove, phase2Exact } from './opt.mjs';
// All phase-1/phase-2 move-table values are < 40320, so Uint16 halves the table
// footprint (better cache residency). Convert the shared tables once, in place.
let CP16 = null;
function cpMoveTable() {
  if (!CP16) { initCpMove(); CP16 = Uint16Array.from(CP_MOVE); }
  return CP16;
}
let U16 = false;
export function useUint16Tables() {
  if (U16) return;
  U16 = true;
  for (const k of ['twistMove', 'flipMove', 'sliceMove', 'cpermMove', 'epermMove', 'mpermMove', 'ccombMove']) {
    T[k] = Uint16Array.from(T[k]);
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

const TMP4 = new Int8Array(4); // scratch for one 4-edge cycle (live only within one step)
// Applies move m's 4-edge cycle to ep in place; old values stay in TMP4[0..3]
// until the next applyCycle call.
function applyCycle(ep, m) {
  const aff = EP_AFF[m], src = EP_SRC[m];
  const a0 = aff[0], a1 = aff[1], a2 = aff[2], a3 = aff[3];
  TMP4[0] = ep[a0]; TMP4[1] = ep[a1]; TMP4[2] = ep[a2]; TMP4[3] = ep[a3];
  ep[a0] = TMP4[src[0]]; ep[a1] = TMP4[src[1]]; ep[a2] = TMP4[src[2]]; ep[a3] = TMP4[src[3]];
}
function cornerParity(cp) { let s = 0; for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++) if (cp[i] > cp[j]) s++; return s & 1; }
function cnk(n, k) { if (k < 0 || k > n) return 0; if (k > n - k) k = n - k; let s = 1; for (let i = 0; i < k; i++) s = (s * (n - i)) / (i + 1); return s; }
function combRank(pos) { let r = 0; for (let k = 0; k < pos.length; k++) r += cnk(pos[k], k + 1); return r; }
// G1 coordinates (cperm-rank, eperm8-rank, mperm-rank, ccomb) from (cpermRank, ep array).
function g1Coords(cpRank, ep) {
  const cp = permUnrank(8, cpRank);
  const pos = [];
  for (let i = 0; i < 8; i++) if (cp[i] < 4) pos.push(i);
  const cc = cornerParity(cp) * 70 + combRank(pos);
  const ep8 = permRank(ep.slice(0, 8));
  const mp = permRank(ep.slice(8, 12).map(v => v - 8));
  return { ep8, mp, cc };
}

// One resumable search over a single cube variant.
// opts: L1max, maxLen (only accept < maxLen), maxNodes (total phase-1 nodes),
//       p2NodeBudget (per phase-2 probe).
export function createSearch(cube, opts = {}) {
  const L1max = opts.L1max ?? 13;
  const maxLen = opts.maxLen ?? 24;
  const maxNodes = opts.maxNodes ?? 100000000;
  const p2NodeBudget = opts.p2NodeBudget ?? 100000;
  const twM = T.twistMove, flM = T.flipMove, slM = T.sliceMove;
  const cpM = cpMoveTable();
  const sfT = T.sliceFlip, stT = T.sliceTwist, tfT = T.twistFlip;
  const ep = new Int8Array(12);
  for (let i = 0; i < 12; i++) ep[i] = cube.ep[i];
  // Stack frames, indexed by depth (0 = root). Parallel arrays, preallocated.
  const D = L1max + 1;
  const tw = new Int32Array(D), fl = new Int32Array(D), sl = new Int32Array(D), cp = new Int32Array(D);
  const lastFace = new Int8Array(D), nextIdx = new Int32Array(D), moveAt = new Int8Array(D);
  const epSave = new Int8Array(D * 4); // old edge values at the 4 slots moved into this depth
  tw[0] = getTwist(cube); fl[0] = getFlip(cube); sl[0] = getSlice(cube); cp[0] = getCPerm(cube);
  lastFace[0] = -1; nextIdx[0] = 0; moveAt[0] = -1;
  let depth = 0;
  let best = null;
  let nodes = 0, probes = 0, p2nodes = 0;
  let done = false, aborted = false;
  const firstFound = {};
  let g1count = 0, minDLB = 99;
  initCpMove();

  // The move list from the root to `d` (rebuilt on demand; probes are rare).
  function pathTo(d) {
    const p = new Array(d);
    for (let i = 1; i <= d; i++) p[i - 1] = moveAt[i];
    return p;
  }
  // Probe a G1 node at depth d (p1 == 0, limit already checked). May improve best.
  function probe(d) {
    g1count++;
    const { ep8, mp, cc } = g1Coords(cp[d], ep);
    const lb2 = prun2(cp[d], ep8, mp, cc);
    if (d + lb2 < minDLB) minDLB = d + lb2;
    const cap = (best ? best.length - 1 : maxLen - 1) - d;
    if (cap < lb2) return;
    probes++;
    const r = phase2Exact(cp[d], ep8, mp, cc, cap > 14 ? 14 : cap, p2NodeBudget);
    p2nodes += r.nodes;
    if (r.sol) {
      const total = pathTo(d).concat(r.sol);
      if (!best || total.length < best.length) {
        best = total;
        if (firstFound[best.length] === undefined) firstFound[best.length] = nodes;
      }
    }
  }

  // Root entry checks (mirrors the recursive version's node entry).
  {
    const p1 = prun1(tw[0], fl[0], sl[0]);
    const limit = maxLen;
    if (p1 < limit) {
      if (p1 === 0) probe(0);
      if (p1 <= L1max && L1max > 0) { nodes++; }
      else done = true;
    } else done = true;
  }

  // Run up to `quantum` more phase-1 node expansions. Returns the live state.
  function run(quantum) {
    let spent = 0;
    while (!done && !aborted && spent < quantum) {
      const moves = NEXT18[lastFace[depth] + 1];
      if (nextIdx[depth] >= moves.length) {
        // All children of this node tried: pop back to the parent.
        if (depth === 0) { done = true; break; }
        const m = moveAt[depth];
        const aff = EP_AFF[m];
        const base = depth * 4;
        ep[aff[0]] = epSave[base]; ep[aff[1]] = epSave[base + 1];
        ep[aff[2]] = epSave[base + 2]; ep[aff[3]] = epSave[base + 3];
        depth--;
        continue;
      }
      const m = moves[nextIdx[depth]++];
      const nd = depth + 1;
      const ctw = twM[tw[depth] * 18 + m];
      const cfl = flM[fl[depth] * 18 + m];
      const limit = best ? best.length : maxLen;
      // Pruning bound, short-circuited: the child is skipped as soon as the
      // running max already rules it out (nd + p1 >= limit, or p1 > L1max -
      // nd), so deep nodes — the bulk of the tree — usually pay for one
      // table instead of three. TwistFlip first: it has the largest mean.
      // (A skip on the limit bound is valid even if p1 == 0: the recursive
      // form checks the limit before probing too. A skip on the L1max bound
      // implies p1 > 0, so no probe is missed.)
      const T1 = limit - nd, T2 = L1max - nd;
      let p1 = tfT[ctw * 2048 + cfl];
      if (p1 >= T1 || p1 > T2) continue;
      const csl = slM[sl[depth] * 18 + m];
      const sf = sfT[cfl * 495 + csl];
      if (sf > p1) p1 = sf;
      if (p1 >= T1 || p1 > T2) continue;
      const st = stT[ctw * 495 + csl];
      if (st > p1) p1 = st;
      if (p1 >= T1 || p1 > T2) continue;
      const ccp = cpM[cp[depth] * 18 + m];
      if (p1 === 0) {
        // Probe needs the child's ep: apply the edge cycle, probe, then undo
        // unless the child is pushed below (in which case keep it applied).
        applyCycle(ep, m);
        cp[nd] = ccp; moveAt[nd] = m;
        probe(nd);
        if (p1 > L1max - nd || nd >= L1max) {
          // Not pushed: undo the cycle from the saved old values.
          const aff = EP_AFF[m];
          ep[aff[0]] = TMP4[0]; ep[aff[1]] = TMP4[1]; ep[aff[2]] = TMP4[2]; ep[aff[3]] = TMP4[3];
          continue;
        }
        // Pushed: keep the cycle; save the old values in the frame.
        const base = nd * 4;
        epSave[base] = TMP4[0]; epSave[base + 1] = TMP4[1];
        epSave[base + 2] = TMP4[2]; epSave[base + 3] = TMP4[3];
        if (++nodes > maxNodes) { aborted = true; done = true; break; }
        spent++;
        tw[nd] = ctw; fl[nd] = cfl; sl[nd] = csl;
        lastFace[nd] = FACE_OF(m); nextIdx[nd] = 0;
        depth = nd;
        continue;
      }
      if (p1 > L1max - nd) continue;
      if (nd >= L1max) continue;
      if (++nodes > maxNodes) { aborted = true; done = true; break; }
      spent++;
      // Push the child: apply the edge cycle, saving old values in the frame.
      applyCycle(ep, m);
      const base = nd * 4;
      epSave[base] = TMP4[0]; epSave[base + 1] = TMP4[1];
      epSave[base + 2] = TMP4[2]; epSave[base + 3] = TMP4[3];
      tw[nd] = ctw; fl[nd] = cfl; sl[nd] = csl;
      cp[nd] = ccp;
      lastFace[nd] = FACE_OF(m); nextIdx[nd] = 0; moveAt[nd] = m;
      depth = nd;
    }
    return { sol: best, nodes, probes, p2nodes, done, aborted, firstFound, g1count, minDLB, depth };
  }
  return { run, get state() { return { sol: best, nodes, probes, p2nodes, done, aborted, firstFound, g1count, minDLB }; } };
}
