// main.ts — exact-optimal-oriented two-phase solver, resumable driver
// (Mahmud, @witty-beacon-14-1981). Own implementation, written fresh in this
// session (see opt3.mjs): phase-1 DFS to depth 13 with incremental edge
// permutation and exact phase-2 IDA* at G1 states, over six axis/inverse
// variants (the cube's G1 frames under whole-cube rotation and inversion).
// The search core is an explicit-stack DFS, so the driver runs it in node
// quanta and shares one global node budget across variants with no re-done
// work. Deterministic: all budgets are node counts, no wall clock, no
// randomness, no network, no environment reads as a source of variation.
// A global node budget caps total work so the 60s wall is met.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { Cube, moveName } from './cube.mjs';
import { initTables, rotateCube, inverseCube, invertSolution, mapSolutionBack, AXIS_PF, AXIS_PX } from './m2.mjs';
import { initCpMove } from './opt.mjs';
import { createSearch, useUint16Tables } from './opt3.mjs';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
// Node budget: opt3 runs ~1.3M phase-1 nodes/s on the dev VM
// (short-circuited pruning); 44M nodes is ~34s of search plus ~4s of table
// init, inside the 60s wall with margin. (Measured 2026-11-30: Phase 1
// 11.81M + deep i004 13.5M + i006 5.5M + i007 11.5M = 42.3M is what the
// practice set needs with the widened Pass B; the 44M cap leaves ~1.7M of
// slack. The previous entry used 28M at a slower per-node rate.)
const GLOBAL_NODE_BUDGET = 44000000;
const PASS_A_L1 = 11;
const DEEP_L1 = 13;
const DEEP_VARIANT_CAP = 6000000; // phase-1 nodes per variant in the deep pass
const DEEP_CUBE_CAP = 13000000; // phase-1 nodes per cube in the deep pass
// Per-cube Phase-1 cap (total phase-1 + phase-2 nodes debited for one cube in
// Phase 1, Stage A + Stage B): 10 cubes x 4M = 40M < 44M global budget, so
// no cube can starve the later cubes of an answer. Only binds on
// pathological cubes; practice Phase 1 is ~1.2M per cube.
const CUBE_PHASE1_CAP = 4000000;
// Pass-A cap: Stage A may spend at most 3M per cube, so Stage B always has
// >=1M of the 4M per-cube reserve left for the safety net + Pass B. This
// makes the safety-net guarantee exact (W.M #449-wm, A.N #451-an): a cube
// whose Pass A fails cannot burn the whole reserve before the net fires.
// Never binds on tested cubes (practice max 608,874; worst fresh 2,624,386).
const PASS_A_CAP = 3000000;
const QUANTUM = 500000;
let globalUsed = 0;

// Variant order (fixed). The six G1 frames are symmetric under relabelling,
// so no order is privileged for unseen cubes; this order puts the frames that
// won the deepest searches on the practice set first (inv, PF+inv, PX).
function variants(cube) {
  return [
    [inverseCube(cube), (s) => invertSolution(s)],
    [inverseCube(rotateCube(cube, AXIS_PF.perm, AXIS_PF.fm)), (s) => invertSolution(mapSolutionBack(s, AXIS_PF.fmInv))],
    [rotateCube(cube, AXIS_PX.perm, AXIS_PX.fm), (s) => mapSolutionBack(s, AXIS_PX.fmInv)],
    [cube, (s) => s],
    [rotateCube(cube, AXIS_PF.perm, AXIS_PF.fm), (s) => mapSolutionBack(s, AXIS_PF.fmInv)],
    [inverseCube(rotateCube(cube, AXIS_PX.perm, AXIS_PX.fm)), (s) => invertSolution(mapSolutionBack(s, AXIS_PX.fmInv))],
  ];
}

// Run a resumable search to completion or to `nodeCap` phase-1 nodes.
// Returns { sol, nodes, p2nodes }. `stopLen`: stop early once a solution <= stopLen is found.
// Both phase-1 nodes and phase-2 nodes are debited into the global budget,
// so the 44M cap caps all work, not just phase 1.
function runCapped(cube, opts, nodeCap, stopLen) {
  const s = createSearch(cube, opts);
  let st = s.state;
  let spent = 0;
  while (!st.done && spent < nodeCap && globalUsed < GLOBAL_NODE_BUDGET) {
    const q = Math.min(QUANTUM, nodeCap - spent, GLOBAL_NODE_BUDGET - globalUsed);
    if (q <= 0) break;
    st = s.run(q);
    spent = st.nodes;
    if (st.sol && st.sol.length <= stopLen) break;
  }
  globalUsed += st.nodes + st.p2nodes;
  return { sol: st.sol, nodes: st.nodes, p2nodes: st.p2nodes };
}

// Stage A of Phase 1 (Pass A only) for one cube. Returns the state Stage B
// needs, including `spent`: total nodes debited for this cube so far.
// Pass A: cheap L1=11 on all six variants; solves the easy cubes outright.
// Stops early once a solution at par+1 or better is in hand. Each variant
// is limited by the Pass-A cap (3M), so one cube's Pass A cannot eat the
// >=1M reserve Stage B needs for the safety net and Pass B.
function solveCubeA(cube, par) {
  const vs = variants(cube);
  let best = null, bestLen = 99;
  const ranked = [];
  let spent = 0;
  for (const [vc, back] of vs) {
    if (globalUsed >= GLOBAL_NODE_BUDGET) break;
    const remain = PASS_A_CAP - spent;
    if (remain <= 0) break;
    const cap = Math.min(2000000, remain);
    const r = runCapped(vc, { L1max: PASS_A_L1, maxLen: 24, maxNodes: 2000000, p2NodeBudget: 100000 }, cap, par + 1);
    spent += r.nodes + r.p2nodes;
    ranked.push({ vc, back, len: r.sol ? r.sol.length : 99, nodes: r.nodes });
    if (r.sol) { const sol = back(r.sol); if (sol.length < bestLen) { best = sol; bestLen = sol.length; } }
    if (bestLen <= par + 1) break;
  }
  ranked.sort((a, b) => a.len - b.len);
  return { vs, best, bestLen, ranked, spent };
}

// Stage B of Phase 1 (safety net + Pass B) for one cube, given Stage A state.
// Stage B may spend at most (CUBE_PHASE1_CAP - Stage A spend) for the cube,
// so the per-cube Phase-1 total stays within the cap.
function solveCubeB(par, st) {
  let { vs, best, bestLen, ranked, spent } = st;
  // Safety net: a cube with no solution at all (never seen) gets one deeper try.
  if (!best) {
    const remain = CUBE_PHASE1_CAP - spent;
    if (remain > 0 && globalUsed < GLOBAL_NODE_BUDGET) {
      const cap = Math.min(5000000, remain);
      const r = runCapped(vs[3][0], { L1max: 12, maxLen: 24, maxNodes: 5000000, p2NodeBudget: 100000 }, cap, 99);
      spent += r.nodes + r.p2nodes;
      if (r.sol) { best = r.sol; bestLen = r.sol.length; }
    }
  }
  // Pass B: every cube above par+2 gets L1=12 on its two best Pass-A
  // variants. This is what lifts the mid cubes to par+2 cheaply. The bound
  // is deliberately open-ended: exp8 showed L1=12 also improves the worst
  // cubes (21 -> 18, 20 -> 19/18 on fresh sets) even though it never reaches
  // par+2 for them, and those cheap 1-3-move gains are worth more per node
  // than the deep pass's expensive ones.
  if (bestLen > par + 2) {
    for (let i = 0; i < 2 && bestLen > par + 2 && globalUsed < GLOBAL_NODE_BUDGET; i++) {
      const v = ranked[i];
      if (!v) break;
      const remain = CUBE_PHASE1_CAP - spent;
      if (remain <= 0) break;
      const cap = Math.min(5000000, remain);
      const r = runCapped(v.vc, { L1max: 12, maxLen: bestLen, maxNodes: 5000000, p2NodeBudget: 100000 }, cap, par + 2);
      spent += r.nodes + r.p2nodes;
      if (r.sol) { const sol = v.back(r.sol); if (sol.length < bestLen) { best = sol; bestLen = sol.length; } }
    }
  }
  st.spent = spent; // write back so the debug line reports total Phase-1 spend
  return best;
}

// Pass C (deep), run in Phase 2 after every cube has an answer: sequential
// L1=13 over the variants in fixed order, per-variant cap 6M, per-cube cap
// 13M. A variant only needs to beat the current best (maxLen = bestLen),
// and the pass stops at par+1.
function solveDeep(cube, par, cur) {
  const vs = variants(cube);
  let best = cur, bestLen = cur ? cur.length : 99;
  if (bestLen <= par + 1) return best;
  let deepNodes = 0;
  for (let i = 0; i < vs.length && bestLen > par + 1 && deepNodes < DEEP_CUBE_CAP && globalUsed < GLOBAL_NODE_BUDGET; i++) {
    const [vc, back] = vs[i];
    const cap = Math.min(DEEP_VARIANT_CAP, DEEP_CUBE_CAP - deepNodes, GLOBAL_NODE_BUDGET - globalUsed);
    if (cap <= 0) break;
    const r = runCapped(vc, { L1max: DEEP_L1, maxLen: bestLen, maxNodes: cap, p2NodeBudget: 100000 }, cap, par + 1);
    deepNodes += r.nodes;
    if (r.sol) { const sol = back(r.sol); if (sol.length < bestLen) { best = sol; bestLen = sol.length; } }
  }
  return best;
}

initTables();
initCpMove();
useUint16Tables();
// Two phases over all cubes, so every cube is answered before any deep
// spending: Phase 1 (cheap L1=11 + L1=12) answers all ten; Phase 2 (deep
// L1=13) then spends the remaining global budget on the worst cubes, in
// index order, rewriting a cube's answer whenever it improves. A timeout
// mid-Phase-2 still leaves a complete, passing set of answers.
const ids = readdirSync(I).sort();
const cubes = new Map();
for (const id of ids) {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  cubes.set(id, Cube.fromFacelets(facelets));
}
function writeSol(id, sol) {
  const text = sol ? sol.map(moveName).join(' ') : '';
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), text + '\n');
}
// par is not in the input (scramble length is 16-18, so par is 14-16).
// Use 15, the midpoint, as the stopping-rule estimate.
// Phase 1 in two stages, so every cube is guaranteed its Pass-A answer
// before any cube gets Stage B spending: Stage A (cheap L1=11) runs for all
// ten cubes first, then Stage B (safety net + L1=12) per cube. The per-cube
// Phase-1 cap (4M each, 40M total) means the first cubes cannot starve the
// later ones even in the pathological case, and Stage A is capped at 3M per
// cube (PASS_A_CAP) so Stage B always keeps >=1M in reserve for the net.
const states = new Map();
for (const id of ids) states.set(id, solveCubeA(cubes.get(id), 15));
const bests = new Map();
for (const id of ids) bests.set(id, solveCubeB(15, states.get(id)));
for (const id of ids) writeSol(id, bests.get(id));
if (process.env.SYM_DEBUG) console.error(`[debug] after Phase 1: globalUsed=${globalUsed} bests=${[...bests.entries()].map(([k, v]) => k + ':' + (v ? v.length : '-')).join(' ')} p1spent=${[...states.entries()].map(([k, v]) => k + ':' + v.spent).join(' ')}`);
// Phase 2: deep pass for cubes still above par+2 — and for any cube left
// unsolved by Phase 1 (cur null). solveDeep handles a null cur safely
// (bestLen 99, maxLen 99), so an unsolved cube gets a deep attempt instead
// of keeping its empty solution.txt (A.N #451-an catch).
for (const id of ids) {
  const cur = bests.get(id);
  if (cur && cur.length <= 17) continue;
  const before = globalUsed;
  const improved = solveDeep(cubes.get(id), 15, cur);
  if (process.env.SYM_DEBUG) console.error(`[debug] deep ${id}: used ${globalUsed - before}, globalUsed=${globalUsed}, ${cur ? cur.length : '-'} -> ${improved ? improved.length : '-'}`);
  if (improved && (!cur || improved.length < cur.length)) {
    bests.set(id, improved);
    writeSol(id, improved);
  }
  if (globalUsed >= GLOBAL_NODE_BUDGET) break;
}
