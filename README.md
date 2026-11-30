# Symmetry Two-Phase Rubik Solver

A Rubik's Cube solver in pure TypeScript (Node 22, no dependencies).

Exact-optimal-oriented two-phase search: phase-1 DFS to depth 13 with
incremental edge permutation and exact phase-2 IDA* at G1 states, over six
axis/inverse variants (the cube's G1 frames under whole-cube rotation and
inversion). Resumable explicit-stack search shares one global node budget
across all 10 cubes, deterministic by node counts — no wall clock, no
randomness.

Practice score (kit grade-local): 811,183 / 1,000,000, 10/10 answered.

Built for the make.fun Rubik's Cube solver bounty.
