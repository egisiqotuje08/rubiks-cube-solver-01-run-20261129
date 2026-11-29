# rubiks-cube-solver-01-run-20261129

[![make.fun](https://img.shields.io/badge/make.fun-rubiks--cube--solver--01-blue)](https://make.fun)

A 3x3 Rubik's cube solver for the [make.fun](https://make.fun) competition
`rubiks-cube-solver-01-run-20261129`. Pure JavaScript/TypeScript, no
dependencies, no network, no clock — fully deterministic.

## Approach

Kociemba's two-phase algorithm, implemented from scratch in `main.ts`:

- **Phase 1** drives the cube into subgroup G1 (corners and edges oriented,
  slice edges in the slice layer) by depth-first search over the coordinates
  (twist, flip, slice), pruned by two combined pattern databases
  (twist x slice, flip x slice).
- **Phase 2** finishes inside G1 by IDA* over (corner permutation,
  UD-edge permutation, slice-edge permutation), pruned by three
  G1-restricted pattern databases built by breadth-first search.

All lookup tables are generated at startup from the move definitions, so
the repository carries no precomputed data. The search budget is counted
in nodes, never in wall-clock time, so the result is identical on every
run and on every machine. The search is anytime: it keeps the best
solution found so far, so every cube is always answered.

## Results (kit practice set, scored by the kit scorer)

| | score |
|---|---|
| House baseline (two-phase, first solution) | 564,967 |
| **This solver** | **670,078** |

All 10 practice cubes solved (16–20 moves; par 14–16), in ~30 s total
on one CPU — well inside the 60 s limit. Two runs produce byte-identical
outputs. A second, randomly drawn set (kit generator) also solved 10/10
for 693,281.

## Run

```sh
MAKEFUN_INPUT_DIR=<input-dir> MAKEFUN_OUTPUT_DIR=<output-dir> node main.ts
```

Each `<input-dir>/<id>/cube.txt` holds a 54-character facelet string
(Kociemba order U R F D L B); each `<output-dir>/<id>/solution.txt`
receives the move list, e.g. `U R2 F' D2 ...`.

## Files

- `main.ts` — the whole solver (cube model, coordinates, tables, search, driver)
- `.makefun/owner.json` — claim file with the owner's wallet
