# Realizable eleven-vertex pieces and the thirteen-vertex search interface

## Eleven vertices: all three types occur

At every order `30m`, `m≥1`, each of the three previously classified eleven-vertex one-exit models occurs as an induced piece with exactly one boundary edge in a planar connected cubic triangle-free graph with minimum edge-cover number `16m`. Build `ElevenWitnessModels`, `ElevenWitnessDrawings`, then `ElevenWitnessGrafts` after `ElevenComplete` and the existing graft drawing toolkit. `graph_matches` identifies these witness graphs with the three classified models. The positive occurrence and the upper classification therefore agree.

## Thirteen vertices: exact lower bound and a verified reduction

The positive result remains **at least eleven** models. The new modules `ThirteenNormalize`, `ThirteenNormalizeSort`, `ThirteenBoardLogic`, and `ThirteenBoardInputs` give a kernel-checked reduction to three sorted 45-Boolean boards. Degree, triangle, fixed-neighborhood, and sorting clauses are valid for the relevant graphs. In each case the 45 flags determine the normalized graph uniquely. A replayed exhaustive certificate and its binding to the obstruction list are separate remaining steps.

## Bridges

`../cubic-bridge-extrema/LeafBridgeFloor.lean` proves in any finite simple graph that the number of one-exit components after deleting any vertex set is a lower bound on the number of bridges. The extremal profiles with `3m` such pieces immediately inherit that bound.
