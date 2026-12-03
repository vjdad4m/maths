# Planar one-exit regions on 21 vertices: the two-bridge decomposition

Let `A` be an induced region of order 21 with exactly one edge to the rest of a finite simple cubic triangle-free graph that has an independent-edge straight-line drawing. If the induced graph has two internal bridges, it is connected, has exactly two bridges, and deleting them gives three connected components. Exactly the following component profiles are permitted by the decomposition theorem:

| Orders | Number of exits from each component in the ambient graph | Internal shapes |
| --- | --- | --- |
| 9, 6, 6 | 1, 2, 2 | Edge-subdivided cube; two copies of the edge-deleted `K₃,₃` |
| 9, 11, 1 | 1, 1, 3 | Edge-subdivided cube; one of the three eleven-vertex one-exit models; a single vertex |

These are **necessary component profiles**. The decomposition theorem alone does not enumerate all ways to join the components or assert that each profile occurs.

## Why only these profiles?

Cut both bridges. There are three cells, the total number of exits across the cells is five, and the order sum is 21. Give a cell of order `n` with `d` exits weight `n+4d`. Each cell has weight at least 13 by the planar port bounds, and the total is 41, so each has weight at most 15. Parity, the six-vertex lower bound for two exits, and the three-vertex boundary bound leave only `(n,d)=(9,1),(11,1),(6,2),(1,3)`. Satisfying the two sums then gives precisely the displayed profiles. The cell models are connected and have no internal bridges, so they really are the components after deletion. Marking a third bridge would force order at least 25 by the general bound.

Lean: [`TwentyOneTwoBridgeCells.lean`](TwentyOneTwoBridgeCells.lean), in particular `twenty_one_two_bridge_decomposition`. The kernel audit reports only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
