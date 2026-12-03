# Exactly four planar 21-vertex one-exit types with two internal bridges

Let `A` be an induced region of order 21 with exactly one edge to the rest of a finite simple cubic triangle-free graph with an independent-edge straight-line drawing. If the induced graph has at least two internal bridges, it has **exactly two**, and there are **exactly four** possible graphs up to isomorphism. All four occur in connected planar cubic triangle-free ambient graphs with 30 vertices, the smallest possible ambient order for a 21-vertex one-exit region.

## Catalog

| Models | Bridge-deletion components | Attachment pattern |
| --- | --- | --- |
| 0 | Edge-subdivided cube and two copies of edge-deleted `K₃,₃` | One path of pieces, with the cube on one end and the exterior edge at the other end. |
| 1–3 | Edge-subdivided cube, one of the three eleven-vertex one-exit models, and a single vertex | The single vertex touches both larger components and carries the exterior edge. |

The two degree-two vertices in each six-vertex piece can be exchanged by an automorphism. Thus the path does not produce additional cases from choosing which port faces in which direction. This result does not classify pieces with zero or one internal bridge.

## Proof outline

Cut both bridges. There are three cells, their combined exit count is five, and their order sum is 21. Give a cell of order `n` with `d` exits weight `n+4d`. The planar port bounds give each cell weight at least 13, and the total is 41, so each has weight at most 15. Parity and the smaller port bounds leave only `(n,d)=(9,1),(11,1),(6,2),(1,3)`. This gives exactly two cell profiles. The cell models are connected and bridge-free, so they are exactly the components after deletion. Three marked bridges would force order at least 25.

The single exterior edge and the inter-cell links then force the two attachment patterns in the table. The four splices are pairwise nonisomorphic by checked closed-walk signatures. Explicit integer-coordinate drawings certify all four ambient graphs. Finally, the complement of a one-exit region is also one-exit and needs at least nine vertices in a planar cubic triangle-free graph.

## Checked files

- [Exact classification and four realizations](TwentyOneTwoBridgeComplete.lean)
- [Bridge-deletion components](TwentyOneTwoBridgeCells.lean), [attachment patterns](TwentyOneTwoBridgeLinks.lean), and [catalog completeness](TwentyOneTwoBridgeGlue.lean)
- [Explicit model graphs and bridge certificates](TwentyOneTwoBridgeModels.lean) and [pairwise distinctness](TwentyOneTwoBridgeDistinct.lean)
- [Ambient order lower bounds](BridgeAmbientBounds.lean)

The classification and realizations use only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
