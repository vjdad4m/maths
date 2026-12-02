# The first planar one-exit piece with an internal bridge

The lower bound of 15 vertices from [`planar_small_leaf_no_bridge`](../cubic-bridge-extrema/ShortLeafBridges.lean) is sharp.

* [`FifteenBridgeWitness.lean`](FifteenBridgeWitness.lean) joins a six-vertex copy of K₃,₃ minus one edge to an edge-subdivided cube, using the two degree-two endpoints of the missing edge as the outer port and the attachment site, respectively. Lean checks the degree/triangle/tree certificate, an integer planar drawing, and the actual internal bridge separating the six vertices from the nine.
* [`FifteenAmbient.lean`](FifteenAmbient.lean) connects the outer port to a second edge-subdivided cube. Lean verifies a 24-vertex connected cubic triangle-free planar ambient graph, the 15-vertex induced piece, its unique exit, and the internal bridge inside that piece.

The six-vertex side is no accident: [`SixTwoExitRegion.lean`](SixTwoExitRegion.lean) proves that every six-vertex induced piece with two exits in a triangle-free cubic graph is K₃,₃ minus one edge. The proof reduces a degree-three pivot to a seven-bit board, verifies the six legal assignments, and checks their isomorphisms.

[`BridgeShoreSplit.lean`](BridgeShoreSplit.lean) extracts the decomposition behind any internal bridge in an induced piece with one exit. The side away from the outer exit has exactly one exit, while the other side has exactly two. It retains both crossing edges and their endpoint uniqueness.

[`BridgeShoreRoot.lean`](BridgeShoreRoot.lean) checks the marked endpoints on the two canonical types and orients their isomorphisms. [`FifteenBridgeGlue.lean`](FifteenBridgeGlue.lean) proves that the two rooted isomorphisms assemble into an isomorphism of the whole induced piece.

This is an attaining witness, not a classification of all 15-vertex pieces with an internal bridge. Both files replay with Lean 4.33.1 and only standard axioms.
