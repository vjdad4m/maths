# The first planar one-exit piece with an internal bridge

There is **exactly one** bridge-bearing isomorphism type at order 15. The lower bound of 15 vertices from [`planar_small_leaf_no_bridge`](../cubic-bridge-extrema/ShortLeafBridges.lean) is sharp.

* [`FifteenBridgeWitness.lean`](FifteenBridgeWitness.lean) joins a six-vertex copy of K₃,₃ minus one edge to an edge-subdivided cube, using the two degree-two endpoints of the missing edge as the outer port and the attachment site, respectively. Lean checks the degree/triangle/tree certificate, an integer planar drawing, and the actual internal bridge separating the six vertices from the nine.
* [`FifteenAmbient.lean`](FifteenAmbient.lean) connects the outer port to a second edge-subdivided cube. Lean verifies a 24-vertex connected cubic triangle-free planar ambient graph, the 15-vertex induced piece, its unique exit, and the internal bridge inside that piece.

The six-vertex side is no accident: [`SixTwoExitRegion.lean`](SixTwoExitRegion.lean) proves that every six-vertex induced piece with two exits in a triangle-free cubic graph is K₃,₃ minus one edge. The proof reduces a degree-three pivot to a seven-bit board, verifies the six legal assignments, and checks their isomorphisms.

[`BridgeShoreSplit.lean`](BridgeShoreSplit.lean) extracts the decomposition behind any internal bridge in an induced piece with one exit. The side away from the outer exit has exactly one exit, while the other side has exactly two. It retains both crossing edges and their endpoint uniqueness.

[`BridgeShoreRoot.lean`](BridgeShoreRoot.lean) checks the marked endpoints on the two canonical types and orients their isomorphisms. [`FifteenBridgeGlue.lean`](FifteenBridgeGlue.lean) proves that the two rooted isomorphisms assemble into an isomorphism of the whole induced piece.

The [shore-size and shore-type theorem](FifteenBridgeShoreTypes.lean) forces the two orders to be nine and six: the detached one-exit shore is an edge-subdivided cube, and the two-exit shore is K₃,₃ minus one edge. [`FifteenBridgeComplete.lean`](FifteenBridgeComplete.lean) combines the rooted isomorphisms into the exact uniqueness theorem. [`FifteenBridgeOnly.lean`](FifteenBridgeOnly.lean) checks explicit bypasses for every other edge, so the unique type has exactly one internal bridge and is not Hamiltonian. This does not classify the bridge-free 15-vertex pieces. Lean 4.33.1 audits use only standard axioms.
