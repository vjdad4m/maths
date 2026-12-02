# The first unrestricted one-exit piece with an internal bridge

In a triangle-free cubic ambient graph, 13 is the smallest possible order of a one-exit induced piece with an internal bridge. There is **exactly one** such type at order 13, and it is nonplanar.

- [`UnrestrictedBridgeComplete.lean`](UnrestrictedBridgeComplete.lean) extracts the two shores of orders seven and six. The seven-vertex one-exit side is the edge-subdivided K₃,₃; the six-vertex two-exit side is K₃,₃ minus one edge. The rooted gluing proof fixes the endpoints of the internal bridge and identifies the entire piece.
- [`UnrestrictedBridgeAmbient.lean`](UnrestrictedBridgeAmbient.lean) verifies attainment: the canonical 13-vertex piece occurs in a connected cubic triangle-free graph on 20 vertices. It checks the induced embedding, the single exit, and the actual internal bridge.
- [`BridgeShoreGenericGlue.lean`](BridgeShoreGenericGlue.lean) is the common gluing theorem used for this result and the [planar 15-vertex result](FIFTEEN-BRIDGE.md).
- The universal lower bound is the existing [`triangle_free_small_leaf_no_bridge`](../cubic-bridge-extrema/ShortLeafBridges.lean). The canonical piece fails the planar independent-edge drawing predicate because it contains an edge-subdivided K₃,₃.

These proofs were audited with Lean 4.33.1 and only standard axioms.
