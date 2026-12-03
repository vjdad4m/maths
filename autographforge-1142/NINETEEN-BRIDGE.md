# Nineteen-vertex planar one-exit pieces with an internal bridge

[The Lean theorem](NineteenBridgeComplete.lean) assigns every qualifying piece to exactly one of 29 pairwise nonisomorphic models. All 29 models are realized in explicit connected planar cubic triangle-free graphs on 28 vertices. This is not a census of bridge-free pieces.

| Shores at the selected bridge | Models | Construction |
| --- | ---: | --- |
| 9 + 10, with two distinct root-shore ports | 11 | A subdivided cube and one of the eleven ordered-port planar ten-vertex models |
| 9 + 10, with a single shared root-shore port | 1 | Two subdivided cubes joined to the same middle vertex |
| 11 + 8 | 6 | Three detached types times two rooted types |
| 13 + 6 | 11 | Eleven detached types times the unique six-vertex two-exit graph |

[The model file](NineteenBridgeModels.lean) checks an internal bridge in each graph. [The distinctness proof](NineteenBridgeDistinct.lean) checks a graph-isomorphism invariant derived from common-neighbor counts. [Ambient realizations](NineteenBridgeWitnesses.lean) give exact integer drawings with the correct induced piece. [The bridge-count certificate](NineteenBridgeCounts.lean) shows that the shared-port type has exactly two internal bridges and each other type has exactly one.
