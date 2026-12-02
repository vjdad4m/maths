# Fifteen-vertex one-exit pieces with an internal bridge, without planarity

There are exactly **ten** isomorphism types of bridge-bearing induced one-exit pieces on fifteen vertices in a triangle-free cubic graph.

| Shores of the chosen internal bridge | Number of types | Construction |
| --- | ---: | --- |
| 9 detached, 6 containing the exterior port | 4 | One of four nine-vertex one-port pieces joined to (K_{3,3}) minus one edge |
| 7 detached, 8 containing the exterior port, distinct ports | 5 | Subdivided (K_{3,3}) joined to one of five eight-vertex two-port pieces |
| 7 detached, 8 containing the exterior port, coincident ports | 1 | Two subdivided copies of (K_{3,3}) joined to a new middle vertex, itself the exterior port |

The first nine models have exactly one internal bridge. The coincident-port model has exactly two. This explains why choosing a different bridge in that last model does not add another isomorphism type. Exactly one of the ten is planar: the known subdivided-cube splice in the first row.

The [exact classification](FifteenUnrestrictedComplete.lean), [bridge count](FifteenUnrestrictedBridgeCounts.lean), and [planarity test](FifteenUnrestrictedPlanarity.lean) are certified in Lean with standard axioms only. [Explicit 22-vertex connected cubic triangle-free ambient graphs](FifteenUnrestrictedAmbient.lean) realize all ten models. This does not classify pieces with no internal bridge.
