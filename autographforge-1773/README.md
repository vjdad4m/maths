# AutoGraphForge 1775, 1796 and 1797: connected zero forcing can be much larger

**All three refuted.** A connected cubic planar graph on 34 vertices has exact connected zero forcing number 17. Its power domination number is at most 2, its total zero forcing number is at most 5, and its ordinary zero forcing number is at most 4. The three proposed upper bounds on connected zero forcing are therefore at most 7, 7 and 6, respectively.

The graph is a 13-rung ladder with a diamond at each end. In each diamond, the two vertices shared by its triangles are twins: any vertex outside the pair is either adjacent to both or to neither. At least one of these twins must be initially colored. A connected initial set must therefore contain a path across the entire ladder, including an end port at each end. A height certificate shows that path contains at least 17 vertices. Selecting one rail, the corresponding two ports, and one twin at each end attains 17 and is a zero forcing set.

Without the connectedness requirement, four seeds suffice. Three seeds start propagation at the left cap and one right-cap twin breaks the symmetry at the far end. Adding the other right twin gives a total zero forcing set of size five. Selecting one twin at each end instead initially observes both entire caps, giving a power domination set of size two. Lean verifies the forcing order and the straight-line planar drawing.

[Graph](CappedLadderGraph.lean) · [Forcing bounds and exact connected number](CappedLadderForcing.lean) · [Planar certificate](CappedLadderPlanar.lean) · [Sources](sources.md)

## All four invariants are exact

The small upper bounds are also attained: ordinary zero forcing 4, total zero forcing 5, power domination 2, and connected zero forcing 17. For ordinary forcing, a first force requires three initially colored vertices in one closed neighborhood, but every forcing seed set already meets both far-apart end-twin pairs. For total forcing, each end twin needs a colored neighbor in its own cap. A first force would require a local three-vertex group and a separate two-vertex group at the other end. For power domination, a single closed neighborhood cannot meet both end-twin pairs.

[Exact lower bounds for the small invariants](CappedLadderSmallExact.lean)

## An infinite separation

For any positive number n of rungs, the two capped rails form a connected cubic graph of order 2n+8. One seed in each end-twin pair is necessary, and the level function forces a connected seed set to use at least n+4 vertices. One complete rail is a connected forcing set of that size. In contrast, the ordinary, total and power upper bounds stay at 4, 5 and 2 for every n. Consequently connected zero forcing is unbounded even when all three of those parameters are simultaneously bounded.

[The uniformly cubic graph](ParametricLadderGraph.lean) · [Uniform forcing sequences](ParametricLadderForcing.lean) · [Exact connected number and unbounded separation](ParametricLadderConnected.lean)
