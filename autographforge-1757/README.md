# AutoGraphForge 1759: regular triameter versus independence

**Refuted even for connected cubic graphs.** The graph here has 40 vertices, independence number exactly 16, and triameter exactly 54. In particular 54 > 3·16.

Connect one central vertex to three identical arms. Each arm is a chain of two diamonds (copies of K₄ with one edge removed), capped by a K₄ in which one edge is subdivided. The connection ports have degree two before joining, so all vertices have degree three after the bridges are added.

In each arm, the two outward triangles and the bridge between the diamonds partition the eight diamond vertices into three cliques. The cap partitions into a triangle and an edge. Those fifteen cliques and the central singleton give an independence upper bound of sixteen; Lean verifies an independent set of that size.

Every vertex is within nine edges of the center. The chosen endpoint in each arm is exactly nine edges away, and every edge changes each signed arm-height label by at most one. The three chosen endpoints are pairwise distance eighteen. Thus the ordinary distinct-triple triameter is exactly 54.

[Graph, regularity, connectivity and independence](DiamondArmWitness.lean) · [Triameter certificate](DiamondArmTriameter.lean) · [Source](sources.md)

## Universal replacement

For every finite connected graph, the triameter is at most **4α−1**. In fact every triple with even perimeter has perimeter at most **4α−2**. For the universally valid coefficient-four bound, see Hak and Kozerenko, [Triameter, distance packings, and vertex connectivity](https://arxiv.org/abs/2611.17259), Corollary 5.1. The Lean proof here uses a direct distance-layer argument rather than a projection of the whole graph.

For each of three vertices, select one vertex at every even distance up to a chosen radius. The selected sets are independent and have no cross edges if the radii leave a gap of at least two between centers. With even perimeter, set each radius to one less than its integer tripod length. If all three lengths are even, the layer count needs one more vertex. The three radius balls have no edges joining them, so connectedness gives a vertex outside their union that avoids every selected vertex. A zero arm reduces to the two-vertex geodesic bound. For odd perimeter, retain one even floored arm as a radius, if possible, and decrease the other two; when two arms floor to zero, use the farthest pair instead.

[Radial independent sets](IndependentRadialPacking.lean) · [Universal theorem and parity refinement](UniversalTriameterIndep.lean)

## Coefficient four is necessary even for cubic graphs

The 40-vertex counterexample extends to an infinite family. For each m≥0, use three arms with m pairs of diamonds on each arm, followed by the same five-vertex cap. Lean verifies connectedness, cubicity and the exact values:

| Invariant | Value |
|---|---:|
| Order | 24m+16 |
| Independence number | 9m+7 |
| Triameter | 36m+18 |

Each new two-diamond tile adds six to an arm's length and three to its independence contribution. The triameter is exactly 4α−10, so no coefficient smaller than four works with any fixed additive allowance, even restricted to connected cubic graphs. The rational-coefficient statement is checked in Lean.

[Arm construction](ParametricDiamondArms.lean) · [Cubic family and optimal coefficient](ParametricCubicTriameter.lean) · [Exact independence and order](ParametricCubicExact.lean) · [Exact triameter](ParametricCubicMetric.lean)

## Triangle-free refinement

For every finite connected triangle-free graph, **triameter ≤ 4α−2**. The four-vertex path attains equality.

An odd-perimeter triple can be treated with three floored tripod lengths A, B, C, so its distances are A+B+1, A+C+1 and B+C+1. In the only parity configuration where the universal bound could be tight, all three floored lengths are even. Choose one marker at each floored length from its endpoint. The markers are distinct, and two are nonadjacent by triangle-freeness. Those two can be added to the independent sets on the earlier even layers. This rules out the remaining equality case directly, including when one or more of the floored lengths is zero.

[Triangle-free theorem](TriangleFreeTriameterIndep.lean) · [Sharp four-vertex path](TriangleFreeTriameterSharp.lean)
