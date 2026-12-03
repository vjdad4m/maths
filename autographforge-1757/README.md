# AutoGraphForge 1757: regular triameter versus independence

**Refuted even for connected cubic graphs.** The graph here has 40 vertices, independence number exactly 16, and triameter exactly 54. In particular 54 > 3·16.

Connect one central vertex to three identical arms. Each arm is a chain of two diamonds (copies of K₄ with one edge removed), capped by a K₄ in which one edge is subdivided. The connection ports have degree two before joining, so all vertices have degree three after the bridges are added.

In each arm, the two outward triangles and the bridge between the diamonds partition the eight diamond vertices into three cliques. The cap partitions into a triangle and an edge. Those fifteen cliques and the central singleton give an independence upper bound of sixteen; Lean verifies an independent set of that size.

Every vertex is within nine edges of the center. The chosen endpoint in each arm is exactly nine edges away, and every edge changes each signed arm-height label by at most one. The three chosen endpoints are pairwise distance eighteen. Thus the ordinary distinct-triple triameter is exactly 54.

[Graph, regularity, connectivity and independence](DiamondArmWitness.lean) · [Triameter certificate](DiamondArmTriameter.lean) · [Source](sources.md)
