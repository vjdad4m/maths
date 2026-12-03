# AutoGraphForge 1778: vertex cover versus the harmonic index

**Refuted.** Joining two adjacent universal vertices to twelve disjoint edges gives a connected 26-vertex graph with vertex-cover number **14** and harmonic index **1307/175**. The proposed upper bound is 2439/175, which is strictly smaller than 14.

A second graph from the same family, using fourteen disjoint edges, refutes row 1811. Its exact cover is 16, while its harmonic index is 1427/174 and (35/18)H is strictly below 16.

In general, join a clique of size k to m disjoint edges. For m≥1 the vertex-cover number is k+m: either take the whole clique and one endpoint per edge, or omit a clique vertex and then take all its neighbors. The clique degree is D=k−1+2m and each other degree is d=k+1. The harmonic index is exactly k(k−1)/(2D) + 4km/(D+d) + m/d.

For any fixed nonnegative coefficients A and K, Lean constructs parameters for which the cover number exceeds A times the harmonic index plus K. The reason is that choosing k large reduces the harmonic contribution per disjoint edge, after which increasing m overwhelms all terms depending only on k. Thus no fixed affine estimate rescues the claim on connected graphs.

[Graph and exact cover](MatchingJoin.lean) · [Exact harmonic index and unbounded affine separation](MatchingJoinHarmonic.lean) · [Sources](sources.md)
