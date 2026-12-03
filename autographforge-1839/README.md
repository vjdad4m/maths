# AutoGraphForge 1839: splitting versus average degree in Eulerian cographs

**Refuted.** Join a two-vertex clique to the disjoint union of K₈,₈ and seven isolated vertices. The resulting connected Eulerian cograph has 25 vertices, exact well-splitting number 10 and average degree 222/25, which is less than 10.

For any positive even m, the same construction with Kₘ,ₘ and m−1 isolated vertices has 3m+1 vertices. Both clique vertices have degree 3m, the 2m bipartite vertices have degree m+2, and the remaining vertices have degree two. Its exact average degree is (2m²+12m−2)/(3m+1).

The splitting number is exactly m+2. Deleting the two clique vertices and one bipartition class leaves an independent graph. For the lower bound, keeping at least 2m vertices forces a component containing all retained vertices except, possibly, the original m−1 isolated vertices. If a clique vertex remains, it connects everything. Otherwise each bipartition class still has a retained vertex, since a single class and the islands have only 2m−1 vertices altogether. The large component is therefore strictly bigger than half the retained graph rounded up.

The ratio of the splitting number to average degree tends to 3/2. Lean verifies that no smaller rational coefficient works, even with an arbitrary fixed additive allowance.

[Graph, degrees and cograph certificate](CographSplitJoin.lean) · [Exact splitting and no smaller affine slope](CographSplitExact.lean) · [Sources](sources.md)

## Exact threshold in the family

For any positive m, the splitting number exceeds the average degree exactly when m≥5: after multiplying by the positive graph order, the difference is (m−1)(m−4). The first Eulerian member in the family that refutes the bound is therefore m=6, with 19 vertices, splitting number 8 and average degree 142/19.
