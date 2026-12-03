# AutoGraphForge 1815: independence versus minimum maximal matching

**Proved.** Every nonempty cubic planar graph satisfies **α ≤ 2s − 2**, where α is the independence number and s is the least size of an inclusion-maximal matching. Connectivity is not required. In fact the Lean theorem is stated for every maximal matching individually.

Let n be the order and m the size of any maximal matching. Its n−2m unmatched vertices are independent. Their 3(n−2m) incident edges all go to matched vertices, each of which can accommodate at most two such edges. Thus 3n ≤ 10m. Regularity also gives α ≤ n/2; equality forces a bipartition into two independent halves. The order is even and at least four.

Only two triples (m,n,α) can violate the claimed inequality: (2,6,3) and (3,10,5). Both are nonplanar:

- With six vertices, cubicity and the bipartition give K₃,₃ directly.
- With ten vertices, each side has two unmatched and three matched vertices. Each unmatched vertex is adjacent to all three matched vertices on the opposite side. Let a,b be the two unmatched vertices on the left and u one unmatched vertex on the right. Take the three matched right vertices as the other side of K₃,₃. The six a/b routes are edges, and each of u's three routes follows its edge to a matched left vertex and then the corresponding matching edge. This gives a K₃,₃ subdivision.

[Incidence counting](CubicMatchingIndependence.lean) · [Ten-vertex obstruction](CubicMatchingObstruction.lean) · [Exact normalized-row theorem](Normalized1815.lean) · [Sources](sources.md)

The Lean planarity predicate is the repository's independent-edge polygonal drawing condition. The obstruction applies, in particular, to an ordinary polygonal planar drawing. The proof audits use only propext, Classical.choice and Quot.sound.
