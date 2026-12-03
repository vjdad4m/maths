# AutoGraphForge line 1825: a K₄-free cubic counterexample

The [pinned claim](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1825) bounds the vertex-cover number by four thirds of the matching number in K₄-free cubic graphs. K₄ itself is inadmissible. The following connected, K₄-free 28-vertex graph is admissible.

Take a hub and three disjoint nine-vertex branches. Each branch consists of three triangles. Four port-to-port edges connect those triangles, leaving one port free. Connect each free port to the hub. Lean checks connectivity, degree three and exclusion of K₄.

The nine disjoint triangles each require two cover vertices. A checked 18-vertex set covers every edge, including the edges to the hub. A matching has at most four edges inside each nine-vertex branch and at most one edge meeting the hub. Thus its size is at most 13, and the proposed upper bound is at most 52/3, strictly below the actual cover number 18.

[Graph and hypotheses](CubicCoverMatchingModel.lean) · [Exact vertex-cover number](CubicCoverMatchingVertexCover.lean) · [Matching bound and refutation](CubicCoverMatchingCounterexample.lean)

## The error grows without bound

For each t≥1, place t connector triangles along a spine of t+1 hubs, with one additional pendant hub at each triangle. Each connector triangle has one port to each adjacent spine hub and one to its pendant hub. Fill every remaining hub degree slot with a separate nine-vertex cap. This gives 2t+1 hubs and 3t+3 caps, on 32t+28 vertices. Lean proves the family connected, cubic and K₄-free.

The matching number is exactly 15t+13. A matching uses at most one edge per hub, one inside each connector triangle and four inside each cap. Equality is attained by matching each hub to a dedicated cap port, and using four local edges in every cap and one edge in each connector triangle.

For vertex cover, the disjoint triangles already cost 20t+18 vertices. A connector can save its third cover vertex only if one of its hub neighbors is in the cover. If s hubs are in the cover, at most 3s connector triangles can save that vertex. Counting included hubs and full connector triangles gives 3 times the cover number at least 61t+54. Together these inequalities give:

**3 · vertex cover − 4 · matching ≥ t+2.**

Thus no fixed additive constant repairs the proposed bound, even within connected K₄-free cubic graphs.

[Family graph](CubicHubTreeModel.lean) · [Cubicity](CubicHubTreeDegrees.lean) · [K₄-freeness](CubicHubTreeClique.lean) · [Exact matching](CubicHubMatchingExact.lean) · [Cover lower bound and unbounded gap](CubicHubTreeCover.lean)

## Both parameters are exact in the family

The vertex-cover number is exactly **20t+18+ceiling(t/2)**. For the lower bound, each covered spine hub can account for at most two connector triangles with an uncovered port, and a covered pendant hub can account for at most one. For the upper bound, select every odd-indexed spine hub. Omit the connector port attached to that selected endpoint, and use a fixed six-vertex cover in every cap that includes its attachment port.

The scaled difference is exactly 3·ceiling(t/2)+2. Along even parameters, the ratio of the cover number to the matching number tends to 41/30. Lean therefore rules out every smaller rational slope on this class with any fixed additive allowance. This is a lower bound on the best universal slope, not a proof that 41/30 is universally sufficient.

[Exact cover and affine obstruction](CubicHubCoverExact.lean)
