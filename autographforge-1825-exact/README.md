# AutoGraphForge line 1825: a K₄-free cubic counterexample

The [pinned claim](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1825) bounds the vertex-cover number by four thirds of the matching number in K₄-free cubic graphs. K₄ itself is inadmissible. The following connected, K₄-free 28-vertex graph is admissible.

Take a hub and three disjoint nine-vertex branches. Each branch consists of three triangles. Four port-to-port edges connect those triangles, leaving one port free. Connect each free port to the hub. Lean checks connectivity, degree three and exclusion of K₄.

The nine disjoint triangles each require two cover vertices. A checked 18-vertex set covers every edge, including the edges to the hub. A matching has at most four edges inside each nine-vertex branch and at most one edge meeting the hub. Thus its size is at most 13, and the proposed upper bound is at most 52/3, strictly below the actual cover number 18.

[Graph and hypotheses](CubicCoverMatchingModel.lean) · [Exact vertex-cover number](CubicCoverMatchingVertexCover.lean) · [Matching bound and refutation](CubicCoverMatchingCounterexample.lean)
