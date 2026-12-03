# The cograph boundary for matching and diameter

[Normalized row 5097](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5097)
holds whenever the graph has an edge. More precisely, for a cograph
the equality `3m = 4 diam`, with Mathlib's natural-valued diameter,
holds if and only if the graph is edgeless.

An edge forces the maximum matching size `m` to be positive. The
equality then forces positive diameter and hence connectedness in this
convention. A connected cograph has diameter at most two: the first
four vertices of a shortest path of length at least three would induce
a four-vertex path. Neither diameter one nor diameter two can give
`3m = 4 diam`. An edgeless graph has matching size and natural-valued
diameter both zero. Its disconnected extended diameter is not zero.

[CographDiameterMatching.lean](CographDiameterMatching.lean) checks
the equivalence and the edge-present implication using only the
standard kernel axioms.
