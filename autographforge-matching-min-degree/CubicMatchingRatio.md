# The sharp matching-to-size bound for cubic graphs

[Normalized row 5106](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5106)
holds for nonempty graphs. In fact, a finite cubic graph with
`n` vertices, `e` edges and maximum matching size `m` satisfies
`16m ≥ 7n` or equivalently `24m ≥ 7e`. Since `7/24 > 2/7`,
a nonempty cubic graph cannot satisfy the row's antecedent.

For a connected cubic component, the checked odd-component bound
gives `m ≥ n/2 − floor((n+2)/18)`. Below 16 vertices this gives
a perfect matching; at 16 or more it implies `16m ≥ 7n`.
Matching packings add over connected components, so the bound
holds without a connectedness assumption.

The constant is sharp. Subdivide one edge in each of three disjoint
four-cliques and join their three new vertices to a single new
vertex. This connected cubic graph has 16 vertices and 24 edges.
Every matching uses at most one edge at the central vertex and two
in each five-vertex lobe; the lower bound then forces size 7.

[CubicMatchingRatio.lean](CubicMatchingRatio.lean) and
[CubicMatchingRatioSharp.lean](CubicMatchingRatioSharp.lean)
verify the bound and the sharp example with only the standard
kernel axioms.
