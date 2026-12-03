# Degree parity, coloring, and a tree forcing counterexample

[Rows 5131–5132](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5131-L5132)
force odd maximum degree, impossible when all degrees are even.
[Rows 5139–5140](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5139-L5140)
force even maximum degree, impossible in a nonempty cubic graph.

The hypothesis `3Δ=4χ` makes Δ divisible by four. In a nonempty
graph with χ≤2, it is impossible; in a nonempty graph with Δ≤3 it
is likewise impossible. This proves [5134–5137](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5134-L5137).
The same arithmetic implies [5138](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5138)
for any positive domination number, as holds on a nonempty graph.
The empty graph has zero values and must not be included in the
bipartite/subcubic exclusions.

[Row 5133](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5133)
would require the Laplacian eigenvalue nine halves in a cubic graph.
In fact no graph has that eigenvalue: the Laplacian is an integer
matrix, its characteristic polynomial is monic, and every rational
root of a monic integer polynomial is an integer. The separate
`CubicRationalLaplacian.lean` checks the conclusion for any Laplacian
eigenvalue, not just the largest one.

[Row 5145](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5145)
is false: the 22-vertex tree already used for row 5109 has maximum
degree three and every zero-forcing set has size at least six.
