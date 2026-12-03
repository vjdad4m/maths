# Average distance versus maximum degree in connected cographs

[Normalized row 5116](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5116)
holds on the connected domain with at least two vertices: a cograph
with average shortest-path length `L` has maximum degree
`Δ ≥ 3L−2`.

A connected cograph has diameter at most two and splits into two
nonempty shores joined by all crossing edges. If their sizes are
`a,b`, the maximum degree is at least both sizes and the sum of
degrees is at least `2ab`. The bound on distances gives an upper
bound of `2(a+b)(a+b−1)−2ab` on the ordered distance sum. The
remaining inequality is
`(4−Δ)(a+b)(a+b−1) ≤ 6ab`.
For `Δ ≥ 4` it is immediate; for smaller degrees there are only the
positive pairs `a,b ≤ Δ ≤ 3` to check.

[CographAverageDegree.lean](CographAverageDegree.lean) checks both
the graph-theoretic and arithmetic steps with only the standard
kernel axioms.
