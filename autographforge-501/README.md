# Normalized row 501: radius and Slater number of triangle chains

[Row 501](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L501) fails by an unbounded amount. Replace each edge of a spine with $k$ edges by a triangle, keeping the original edge and adding a private third vertex. This is a connected chordal graph with $2k+1$ vertices and even degrees, so it is Eulerian.

The radius is exactly $\lceil k/2\rceil$. Each edge changes the projected spine index by at most one, so one of the two ends is that far from every center. A middle spine vertex attains the upper bound by approaching each apex from the nearer endpoint. The exact Slater number for $k\ge2$ is $\lceil(2k+1)/5\rceil$: degree-plus-one contributions are at most five, and there are enough internal degree-four spine vertices to attain the bound. Taking $k=10m+7$ gives radius $5m+4$ and Slater number $4m+3$, so the 15-vertex member already refutes the row.

`TriangleChain.lean` checks the exact formulas and connectedness, every even degree, and exclusion of every induced cycle of length at least four. The only dependencies of the final theorem are the standard Lean axioms.
