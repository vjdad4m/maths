# A connected counterexample to two Laplacian catalogue rows

Start with a cycle of 40 vertices and attach four private leaves to every cycle vertex. The resulting 200-vertex graph is connected, and a cycle vertex with four private leaves already has degree greater than three. All degrees are at most six, so the largest Laplacian root is at most 12.

The 160 leaves form an independent set. Also, within each group of four leaves, assign arbitrary values to three leaves and give the fourth the negative of their sum, with zero at all cycle vertices. Every such vector is in the adjacency kernel. The groups are independent, yielding a 120-dimensional subspace. The real symmetric adjacency matrix therefore has zero as a characteristic root of multiplicity at least 120.

Thus the same connected graph refutes the normalized catalogue's physical [row 5032](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5032) and [row 5034](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5034): their right-hand sides are at least 16 and 235/19, respectively, both above 12, but the graph is not subcubic.

[The two Lean theorems](AutoGraphForge5032.lean) check this with only standard kernel axioms. The nullity proof constructs an injective linear map from the 120 independent coordinates into the zero eigenspace; it does not use a numerical eigensolver.
