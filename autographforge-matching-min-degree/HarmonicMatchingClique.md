# A connected counterexample to the harmonic-index implication

[Normalized row 5105](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5105)
predicts that a graph cannot contain a four-clique if its matching
number is at most two thirds of its harmonic index.

Start with a four-clique. Link five new star centers to the same
clique vertex and attach eleven private leaves to each center.
The resulting graph has 64 vertices. A matching uses at most one
edge through each of the six marked centers and at most one more
edge in the remaining triangle. Two clique edges and five star
edges achieve this bound, so the matching number is 7.

The harmonic index is `1 + 6/11 + 1/2 + 110/13 = 3005/286`: the
four terms count, respectively, the three triangle edges, the
other clique edges, the five links, and the 55 leaf edges.
Thus `7 ≤ (2/3)(3005/286)` although the graph contains K₄.

[HarmonicMatchingClique.lean](HarmonicMatchingClique.lean) checks
the matching, connectivity, clique and exact rational index with
only the standard kernel axioms.
