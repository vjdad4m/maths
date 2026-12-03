# Minimum degree and maximum matchings

For every finite simple graph on n vertices, a maximum matching of size m
satisfies `m ≥ min(δ, ⌊n/2⌋)`, where δ is the minimum degree.
If fewer than ⌊n/2⌋ edges are matched, choose two unmatched vertices.
Their neighbors are all matched. Any one matched edge contributes at most
two to the sum of their degrees: adjacency from the two unmatched vertices
to different endpoints would let us replace the edge by two edges.
Thus 2δ ≤ 2m. The proof checks the replacement matching and the degree
count explicitly.

When the graph is triangle-free, an edge's endpoint neighborhoods are
disjoint, which gives 2δ ≤ n; the edgeless case is immediate. Consequently
`m ≥ δ` for triangle-free and hence bipartite graphs. In a regular graph
`Δ = δ ≤ n−1`, so the general bound also gives `2m ≥ Δ`.

This proves normalized AutoGraphForge rows
[5057](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5057),
[5074](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5074), and
[5075](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5075).
The inequality in row 5057 is expressed without fractions as `2m < Δ`.

Build [MatchingTotal.lean](../autographforge-604/MatchingTotal.lean)
before the three modules in this directory, in the order
`MaximumMatchingAugment`, `MatchingDegreeBound`, `MatchingTriangleFree`.
The final theorems use only standard Lean axioms.

## The maximum-degree bound for claw-free graphs

[Row 5056](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5056)
also holds. Match maximally inside the neighbors of a vertex v. There are
at most two unmatched neighbors: any three would be independent and form
a claw with v. If there are one or two unmatched neighbors, add an edge
from v to one of them. The resulting matching always has at least half the
degree of v. `MatchingClawFree.lean` checks the argument and uses the
definition of claw-freeness in `ClawFreeTreePath.lean`.
