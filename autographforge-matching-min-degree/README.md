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

## Domination, Slater number, and PSD forcing

A maximum matching in any graph without isolated vertices has a choice of
one endpoint from each matched edge that dominates the graph. For a fixed
matched edge ab, choose a if every unmatched neighbor of b is also adjacent
to a. Otherwise one unmatched neighbor of b is not adjacent to a, which
precludes any unmatched neighbor of a by two-edge augmentation. In that case
choose b. Every unmatched vertex has a matched neighbor and is therefore
covered by this choice. Counting closed neighborhoods gives the Slater
bound `slater ≤ matching_number`.

This proves [row 5077](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5077)
for connected graphs of order at least two, and
[row 5078](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5078)
for trees of order at least two. The PSD forcing number of a tree is one;
on at least two vertices it has an edge and hence matching number at least
one, which proves [row 5076](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5076)
on that same domain. If the rows are read as including singletons, the
one-vertex graph is a counterexample to all three: its matching number is
zero and both Slater and PSD forcing numbers are one. Lean checks the domain
boundary and the singleton values on standard axioms.

## Spectral radius and parity

For a subcubic graph the adjacency spectrum lies in [-3,3]. If its
maximum matching has at least two edges this already gives
`spectral_radius ≤ matching_number + 1`. If it has just one edge and a
degree-three vertex c, all edges must touch c: otherwise an edge not
incident to c is disjoint from one of c's three incident edges. The
nonzero eigenvalues of this star with possible isolates satisfy
`λ² = degree(c)`, by the eigenvector equations. The remaining cases
have maximum degree at most two, or no edges. This proves [row 5071](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5071).

[Row 5085](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5085)
follows from the handshaking lemma: a cubic graph has even order.

For a connected two-colored graph the parity of the distance between two
vertices is exactly whether their colors differ. Thus the sum of the three
distances of any triple is even. This gives
[row 5086](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5086)
on the connected domain and
[row 5087](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5087)
for trees. The checked triameter is the maximum over distinct triples,
with value zero if none exists.

The unrestricted finite-distance version of row 5086 also holds.
In a disconnected bipartite graph, a triple not entirely in one component
contributes at most one nonzero distance. If that distance is at least two,
a neighbor on a walk between the two endpoints gives a distinct triple
whose score is at least twice as large. Consequently an odd triameter is
necessarily one. A triple attaining one contains an adjacent pair, which
forces matching number at least one, so triameter cannot be twice the
matching number plus one. `TriameterComponents.lean` checks the argument
with Mathlib's convention that distance across components is zero.

## Edge cover versus matching

For graphs with an edge cover, [rows 5054 and 5055](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5054-L5055)
follow by extending a maximum matching with at most one edge for each
unmatched vertex. In a claw-free graph each matched edge touches at most
one unmatched vertex: opposite-side attachments would augment, while two
same-side attachments either augment or produce a claw. Thus there are
at most as many unmatched vertices as matching edges.

For a d-regular graph, count edges between the unmatched vertices and each
matched edge. If only one endpoint has unmatched neighbors, there are at
most d attachments. If both endpoints do, they can only attach to the same
unmatched vertex, by augmentation; there are two attachments and d≥2.
Each unmatched vertex has d attachments in total, so there are at most as
many unmatched vertices as matched edges. The isolated-vertex case is
excluded by existence of an edge cover. Hence in either case the minimum
edge cover has size at most twice the maximum matching.

For the unrestricted reading of [row 5053](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5053),
six disjoint triangles give a claw-free counterexample. A matching uses
at most one edge per triangle, so its size is at most 6. An edge cover
uses at least two edges per triangle, so its size is at least 12.
Then `7m+5 ≤ 47 < 48 ≤ 4ρ`, exactly the row's strict premise.
`TriangleEdgeCoverGap.lean` checks the statements and existence of a
minimum edge cover. This witness does not have connectedness.

### The connected domain of row 5053

The implication **does hold** for connected graphs that have an edge cover.
The formal proof first removes the first two vertices of a longest path in
a connected claw-free graph. The remaining graph is connected: an edge to
a separated component at the second vertex would, by claw-freeness, allow
the first two vertices to be swapped and the path extended. Strong
induction now gives a matching of size at least ⌊n/2⌋. Extending a maximum
matching by one edge for its possible unmatched vertex gives an edge cover
of size at most `m+1`. This contradicts the strict premise `7m+5<4ρ`.
The connected theorem and the disjoint-triangle counterexample together
locate exactly the domain distinction, without relying on an external
near-perfect-matching theorem. Both are kernel-audited with standard axioms.
