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

## Vertex covers in bipartite graphs, and independent sets in regular graphs

A maximum matching and a minimum vertex cover have the same size in a
bipartite graph. Here is the Hall proof checked by `KonigCatalogue.lean`.
Let A be the left side and m the maximum matching size. If m≥|A|, A is
already a cover of size at most m. Otherwise add |A|−m−1 dummy targets
adjacent to all left vertices. Hall cannot match all of A to the augmented
targets: at most that many vertices can use dummies, so the real edges
would give a larger matching. A deficient subset S therefore yields the
vertex cover (A∖S)∪N(S) of size at most m. The reverse bound follows
because a cover must hit each of the disjoint matching edges.

This gives rows [5081–5082](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5081-L5082).
For [row 5052](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5052),
a nontrivial tree has m≥1 and vertex-cover number m, so the advertised
strict inequality cannot hold. The one-vertex tree is the exception,
with both numbers zero.

In a positive-degree regular graph any independent set satisfies Hall's
condition: each of its subsets sends d edges per vertex to its neighborhood
and each neighbor receives at most d of them. A matching therefore
saturates the independent set. This proves [row 5073](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5073)
and [row 5095](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5095)
when the independent set is nonempty. For degree zero the matching number
is zero, so it cannot be half a positive independent-set size.

The PSD forcing number of a tree is one, making the equality of
[row 5089](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5089)
impossible (it would require m=11/3). Likewise the minimum degree of a
nontrivial tree is one, which makes the matching number in
[row 5091](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5091)
equal to 7/2. For the one-vertex tree both the minimum degree and matching
number are zero, so it cannot satisfy that equality either.

Positive-degree regular graphs satisfy `n ≤ 3m` by the unmatched
attachment count above. This also handles three equality rows:

* [5090](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5090):
  a regular graph cannot have `|E|=3m+1`. Degrees 1 and 2 give
  `|E|≤n≤3m`; degree 3 gives divisibility by 3. Degree at least 4
  would force `n≤2` from `2m≤n`, contradicting the degree. Degree
  zero is immediate.
* [5093](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5093):
  in a positive-degree regular graph the annihilation number is at most
  ⌊n/2⌋, so it cannot be `2m` when `n≤3m` and the graph is nonempty.
  In degree zero the annihilation number is n and m is zero.
* [5096](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5096):
  the independent domination number cannot be `3m/2` in a nonempty
  regular graph. A nonempty independent set of that size contradicts
  the matching bound for independent sets, with degree zero handled
  separately.

[Row 5094](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5094)
holds even if Eulerian is weakened to all vertices having even degree
(on a nonempty graph). If a maximum clique has size 2m, every clique vertex
has odd internal degree and therefore an outside neighbor. Two distinct
outside vertices attached to distinct clique vertices would permit a
matching of size m+1, by pairing the remaining clique vertices. Thus all
clique vertices must share a single outside neighbor, contradicting
maximality of clique size. Lean checks the even-clique pairing by induction.

## The cubic residue thresholds 5063 and 5068

[Row 5063](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5063)
is false even among connected triangle-free cubic graphs. For every integer
a≥2, the checked sharp-edge-cover construction has order 24a, matching
number exactly 11a and Havel–Hakimi residue exactly 6a. Thus 11a<12a−1.
The smallest graph in this family has order 48, with matching number 22
and residue 12.

[Row 5068](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5068)
does hold for all cubic graphs, including disconnected ones: (2m≥3r).
For a connected cubic component, a single-edge odd shore has at least five
vertices. Degree and component counting bound the Tutte deficiency by
`(n+2)/9`; the padding argument gives
`m ≥ n/2 − floor((n+2)/18)`. Evaluating that bound on even orders at least
four yields (2m≥3⌈n/4⌉). For disconnected graphs, form the disjoint union
of the component matchings and use subadditivity of the ceiling. The
cubic Havel–Hakimi replay gives (r=⌈n/4⌉), completing the proof.
