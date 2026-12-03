# Minimum degree, radius, and Slater number for maximal matchings

In a triangle-free graph, every inclusion-maximal matching has size at
least the minimum degree ([5193–5194](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5193-L5194)).
An unmatched vertex can send at most one edge to each matched pair.
If the matching is perfect, the two neighborhoods at an edge are
disjoint, so the minimum degree is at most half the order. The
bipartite case follows. Also [5195](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5195)
holds for nontrivial trees, whose PSD forcing number is one.

[5197](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5197)
is false. Form a ring of six diamonds (copies of K₄ with one edge
removed). Join the right degree-two port of each diamond to the left
port of the next. The result is a connected cubic graph on 24 vertices.
Project it to an 18-cycle by identifying the two central vertices of
each diamond. Edges move by at most one cycle step, so every vertex
is distance at least nine from some vertex; one port reaches all
vertices within nine. An explicit eight-edge maximal matching meets
the lower bound from the edge budget. Thus the radius is exactly nine
and the smallest maximal matching has eight edges.

If minimum degree is at least two, the Slater number is no larger
than any maximal matching. Select the higher-degree endpoint of each
matching edge. Every unmatched vertex has at least two edges into the
matched set. For each matching edge, the number of these edges incident
to it plus two is at most twice the selected endpoint's degree.
Consequently the selected degrees sum to at least the order minus
the matching size. This gives [5199](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5199)
for isolate-free Eulerian graphs.

Under the same degree bound, removing any one matching endpoint still
leaves a dominating set: its mate dominates it, and every unmatched
vertex originally had at least two matched neighbors. Thus
`γ+1≤2|M|` on nonempty graphs, which proves
[5214](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5214)
for isolate-free Eulerian graphs.

[5202](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5202)
also holds for nonempty regular graphs. With positive degree d, an
annihilation set of size 2|M| would use 2d|M| degree units from an edge
budget of at most (2d−1)|M|, a contradiction. In degree zero,
the matching is empty but the annihilation number is the full order.
