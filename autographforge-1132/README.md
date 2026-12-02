# Clique covers from outer-connected dominating sets in forests

[Normalized row 1132](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1132) asks whether the vertex clique-cover number of a subcubic tree is bounded by its outer-connected domination number. In Lean this holds for **all forests**, with no maximum-degree condition, whenever an outer-connected dominating set exists.

For any such set S, assign each vertex outside S a neighbor in S. The assignment is injective: two distinct outside vertices assigned to the same neighbor would give two different simple paths between them, one through their common neighbor and one entirely outside S. Pair the assigned vertices and leave unpaired vertices in S as singleton cliques. This produces a clique cover with at most |S| cliques.

`OuterTreeClique.lean` audits the injection and the minimum inequality to standard Lean axioms. It uses the repository’s `OuterCycle` definition of outer-connected domination and the [clique-cover minimum](../autographforge-1167).
