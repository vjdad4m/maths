# Normalized rows 604 and 218: total domination and saturation

[Row 604](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L604) holds: the minimum size \(\mu^*\) of a maximal matching in a nontrivial tree satisfies \(\mu^*+1\le\gamma_t\). More generally any finite graph without isolates satisfies \(\mu^*+|V|\le |E|+\gamma_t\).

Given a total dominating set \(D\), there are at least \(|V|-|D|\) distinct edges crossing between \(D\) and its complement: choose one such edge for each vertex outside \(D\). The noncrossing edges dominate all graph edges because each vertex in \(D\) has a neighbor in \(D\). The proof constructs a maximal matching no larger than this edge-dominating set.

The elementary companion [row 218](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L218) holds on the defined domain, graphs without isolates: the endpoints of any maximal matching form a total dominating set, so \(\gamma_t\le2\mu^*\). Both results and the general auxiliary matching theorem pass strict Lean 4.33.1 with only the standard axioms.

## Ordinary domination and the cycle rank

[Rows 1085](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1085) and [1086](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1086) hold on every nontrivial tree, with no restriction on maximum degree: \(\mu^*\le\gamma\le i\). Root the tree and choose the parent edge of every selected vertex of a dominating set, choosing any incident edge for the root if selected. A rooted edge is hit if its child or parent is selected. Otherwise the child is dominated by a different neighbor, which is its own child; that selected vertex's parent edge hits it. The resulting edge-dominating set yields a maximal matching of no larger size.

For every connected nontrivial graph, more generally \(\mu^*+|V|\le |E|+1+\gamma\). The chosen spokes from unselected vertices to dominators form a forest, which extends to a spanning tree still dominated by the same set. Add the edges outside the spanning tree to the edge-dominating family.

## Diameter

[Row 918](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L918) holds on every connected graph: \(\operatorname{diam}\le3\mu^*\). On a geodesic, at most two positions belong to each matching edge. Every unmatched noninitial position has a matched predecessor, because the endpoints of a maximal matching cover every graph edge. Two unmatched positions cannot be charged to one edge: their predecessors would be consecutive on the geodesic. The \((3k+1)\)-vertex paths attain equality with saturation \(k\).
