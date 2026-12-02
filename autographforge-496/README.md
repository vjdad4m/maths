# Normalized row 496: total domination at a fixed degree budget

[Row 496](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L496) fails by an unbounded amount on isolate-free bipartite cographs. Take the disjoint union of $K_{2,2t}$ and $t$ copies of $K_2$. Each bipartite side of each component has to supply one vertex to any total dominating set, and choosing one per side suffices. Thus total domination is $2t+2$. Sub-total domination is exactly three: the two high-degree vertices supply $4t$ out of the required $4t+2$, and one more degree-two vertex finishes the budget. Two vertices alone cannot suffice.

The first counterexample in this family has ten vertices, with $\gamma_t=6$ and $2\operatorname{sub}\gamma_t-2=4$. More importantly, no function of sub-total domination alone bounds total domination on the stated disconnected class. The [connected variant](../autographforge-521) holds because a connected nontrivial bipartite cograph has a total dominating adjacent pair.

Both optima, the absence of isolated vertices, bipartiteness, and the cograph predicate are checked in `DisjointBipartiteBudget.lean`. Strict Lean 4.33.1 reports only standard axioms.
