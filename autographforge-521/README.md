# Normalized rows 513, 521 and 1143: distances in cographs

A shortest path of length at least three has four initial vertices inducing a $P_4$: any chord would shorten it. Therefore all finite distances in a cograph are at most two.

* [Row 513](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L513) follows on the connected domain where diameter is defined. A nontrivial connected graph has a two-clique, so a connected cograph has diameter at most its clique number without needing $K_4$-freeness.
* [Row 521](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L521) holds on the connected domain where triameter is defined. Triameter is at most six and at most three times the clique number. Equality at six holds precisely when an independent triple exists.
* [Row 1143](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1143) holds in connected nontrivial regular cographs. Roman weight two on a graph with diameter two would either require a universal vertex or have enough positive labels to exceed two. A universal vertex in a regular graph makes the graph complete, a contradiction. Hence Roman weight is at least three if the diameter is two, and at least two when it is one.
* The same metric argument shows that opposite colors in a connected bipartite cograph are always adjacent: a nonedge at distance two has endpoints of the same color. Any edge then supplies a total dominating pair, covering the connected version of [row 496](../autographforge-496).

All printed declarations of `CographDistances.lean` pass strict Lean 4.33.1 with only standard axioms.
