# Order, restrained domination, and connected complements

This group resolves fifteen entries of the pinned [AutoGraphForge catalogue](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5312).

| Entries | Lean-checked result |
| --- | --- |
| 5312–5313 | A four-clique with nine leaves at one vertex is connected, has order 13, and has restrained domination number 10. |
| 5314 | A 24-vertex graph with a (K_{3,3}) core has singleton-label two-rainbow domination number at least 18. |
| 5315, 5318 | A connected cubic family of order (24m+16) has triameter (36m+18), for every (m > 0). |
| 5317 | In a connected graph with all degrees even, three times triameter is strictly less than four times order for all positive orders. |
| 5322–5323 | If the independence number is at least order minus two, the graph is (K_4)-free and has an explicit straight-line planar drawing. |
| 5324 | A four-clique allows omitting three vertices from a restrained dominating set, so restrained domination at least order minus two forces (K_4)-freeness. |
| 5333–5334 | The 24-vertex core example has restrained domination 18 and an outer-connected dominating set of size 18. |
| 5337 | A 15-vertex tree built from five cherries has outer-connected domination at most 10 and power domination at least 5. |
| 5339–5341 | Every outer-connected dominating set in a claw-free or subcubic graph has size at least half the independence number. |

The nonplanar witnesses exclude even straight-line drawings that only require independent edges to be disjoint; the obstruction is an induced (K_{3,3}) on the core. The two-rainbow parameter uses the catalogue's singleton labels. For 5339–5341 the minimum outer-connected domination number is used only when such a set exists. The subcubic estimate uses connectivity: each vertex outside the dominating set has at most two neighbors outside, so covering the edges of that connected graph with the vertices outside a maximum independent set bounds how much of the independent set lies there.

The modules end with axiom checks. Use the same Mathlib snapshot as the other proofs in this directory.
