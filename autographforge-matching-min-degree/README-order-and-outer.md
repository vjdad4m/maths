# Order, restrained domination, and connected complements

This group resolves fifteen entries of the pinned [AutoGraphForge catalogue](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5312).

| Entries | Lean-checked result |
| --- | --- |
| 5312–5313 | A four-clique with nine leaves at one vertex is connected, has order 13, and has restrained domination number 10. |
| 5314 | A 24-vertex graph with a (K_{3,3}) core has singleton-label two-rainbow domination number at least 18. |
| 5315, 5318 | A connected cubic family of order (24m+16) has triameter (36m+18), for every (m > 0). |
| 5317 | In a connected graph with all degrees even, three times triameter is strictly less than four times order for all positive orders. |
| 5321–5322 | If the independence number is at least order minus two, the graph is (K_4)-free and has an explicit straight-line planar drawing. |
| 5324 | A four-clique allows omitting three vertices from a restrained dominating set, so restrained domination at least order minus two forces (K_4)-freeness. |
| 5339–5340 | The 24-vertex core example has restrained domination 18 and an outer-connected dominating set of size 18. |
| 5343 | A 15-vertex tree built from five cherries has outer-connected domination at most 10 and power domination at least 5. |
| 5345–5347 | Every outer-connected dominating set in a claw-free or subcubic graph has size at least half the independence number. |

The nonplanar witnesses exclude even straight-line drawings that only require independent edges to be disjoint; the obstruction is an induced (K_{3,3}) on the core. The two-rainbow parameter uses the catalogue's singleton labels. For 5345–5347 the minimum outer-connected domination number is used only when such a set exists. The subcubic estimate uses connectivity: each vertex outside the dominating set has at most two neighbors outside, so covering the edges of that connected graph with the vertices outside a maximum independent set bounds how much of the independent set lies there.

The modules end with axiom checks. Use the same Mathlib snapshot as the other proofs in this directory.

## Seven further entries

- **5328, 5329:** With singleton two-rainbow domination at least order minus one, the graph is chordal and (K_4)-free. On a forbidden induced cycle and on a four-clique, two vertices can both be left blank by assigning one color to a shared neighbor and the other to their remaining chosen neighbors.
- **5333:** An induced four-vertex path permits three consecutive zero forces when all vertices outside the path and one endpoint start colored. Thus zero forcing at least order minus two implies the graph is a cograph.
- **5334:** A tree has one fewer edge than vertex.
- **5335:** In a tree every vertex of a dominating set has at most one neighbor in its connected complement. Choosing a dominating neighbor for each vertex in the complement gives an injection and proves that the set has size at least half the order.
- **5352, 5353:** A dominating set of size (d) in a graph of maximum degree three has order at most (4d). Handshaking then bounds the size by (6d), including the cubic case.

The identifiers are line numbers in the pinned normalized catalogue. The wrappers for compound rows assert the required conjunctions or refute one of their conjuncts.
