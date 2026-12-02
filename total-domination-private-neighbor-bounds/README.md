# Exact minimum missing edges for a minimal total dominating set

Let S be an inclusion-minimal total dominating set of cardinality k in a finite simple graph, and let ē be the number of missing edges. Every member x of S has a private neighbor pₓ adjacent to exactly x among the vertices of S. The pₓ are distinct.

The Lean proof counts distinct *oriented* missing edges to show `2ē ≥ k(k − 2) + sk`, where s is the number of chosen private neighbors outside S. If s ≤ 1, every vertex of the induced graph on S has degree one, so k is even. In particular, odd k forces `2ē ≥ k²`.

At ē ≤ 4 every minimal total dominating set has size 2, except possibly one of size 4 with exactly four missing edges and all private neighbors inside the set. This captures the small-budget step behind [Graffiti.pc 317](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=186), while the cardinality bounds hold for arbitrary finite order. It is not a claim of a new resolution of #317; see also the [existing structural paper](https://www.researchgate.net/publication/411012117_Three_Well-Total-Domination_Conjectures_from_the_Written_on_the_Wall_II_List_Structural_resolutions_of_Conjectures_315_317_and_322).

Lean 4.33.1 with warnings as errors; the four exported results use only `propext`, `Classical.choice`, and `Quot.sound`.

## Refined bound

Count also the reverse oriented missing edges from a vertex of S that is not itself a selected private neighbor to an inside private neighbor. There are at least `s(k − s − 1)` of this additional, disjoint class. For odd k ≥ 3 this yields the stronger Lean bound `2ē ≥ k² + 2k − 5`.

The refined odd bound is **sharp at every odd k ≥ 3**, even for connected graphs. Use a matching and a three-vertex path as the designated set S. Give the two ends of the path one outside private neighbor each, join those two witnesses by an edge, and use one universal vertex to make the graph connected. The construction and the exact missing-edge count are both Lean checked.

For even k ≥ 2, the exact minimum is `k(k − 2)/2`, attained by taking S to induce a disjoint matching and adjoining one universal vertex. The unified Lean theorems `doubledMinimum_lower` and `doubledMinimum_attained` give the exact extremum for every k ≥ 2, attained by connected graphs in both parities.
