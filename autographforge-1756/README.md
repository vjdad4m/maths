# AutoGraphForge 1756: triameter of regular bipartite graphs

**Proved.** For a nontrivial connected regular bipartite graph, its triameter is at most its order n, hence at most twice its vertex clique-cover number. The numerical triameter assumes connectedness.

1. Every intermediate distance layer, before the distance to some farther vertex, contains at least two vertices. Otherwise all cut edges from the earlier layers would end at the unique vertex in that layer. Degree balance between the earlier layers' two color classes makes the nonzero number of cut edges a multiple of the common degree. The layer vertex has a neighbor on the far side too, so fewer than the common degree can cross the cut.
2. A triple has an even sum D of pairwise distances by bipartite parity. Express the three pair distances as sums of three nonnegative integer arm lengths. Keep one arm as a radius and decrease the other two by one; if an arm is zero, keep that one. The three balls are disjoint. The layer bound makes their total size at least D−1.
3. Positive regularity means the bipartition has equal sides. Since n and D are both even, D−1≤n implies D≤n. Every clique has at most two vertices, so a cover by s cliques has n≤2s.

[Cut and order parity](BipartiteRegularCuts.lean) · [Layers and balls](BipartiteRegularLayers.lean) · [Triple packing and normalized theorem](BipartiteTriameter.lean) · [Sources](sources.md)
