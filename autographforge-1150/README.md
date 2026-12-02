# Three-point distances in bipartite chordal graphs

[Normalized catalogue row 1150](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1150) is proved under the catalogue's singleton convention. More generally, in any finite forest and for any number of colors at least three, every sum of the three pairwise distances is at most twice the minimum singleton rainbow-domination weight. For disconnected forests the formal distance is Mathlib's `dist`, assigning zero between different components. In particular the statement holds for connected graphs without conventions about infinite distances.

A shortest path between the first two vertices, together with a shortest arm from the third vertex to the path, spans a subtree. Its order minus one is at least half the sum of the three distances. Apart from the attachment vertex, every uncolored vertex of this subtree has at most two neighbors inside it, so it has at least one colored neighbor outside it. Each outside neighbor can serve only one inside vertex, since two links would form a cycle. The inside colored vertices pay for themselves, and the number of colored vertices is at least the subtree order minus one.

The bound is sharp already on the claw: the three leaves have total pairwise distance six and singleton three-rainbow weight three. `ThreeSpan.lean`, `TreeRainbowTriameter.lean` and `RainbowTriameterSharp.lean` use only standard Lean axioms. The proof uses the earlier `ForestDegree` and `RainbowPSD` modules.

## The singleton convention matters

`RainbowSetCounterexample.lean` gives a nine-vertex path with set-valued rainbow weight seven, while the summed distance of vertices 0, 4 and 8 is at least sixteen. Thus the coefficient two is false for the ordinary set-valued convention. The normalized catalogue's singleton version is unaffected.

### Sharp factor for the set-valued convention

The optimal universal coefficient for set-valued three-rainbow domination of forests is **8/3**. `SetRainbowTriameter.upper` proves that three times the three-point distance sum is at most eight times the labeling weight. It combines two counts: every uncolored span vertex except the branch point needs three color occurrences, and each such vertex also needs either an outside color or a multicolored inside neighbor. Ordinary vertices of the span can supply at most two other span vertices, whereas outside vertices can supply at most one. The branch-point allowance cancels with the excluded vertex in the span order.

`SetRainbowSharpness.no_smaller_constant` rules out every smaller nonnegative rational coefficient. A path of order $4m+1$ has a valid periodic labeling of weight $3m+1$ and a three-point distance sum of at least $8m$. Both proofs pass strict Lean with standard axioms only.

### Complete set-valued classification

`ForestRainbowOptimum.triameter_upper` and `ForestRainbowOptimum.triameter_sharp` express the result directly using the minimum set-valued labeling weight and the maximum distance sum over distinct triples. The optimal universal factors are:

| Number of colors | Smallest universal factor |
| --- | ---: |
| 1 | 6 |
| 2 | 4 |
| 3 | 8/3 |
| 4 or more | 2 |

The one- and two-color estimates follow by counting weight supplied to uncolored span vertices. For at least four colors, discount the first color of each inside vertex; every charged uncolored vertex still receives at least two units of remaining weight, and the same degree accounting yields factor two. In each regime a checked family of paths rules out every smaller coefficient, with labels every third vertex, alternating labels every second vertex, the period-four set-valued construction, or a singleton at every vertex, respectively. All four factors are checked in Lean with standard axioms only.
