# AutoGraphForge 1782–1784: three claw-free regular bounds

**All three refuted.** The same connected claw-free cubic graph that [refutes row 1746](../autographforge-1746/README.md) also refutes these bounds. It has 22 vertices, independence number 8, Slater number 6, exact mean distance 175/33 and exact triameter 27. A six-vertex dominating set gives a double Roman labeling of weight 18; its optimum need not be computed for the refutation.

| Normalized row | Proposed upper bound | Actual value |
| --- | --- | --- |
| 1782 | 13/16 times the Slater number plus 3/16 = 81/16 | Mean distance 175/33 |
| 1783 | 7/13 times the independence number plus 6/13 = 62/13 | Mean distance 175/33 |
| 1784 | 3/2 times the double Roman domination number minus 3/2 ≤ 51/2 | Triameter 27 |

Lean certifies the full shortest-path matrix. The diagonal is zero, each row changes by at most one across each edge, and from each nonzero entry an edge leads to an entry one smaller. Together these show every reported distance is both a lower bound on path lengths and the length of an actual path. Summing the matrix and maximizing three-distance sums gives the two exact invariants.

[Mean-distance proof](DiamondMeanDistance.lean) · [Triameter and double Roman proof](DiamondDoubleRoman.lean) · [Sources](sources.md)

## Row 1805

The same graph also refutes [normalized row 1805](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1805). A checked two-color labeling assigns one color to each of ten vertices, with every uncolored vertex seeing both colors. The proposed triameter bound is therefore at most (17/6)·10−5/3 = 80/3, below 27. The witness also works if a vertex may carry both colors, since it does not need that option.

[Lean proof](DiamondRainbow.lean)
