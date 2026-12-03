# AutoGraphForge 1782–1784: three claw-free regular bounds

**All three refuted.** The same connected claw-free cubic graph that [refutes row 1746](../autographforge-1746/README.md) also refutes these bounds. It has 22 vertices, independence number 8, Slater number 6, exact mean distance 175/33 and exact triameter 27. A six-vertex dominating set gives a double Roman labeling of weight 18; its optimum need not be computed for the refutation.

| Normalized row | Proposed upper bound | Actual value |
| --- | --- | --- |
| 1782 | 13/16 times the Slater number plus 3/16 = 81/16 | Mean distance 175/33 |
| 1783 | 7/13 times the independence number plus 6/13 = 62/13 | Mean distance 175/33 |
| 1784 | 3/2 times the double Roman domination number minus 3/2 ≤ 51/2 | Triameter 27 |

Lean certifies the full shortest-path matrix. The diagonal is zero, each row changes by at most one across each edge, and from each nonzero entry an edge leads to an entry one smaller. Together these show every reported distance is both a lower bound on path lengths and the length of an actual path. Summing the matrix and maximizing three-distance sums gives the two exact invariants.

[Mean-distance proof](DiamondMeanDistance.lean) · [Triameter and double Roman proof](DiamondDoubleRoman.lean) · [Sources](sources.md)
