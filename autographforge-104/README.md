# AutoGraphForge normalized rows 24 and 104: sub-total domination

Both catalogue statements are proved on the exact domain of [GraphCalc’s sub-total degree threshold](https://github.com/RandyRDavila/GraphCalc/blob/ce66ac7390d945885e33f372e29c896fa32e9bc4/src/graphcalc/graphs/invariants/degree.py). If the full degree sum is below the order, this function returns no value, so there is no numeric inequality to check there.

- [Row 24](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L24): the sub-total domination number is at least 2, since a single vertex has degree less than the graph’s order.
- [Row 104](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L104): the sub-total domination number is at most twice the Slater number, and at least the Slater number. From a Slater witness of size s, add s positive-degree vertices outside it if possible, otherwise add all remaining positive-degree vertices. In the first case these pay the missing s units of degree sum; in the second the total degree sum is sufficient by domain. The factor 2 is sharp on K₂.

The literal inequalities and sharpness witness pass strict Lean 4.33.1 with only the standard axioms.

## Roman domination

[Normalized row 101](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L101) is proved on the same defined domain: sub-total domination ≤ Roman domination. The degree sum of the 2-labeled vertices already pays for every 0-labeled vertex, since each has some neighbor labeled 2. At most the number of 1- and 2-labeled vertices remains as a degree deficit, and that deficit can be filled with at most that many extra vertices. The resulting sub-total witness has cardinality at most the Roman weight.
