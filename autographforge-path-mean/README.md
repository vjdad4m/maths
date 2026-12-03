# Seven pinned catalogue claims for claw-free trees

A nontrivial claw-free tree is a path. The following exact invariants, including their transfer to any isomorphic graph, are checked in Lean.

| Invariant on a path with n vertices | Exact value |
| --- | --- |
| Average shortest-path length | (n+1)/3, for n≥2 |
| Diameter | n−1, for n≥2 |
| Distinct-triple triameter | 2(n−1), for n≥3 |
| Independence number | floor((n+1)/2) |
| Three-rainbow domination, single-color convention | n |
| Outer-connected domination | n−2, for n≥4 |
| Roman domination | ceiling(2n/3) |
| Minimum size of a maximal matching | floor((n+1)/3), for n≥2 |

These formulas and the checked small-order arguments settle seven normalized statements:

- [1613–1615](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1613-L1615): average distance from diameter, three-rainbow domination and order.
- [1626](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1626): half the triameter plus one is at most three-rainbow domination.
- [1848](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1848): three times average distance minus three is at most outer-connected domination.
- [1902](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1902): four times independence minus four is at most triameter.
- [2087](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L2087): outer-connected domination is at most three times the minimum size of a maximal matching minus one.

The three-rainbow statements use [GraphCalc's single-color convention](https://graphcalc.readthedocs.io/en/stable/api/graphs/invariants/domination.html#graphcalc.graphs.invariants.domination.three_rainbow_domination_number), not the set-valued variant that allows several colors per vertex. An uncolored vertex would need three distinct neighbors, so every vertex of a path must be colored.

[Distance sum](ExactPathMean.lean) · [Diameter and outer lower bound](ExactPathDiameterOuter.lean) · [Exact outer domination and matching comparison](ExactPathOuterMaximal.lean) · [Rainbow convention](PathSingleRainbow.lean) · [Triameter and independence](PathTriameterExact.lean)

## Four further exact catalogue claims

The restrained domination number of the n-vertex path is n−2 floor((n−1)/3). In any restrained dominating set the omitted vertices occur in adjacent pairs, separated by selected vertices; the two endpoints are selected. Packing each pair with its following selected vertex proves the lower bound, and periodically omitting two vertices out of three attains it. [Lean proof](PathRestrainedExact.lean). This proves [line 1847](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1847) together with the exact minimum maximal matching formula.

The sub-total domination number is max(2, ceil(n/2)) for n≥2, and the edge cover number is ceil(n/2). [Lean proof](PathSubtotalAndCover.lean) proves [lines 1617 and 1618](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1617-L1618) and [line 1920](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1920). Thin terminal paths of orders two and three are included.
