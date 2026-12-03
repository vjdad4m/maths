# Four AutoGraphForge rows on Eulerian subcubic graphs

Every finite nontrivial Eulerian subcubic simple graph is a connected cycle: every degree is positive, even, and at most three, so it is exactly two. This reduces four normalized catalogue rows to the same family.

| Normalized row | Checked conclusion |
| --- | --- |
| [1760](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1760) | Triameter is at most outer-connected domination number plus two. |
| [1761](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1761) | Outer-connected domination number plus two is at most triameter. |
| [1462](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1462) | Total domination number minus one is at most radius. |
| [1464](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1464) | Total domination number minus one is at most diameter. |

The first two rows comprise a single exact identity: on an n-cycle, triameter is n and outer-connected domination number is n−2. For triameter, the three distance scores are bounded by the three consecutive arc lengths, which sum to n. The vertices at positions 0, ⌊n/3⌋, and ⌊2n/3⌋ attain equality. For outer-connected domination, domination leaves each vertex of the connected complement with at most one neighbor in that complement, so the complement has at most two vertices. Leaving out the endpoints of any edge attains two. These are machine-checked confirmations, not claims of novelty for the cycle identities.

The radius and diameter both equal ⌊n/2⌋. Selecting positions congruent to 0 or 1 modulo 4 gives a total dominating set of size at most ⌊n/2⌋+1, including across the wraparound edge.

Lean sources: [cycle classification](TwoRegularCycleIso.lean), [cycle metric](GeneralCycleMetric.lean), [outer-connected domination](RegularTwoOuter.lean), [triameter equality](EulerianSubcubicTriameter.lean), [total domination, radius and diameter](CycleTotalRadius.lean). All audited theorems depend only on the standard axioms.

## Row 1834

[Normalized row 1834](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1834) predicts two thirds of the triameter is at most the Roman domination number. Lean proves it: each label-2 vertex accounts for at most two label-0 vertices, since the maximum degree is two. If z, o and t count the labels 0, 1 and 2, then the order satisfies n = z+o+t ≤ o+3t, so 2n ≤ 3(o+2t). The triameter is n.

[Lean proof](CycleRomanLower.lean)

## Row 1795

[Normalized row 1795](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1795) predicts half the sub-total domination number is at most the mean distance. Every degree on a cycle is two, so the sub-total domination number is ⌈n/2⌉. For n=2q the mean distance is q²/(2q−1), which exceeds q/2. For n=2q+1 it is (q+1)/2, giving equality on every odd cycle.

[Lean proof](CycleMeanDistance.lean) · [GraphCalc definition of sub-total domination](https://github.com/RandyRDavila/GraphCalc/blob/ce66ac7390d945885e33f372e29c896fa32e9bc4/src/graphcalc/graphs/invariants/degree.py#L342-L408)
