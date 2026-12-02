# A general burning bound and three unbounded counterexample gaps

In a finite connected graph of order n, for every integer r≥0 with r+1≤n, the legal burning number is at most ⌊n/(r+1)⌋+2r. In particular it is at most 3t whenever 0<t and n≤t².

For the proof, choose a largest set of centers at pairwise distance greater than 2r. Their closed r-balls are disjoint, and each has at least r+1 vertices: it is either the whole graph or contains the first r+1 vertices of a shortest path to a vertex outside it. Maximality gives a cover by 2r-balls. Put the centers in the first ignition slots, then use the previously checked legalization theorem.

In connected cubic claw-free diamond chains, the same family disproves all three normalized catalogue rows below by arbitrarily large additive gaps (the Lean statement writes the inequalities with integer coefficients):

| Row | Disproved comparison |
| --- | --- |
| [1120](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1120) | Burning ≥ sub-total domination / 6 + 5/3 |
| [1130](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1130) | Burning ≥ two-rainbow domination / 7 + 12/7 |
| [1131](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1131) | Triameter ≤ 15 × sub-total domination / 4 − 3/2 |

The sub-total domination number is exactly ⌈n/3⌉ on a cubic graph. Rainbow mass is at least n/4 on such a graph because the labelled vertices form an ordinary dominating set; this also works with set-valued labels, which gives the lower bound for either rainbow convention. A k-diamond chain has order 4k+18 and triameter at least 6k+14. The general packing bound with r=55 suffices for the explicit family in Lean.

Build `BallPackingBurning` before `SmallBurningRows` on Lean 4.33.1. The proof uses the shared `BurningLegalization`, `DiamondCover`, `SubTotalSlater`, `ColorTokenCover`, and `CographDistances` modules. All audited theorems use only standard Lean axioms.
