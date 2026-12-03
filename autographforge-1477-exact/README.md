# AutoGraphForge line 1477: matching versus total domination in trees

The [pinned claim](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1477) is false. A 12-vertex subcubic tree has total domination number 4 and matching number 5. The same construction produces arbitrarily large gaps.

**Sharp replacement, for every nontrivial tree:** 2ν + 2 ≤ 3γₜ. If D is a total dominating set, at least |D|/2 edges lie inside D and at least n−|D| cross to D. Therefore at most |D|/2−1 edges lie outside D. Taking D plus one endpoint of each outside edge gives a vertex cover. [Lean proof](TreeMatchingTotalBound.lean).

For each k≥1, take a path on 4k vertices and attach a private leaf to each of the two middle vertices in every consecutive block of four. There are 6k vertices, γₜ=2k, and ν=3k−1, so equality holds in the replacement bound. The private leaves force the 2k middle vertices into any total dominating set. Pairing those middle vertices to the private leaves and using the k−1 inter-block spine edges attains the matching number. The middle vertices and one endpoint of each inter-block edge give the matching upper bound.

[Construction and subcubic tree proof](DoubleStarSpine.lean) · [Exact invariants](DoubleStarParameters.lean) · [Concrete disproof and slope optimality](Row1477.lean). No coefficient below 3/2 is possible even with a fixed additive allowance. All claims pass Lean with the standard axioms.
