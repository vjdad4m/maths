# Normalized rows 506 and 1140: triameter versus two-rainbow domination

Both [row 506](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L506) and [row 1140](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1140) are false. For the connected, claw-free path on \(2m+1\) vertices, the triameter is exactly \(4m\) and the singleton two-rainbow domination number is exactly \(m+1\). Row 506 fails for every \(m\ge14\); row 1140 fails for every \(m\ge13\). The common 29-vertex witness has exact values 56 and 15.

Label every even-indexed vertex, alternating the two colors, and leave all odd-indexed vertices blank. In any valid labeling an uncolored vertex must have two differently colored neighbors, so it has a colored predecessor. Those predecessors are distinct, giving the matching lower bound. Path distances are index differences, and the triameter is twice the endpoint distance.

The implementation matches the [pinned GraphCalc triameter over distinct triples](https://github.com/RandyRDavila/GraphCalc/blob/ce66ac7390d945885e33f372e29c896fa32e9bc4/src/graphcalc/graphs/invariants/classics.py) and the same singleton colors used by the catalogue. Both disproofs and the exact values are checked by strict Lean 4.33.1 with only the standard axioms.

See also the [sharp companion diameter theorem](../autographforge-285).
