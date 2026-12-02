# Burning number does not bound power domination

The connected tree with m supports joined to one root and two private leaves on each support has power-domination number exactly m, while igniting its root burns the whole tree within three rounds. Each support with its two leaves needs a seed somewhere in its own three-vertex branch: otherwise the leaves begin unobserved, and neither can be the first forced one while the other is still unobserved. Choosing all supports is sufficient in the initial observation step.

For m=5, the 16-vertex tree refutes [AutoGraphForge ranked entries 54 and 55](https://github.com/JanPastorek/AutoGraphForge/blob/b12f5ef0b2a0ec4874b2dbb18486430bbc236adb/results/audit_top100.tex#L59-L60), two forms of the same asserted upper bound `power domination ≤ 3·burning − 5`. This is a ranked-audit disproof, separate from the pilot survivors. The family has unbounded power-domination number with burning number at most three.

Independently replayed in Lean 4.33.1 with warnings as errors; the audited results use only `propext`, `Classical.choice`, and `Quot.sound`.

## The sharp burning threshold

A connected graph that burns in at most two rounds has a single power-domination seed. The first fire's closed neighborhood contains every vertex except possibly the second ignition. Any potentially unobserved vertex has an observed neighbor and is the only possible unobserved neighbor, so it is forced. Consequently this family has burning number **exactly 3** for m ≥ 2, the smallest fixed burning number for which power domination can be unbounded. Both statements are Lean checked.

The pair of ranked entries 54/55 is normalized survivor row 66, previously refuted by the exact 16-vertex Lean witness in [this repo](https://github.com/vjdad4m/maths/tree/7a0620dbb6da728a114f574d9f6a16fd1ffe2459/autographforge-66). The general family and the burning threshold above extend the earlier finite result, rather than count as a new solution to that same conjecture.

## Fixed burning and Slater numbers together

Make the root part of a clique of size 2m+1, with no other core vertex incident to the branches. For each m≥1 the resulting connected graph has burning number **3**, Slater number **2**, and power-domination number **m+1**. Each pair of leaves forces a seed in its own branch, and the nonroot clique vertices require an additional seed somewhere in the clique. The exact values are checked by `FixedParameters.fixed_burning_and_slater_unbounded_power`.
