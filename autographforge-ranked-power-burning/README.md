# Burning number does not bound power domination

The connected tree with m supports joined to one root and two private leaves on each support has power-domination number exactly m, while igniting its root burns the whole tree within three rounds. Each support with its two leaves needs a seed somewhere in its own three-vertex branch: otherwise the leaves begin unobserved, and neither can be the first forced one while the other is still unobserved. Choosing all supports is sufficient in the initial observation step.

For m=5, the 16-vertex tree refutes [AutoGraphForge ranked entries 54 and 55](https://github.com/JanPastorek/AutoGraphForge/blob/b12f5ef0b2a0ec4874b2dbb18486430bbc236adb/results/audit_top100.tex#L59-L60), two forms of the same asserted upper bound `power domination ≤ 3·burning − 5`. This is a ranked-audit disproof, separate from the pilot survivors. The family has unbounded power-domination number with burning number at most three.

Independently replayed in Lean 4.33.1 with warnings as errors; the audited results use only `propext`, `Classical.choice`, and `Quot.sound`.
