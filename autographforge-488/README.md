# Normalized row 488: component count and Havel–Hakimi residue

[Row 488](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L488) holds. In every finite graph, the residue of any completed Havel–Hakimi trace is at least the number of connected components, including singleton components. The harmonic degree potential increases along the trace and becomes the residue at the end. In each component of order $s$, every vertex has degree at most $s-1$, so the component contributes at least one unit to the potential. On chordal cographs, independent domination equals the component count.

Compile [Proof102.lean](../autographforge-102/Proof102.lean) and [SlaterResidue.lean](../autographforge-63/SlaterResidue.lean) to their corresponding modules, add those folders to `LEAN_PATH`, then check `ComponentResidue.lean`. The two final declarations use only standard Lean axioms.
