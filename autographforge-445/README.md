# Normalized row 445: total versus double Roman domination

[Row 445](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L445) holds: every isolate-free finite subcubic graph satisfies \(3\gamma_t\le2\gamma_{dR}\), with equality on a single edge. Eliminate labels of weight one without increasing the cost. Build a subcubic auxiliary graph whose vertices are the weight-two defenders and whose edges represent shared private zeros. An independent set of defenders allows omissions; an auxiliary matching lets one extra guard serve both ends. The checked budget uses \(3(\alpha+\nu)\ge2|V|\) for this auxiliary graph.

For an independent proof of the budget, take a maximum matching and its unmatched vertices. A matched edge with unmatched neighbors on both ends must share the same unmatched neighbor, or it would admit an augmenting path. Subcubic degree bounds these edges. Pick an endpoint avoiding the unmatched vertices on each other edge. Those endpoints induce a graph of maximum degree two and contribute an independent third; the unmatched vertices may all be added.

In this directory with Lean 4.33.1 and Mathlib, prepend the directory to `LEAN_PATH`, compile `SubcubicCover.lean` to `SubcubicCover.olean`, then check `DoubleRomanTotal.lean`. The bound and sharpness use only the standard axioms.
