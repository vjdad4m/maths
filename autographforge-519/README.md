# Normalized row 519: claw-free singleton rainbow versus Roman domination

The additive bound in [row 519](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L519) fails. A 10-vertex connected counterexample is two bowties (each a pair of triangles with a common hub) linked at peripheral vertices, with singleton two-rainbow domination number 6 and Roman domination number 4. For \(t\) bowties, join one peripheral port from each into a clique. Then the exact values are \(3t\) and \(2t\), so the gap grows unboundedly even in connected claw-free graphs.

The sharp repair is \(2\Gamma_2\le3\gamma_R\) on claw-free graphs. More generally, if every open neighborhood has independence number at most \(d\ge1\), then \(2\Gamma_2\le(d+1)\gamma_R\). Given a Roman labeling, take a maximal independent set of its zero vertices, give those one color, and give all Roman-positive vertices the other. The selected zero vertices have a Roman-2 defender, and at most \(d\) can use any single defender.

This is the single-color-per-vertex GraphCalc definition, not conventional set-valued rainbow domination. Exact values, the disproof, and the sharp general inequality pass strict Lean 4.33.1 with only the standard axioms.
