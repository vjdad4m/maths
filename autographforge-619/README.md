# Normalized row 619: sharp rainbow versus Roman domination

[Exact source row](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L619). For every integer \(k\ge2\) and every finite graph of maximum degree at most \(k\), the singleton \(k\)-rainbow domination number \(\Gamma_k\) and Roman domination number \(\gamma_R\) satisfy \(2\Gamma_k\le k\gamma_R\). Row 619 is the subcubic \(k=3\) case.

Assign each Roman-zero vertex to one neighboring Roman-2 defender. Every defender with exactly \(k\) assigned vertices can be left blank with all \(k\) neighbors given distinct colors. A defender with fewer assigned vertices and its assigned vertices are all colored, at cost at most \(k\). Each Roman-1 vertex takes one color, within the available budget since \(k\ge2\). The assigned stars are vertex-disjoint. The \(k\)-leaf star attains equality, with \(\Gamma_k=k\) and \(\gamma_R=2\).

The singleton labels agree with [the pinned GraphCalc implementation](https://github.com/RandyRDavila/GraphCalc/blob/ce66ac7390d945885e33f372e29c896fa32e9bc4/src/graphcalc/graphs/invariants/domination.py). The weighted inequality and sharpness pass strict Lean 4.33.1 with only the standard axioms.
