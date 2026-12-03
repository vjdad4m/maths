# AutoGraphForge line 1828: maximal matching versus Roman domination

The [pinned claim](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1828) is true. A nontrivial claw-free tree is a path. One edge per consecutive block of three edge positions, adjusting the final edge at the right boundary, gives a maximal matching with at most floor((n+1)/3) edges. Each Roman label 2 can support at most two label-zero vertices, so Roman domination is at least ceiling(2n/3). The former bound doubled is at most the latter.

[Maximal matching construction](PathMaximalWitness.lean) · [Lean proof of the inequality](PathMaximalRoman.lean)

Both values are now exact on every nontrivial path: the minimum maximal matching has floor((n+1)/3) edges and Roman domination is ceiling(2n/3). Every selected matching edge hits at most three path edges; the Roman upper bound uses weight two at positions 1 modulo 3, plus one terminal label if needed.

[Exact maximal matching](PathMaximalSize.lean) · [Exact Roman domination](PathRomanExact.lean)
