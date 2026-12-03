# A connected cubic counterexample to three power-domination rows

The hypothesis in [rows 5117–5119](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5117-L5119)
is `4 Δ < 3 γ_P`. The three proposed conclusions are claw-free, disconnected, and noncubic.

Start with a five-cycle. At each cycle vertex, hang a disjoint copy of
`K₄` with one edge subdivided once, using an edge from the cycle vertex
to the subdivision vertex. The resulting 30-vertex graph is connected
and cubic. At a cycle vertex, its two cycle neighbors and its attached
subdivision vertex form the leaves of an induced claw.

In each attached copy, the endpoints of its subdivided edge are
nonadjacent twins. Unless that copy receives a seed, both twins are
unobserved after initial domination. Every neighbor of either twin is
also a neighbor of the other, so neither can be the first twin forced.
The five disjoint copies therefore require at least five seeds.

Five seeds suffice: seed one twin in each copy. In each copy a common
neighbor then forces the other twin, after which the subdivision vertex
forces the cycle vertex. Thus `γ_P = 5`, and `4 Δ = 12 < 15 = 3 γ_P`.
All three conclusions are false on this single witness.

The strict Lean checks in `CubicPortPower.lean` certify connectivity,
cubicity, the induced claw, the exact power-domination number, and the
numeric inequality with only the standard axioms.
