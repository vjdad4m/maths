# Normalized row 418: radius versus sub-total domination

[Exact catalogue row](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L418). Replace each vertex of the cycle of length \(2(3q-1)t\) by a clique of size \(q\), with complete joins between adjacent cliques, for \(q\ge2,t\ge1\). The resulting connected graph is \((3q-1)\)-regular. Its radius is exactly \((3q-1)t\) and its sub-total domination number is exactly \(2qt\).

At \(q=2,t=1\) this is a 20-vertex counterexample with radius 5 and sub-total domination number 4. At fixed \(q=2\) the additive gap tends to infinity. The ratio tends to \(3/2\) as \(q\) grows, so no smaller multiplicative coefficient can repair the row. This is a lower obstruction for any universal repair, not an upper bound.

The regular sub-total formula is classical, see [Davila, Proposition 5](https://arxiv.org/abs/1701.07811). The code proves it directly on this family. The construction, both exact invariants, the disproof and the ratio statement pass strict Lean 4.33.1 with only the standard axioms.
