# Two AutoGraphForge chromatic-number counterexamples

The connected graph formed by attaching twelve leaves to one vertex of K₇ has chromatic number 7 and average degree 66/19. Thus it refutes both χ ≤ 2·average degree and χ ≤ 2·⌊average degree⌋ (the right sides are respectively 132/19 and 6).

The Lean file also shows that connected finite graphs with average degree < 3 can have arbitrarily large chromatic number: use K_q with q² leaves attached to one clique vertex. This is an elementary observation, not a novelty claim.

Source: zero-based JSON entries 39 and 45 in the [AutoGraphForge pilot survivors](https://github.com/JanPastorek/AutoGraphForge/blob/b12f5ef0b2a0ec4874b2dbb18486430bbc236adb/results/conjecturing_survivors.json). Checked independently with Lean 4.33.1, warnings treated as errors, and only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
