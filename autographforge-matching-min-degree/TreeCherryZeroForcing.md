# A subcubic tree refutes the zero-forcing degree implication

[Normalized row 5109](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5109)
predicts that a graph cannot be a tree if its maximum degree is
less than half its zero-forcing number plus one half.

Start with a four-vertex spine. Attach two cherry centers to each
endpoint and one to each interior vertex. Give each center two
private leaves. The resulting 22-vertex graph is a tree of
maximum degree 3. A zero-forcing set must meet each of the six
disjoint sibling pairs: if both leaves of a pair start white,
their common neighbor cannot force either while the other is
white. Formally, the complement of the pair is a stable superset
of any initial set that misses the pair.

Thus the zero-forcing number is at least 6, giving
`3 < (6+1)/2`. [TreeCherryZeroForcing.lean](TreeCherryZeroForcing.lean)
checks the tree, degree, stability, and counting argument using
only the standard kernel axioms. The exact zero-forcing number is
not required for this disproof.

## The same tree refutes three power-domination rows

[Rows 5110 through 5112](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5110-L5112)
assert, respectively, that a graph with maximum degree less than
`(2/3)p + 1/3` is claw-free, is disconnected, or is not a tree.
Here `p` is its power-domination number.

The power-domination number of this tree is exactly 6. If a
cherry's center and two leaves all miss the seed set, neither
leaf is observed in the initial neighborhood step. Each would
need the other to be observed before any later force, so at
least one seed must meet each of the six disjoint cherry triples.
Conversely, their six centers already dominate the whole tree.

The tree has a vertex with three independent neighbors. In
particular, it is not claw-free, and `3 < (2/3)6 + 1/3` holds.
[TreeCherryPower.lean](TreeCherryPower.lean) checks all three
counterexamples with only the standard kernel axioms.
