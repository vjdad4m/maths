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
