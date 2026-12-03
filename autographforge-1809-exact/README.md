# AutoGraphForge line 1809: annihilation versus total domination

The [pinned claim](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1809) is true. Every nontrivial claw-free tree is a path. In a path on n vertices, a set of k vertices has degree sum at least 2k−2, since only the two endpoints can have degree below two. A set witnessing the annihilation number has degree sum at most the edge count n−1, so its cardinality is at most floor((n+1)/2). This is at most the exact total domination number, using the earlier checked path formula.

[Lean proof](ClawFreeAnnihilation.lean)
