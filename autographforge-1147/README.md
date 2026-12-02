# Normalized rows 1146 and 1147: minimum degree and maximal matching size

[Row 1146](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1146) and [row 1147](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1147) have the same left side on regular graphs. Both follow from the stronger **every maximal matching of every nonempty triangle-free graph has cardinality at least its minimum degree**.

If a vertex is unmatched, maximality matches each neighbor. Those neighbors are independent, so each occupies a different edge of the matching. If every vertex is matched, the matching has $n/2$ edges. The endpoints of one of its edges have disjoint neighborhoods, so one endpoint has degree at most $n/2$. Bipartite regular graphs are a special case, and the bound is sharp on complete balanced bipartite graphs.

Compile [MatchingTotal.lean](../autographforge-604/MatchingTotal.lean) into its corresponding module with pinned Mathlib on `LEAN_PATH`, then check the file in this directory. The printed declarations pass strict Lean 4.33.1 with only standard axioms.
