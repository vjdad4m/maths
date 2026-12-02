# Normalized row 238: equimatchable triangle-free cographs

[Row 238](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L238) holds. Every maximal matching of a triangle-free cograph is maximum, component by component. Nonadjacent vertices sharing a neighbor have equal neighborhoods: a neighbor on only one side would form an induced four-vertex path. Thus each nontrivial connected component is complete bipartite. A maximal matching saturates at least one side of each component, since unmatched vertices on different sides would be adjacent. Take one saturated side per component. It meets every edge exactly once and has the size of the maximal matching. Every other matching injects into it.

Compile [MatchingTotal.lean](../autographforge-604/MatchingTotal.lean), add that folder to `LEAN_PATH`, and check `CographEquimatchable.lean`. Strict Lean 4.33.1 audits use only the standard axioms.
