# K₄: exact cover and matching values

**Catalogue correction.** The [pinned claim at line 1825](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1825) requires a K₄-free graph. K₄ is excluded, so this example does not refute that claim. It does show why the hypothesis matters. The complete graph K₄ is connected, cubic, and claw-free. It has vertex-cover number 3 and matching number 2; the proposed upper bound is therefore 8/3, below 3.

A cover can omit at most one vertex, because any two omitted vertices are adjacent. The matching has two edges: any two disjoint edges cover all four vertices, and no third disjoint edge is possible. Lean checks the exact values and graph hypotheses.

[Lean](CompleteFourCover.lean) · [Source](sources.md)
