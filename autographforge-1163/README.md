# Normalized row 1163: exact singleton rainbow coronas

[Row 1163](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1163) is false. For $k>0$, attach a private $k$-clique to each vertex of $H$, joining that vertex to all members of its own clique. The resulting corona has independence number $|H|$, and singleton $(k+1)$-rainbow domination number exactly $k|H|+\gamma(H)$.

Every attached vertex has degree $k$ and must carry a color; otherwise its neighbors cannot supply all $k+1$ colors. The colored base vertices must therefore dominate $H$. Conversely, a dominating set of $H$ gets one color and each private clique gets the other $k$ colors. One private vertex can be chosen independently per base vertex, and the base-plus-clique pieces also give the matching independence upper bound.

For $k=2$, start with a connected triangle-free $m$-vertex graph and attach a private leaf to each vertex to form $H$, so $\gamma(H)=m$. The final graph has $6m$ vertices, is connected and $K_4$-free, has independence number $2m$, and has singleton 3-rainbow domination number $5m$. Row 1163 fails already at $m=2$, and the additive gap is unbounded. Both exact formulas and the graph properties pass strict Lean 4.33.1.
