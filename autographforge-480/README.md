# Sharp forcing bound for forests

In every finite forest, for every vertex $v$ and every $k$-forcing set $S$, the degree of $v$ is at most $|S|+k$. Distinct neighbors of $v$ lie in different components after deleting $v$, since the original incident edges are bridges. Each component meeting $S$ can be charged to a different seed. If more than $k$ branches are untouched, the complement of the union of all untouched branches is stable: only $v$ could cross the boundary, and it has too many white neighbors to act. This contradicts forcing all vertices.

A bipartite chordal graph is a forest: a non-bridge in a chordal graph lies in a triangle, which bipartiteness forbids. Taking $k=2$ proves [rows 480](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L480) and [482](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L482); taking $k=1$ proves [row 541](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L541). The definitions and proof include disconnected forests.

On a star of degree $d>k>0$, the $k$-forcing number is exactly $d-k$: start with that many leaves, color the center, then color the remaining $k$ leaves. The same proof checks that the stars are trees, bipartite and chordal. Both constants in the catalogue comparisons are best possible.

Build [CographPSD.lean](../autographforge-117/CographPSD.lean) and [ChordalRestrained.lean](../autographforge-518/ChordalRestrained.lean) before checking `ForestDegree.lean` and `StarSharp.lean`. All facts pass strict Lean 4.33.1 with only standard axioms.
