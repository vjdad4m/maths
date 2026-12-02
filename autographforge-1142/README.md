# Normalized row 1142: edge cover versus Havel–Hakimi residue

[Row 1142](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1142) fails on a connected triangle-free cubic graph with 24 vertices. Start with two copies of $K_{3,3}$ and one cube. Subdivide one edge in each and join the three new ports to one new central vertex. The three odd branches have orders 7, 7 and 9. No edge belongs to two branches, so any edge cover uses at least 4, 4 and 5 edges incident with them respectively. An explicit cover attains 13, including the hub.

For any cubic degree sequence of length $4k$, sorted Havel–Hakimi takes $k$ steps of degree 3, then $k$ of degree 2, then $k$ of degree 1, leaving exactly $k$ zero entries. `CubicResidue.lean` checks this genuine largest-first trace for every $k$, and proves that neither the choices among tied entries nor the replay can change the residue. Here the residue is six, so $13>2\cdot6$.

Keep this directory and pinned Mathlib on `LEAN_PATH`, then build `CubicResidue.lean` to `CubicResidue.olean` and check `EdgeCoverResidue.lean`. All final facts pass strict Lean 4.33.1 with only standard axioms.

## Exact unbounded gap

The same row fails by an arbitrarily large amount within connected cubic triangle-free graphs. Make a circular two-rail ladder from $t$ identical two-column boards, with $t$ positive and even. Subdivide one top rail edge in every board to produce $t$ ports. Each port gets its own hub, and each hub gets two private seven-vertex subdivided $K_{3,3}$ branches. The graph has $20t$ vertices and residue $5t$.

Each of the $2t$ odd branches needs four distinct incident cover edges. None of those edges can cover a ladder vertex. The ladder including its ports has $5t$ vertices and needs another $5t/2$ edges. A cover with exactly this size uses four private edges per branch (including hub-port-of-branch edges), then alternates two within-board ladder edges and one top rail link per pair of neighboring boards. The edge cover is exactly $10t+t/2$, so the excess over twice the residue is $t/2$.

Lean checks throughout that the boards and inter-board links build a connected triangle-free cubic graph and proves both exact quantities. To replay `CubicCoverRing.lean`, also compile [MatchingTotal.lean](../autographforge-604/MatchingTotal.lean) into its corresponding module. All printed declarations use only standard axioms.
