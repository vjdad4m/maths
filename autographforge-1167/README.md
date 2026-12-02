# Clique cover versus the Havel–Hakimi residue

Rows [947](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L947) and [1167](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1167) propose that the vertex clique-cover number is at most twice the residue, respectively for subcubic graphs and planar graphs. The same 28-vertex connected planar triangle-free cubic graph refutes both: its clique-cover number is exactly 15, and its residue is exactly 7.

The reusable equality is that **minimum vertex clique cover and minimum edge cover coincide in every triangle-free graph without isolated vertices**. Every edge cover is a clique cover. Conversely, ignore any empty cliques, and extend each singleton clique to an incident edge; every other clique was already an edge. The earlier [sharp edge-cover theorem](../autographforge-1142) supplies the exact witness, its drawing and the Havel–Hakimi replay. All statements audit to standard Lean axioms only.

Replay with `RainbowClique` and the [row 1142 modules](../autographforge-1142), then `CliqueCoverEdgeCover.lean`.
