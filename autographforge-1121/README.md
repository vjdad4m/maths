# Vertex clique covers from rainbow domination

[Normalized catalogue row 1121](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1121) is proved. In fact, for every positive $k$, every graph of maximum degree at most $k$ has a vertex clique cover of size at most its $k$-rainbow domination number, even with arbitrary set-valued labels. The cover uses only edges and singletons.

For singleton labels, every uncolored vertex has exactly $k$ colored neighbors and Hall's theorem pairs it with a distinct such vertex. For set-valued labels, each color occurrence is a separate token. Each uncolored vertex sees at least $k$ tokens and each token can be seen by at most $k$ uncolored vertices. Hall matches all uncolored vertices to distinct tokens. Each contributes an edge to its token's vertex, and colored vertices untouched by those edges contribute singletons. The untouched vertices can use distinct, previously unused tokens, so the total number of cliques is at most the total weight.

`RainbowClique.lean` checks the singleton result; `ColorTokenCover.lean` checks the full set-valued theorem. Both use only standard Lean axioms.
