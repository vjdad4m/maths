# Rainbow domination from independent layers

[row 672](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L672) and [row 1145](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1145) are instances of the same all-color theorem: singleton $k$-rainbow domination number is at most $k$ times the independence number. This upper bound also applies to ordinary set-valued labels, which permit singleton labelings.

Repeatedly select a maximal independent set of the remaining vertices and assign it the next singleton color. Every vertex left uncolored at the end had a neighbor in each selected layer by maximality. The layers are disjoint, and each has size at most the independence number. `RainbowLayers.singleton_le` uses only standard Lean axioms.
