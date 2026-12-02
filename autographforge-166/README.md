# AutoGraphForge normalized row 166: two-forcing versus power domination

**Proved for every finite order.** [Normalized line 166](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L166) asks whether two-forcing is at most power domination on triangle-free subcubic graphs. More generally, if k≥2 and maximum degree is at most k+1, the k-forcing number is at most the power-domination number, with no connectivity assumption.

A component with a vertex of degree at most k can be k-forced from that vertex. Otherwise starting from an adjacent pair suffices: after the first force, each subsequent colored vertex already has a colored neighbor. These are forms of the known k-forcing argument in [Amos, Caro, Davila and Pepper](https://arxiv.org/abs/1401.6206). A power-dominating set needs at least one seed per component, and in a triangle-free component of minimum degree at least 3 a lone seed's closed neighborhood is terminal for ordinary zero forcing. Thus a power-dominating set provides enough vertices for the componentwise k-forcing construction.

Independently replayed in Lean 4.33.1 with warnings as errors; the exact and generalized theorems use only `propext`, `Classical.choice`, and `Quot.sound`.
