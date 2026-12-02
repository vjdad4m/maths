# AutoGraphForge normalized row 102: domination on chordal cographs

**Proved for every finite order.** On a chordal cograph, the domination number and independent-domination number are equal, as asserted in [normalized row 102](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L102). Both equal the number of connected components; the proof includes disconnected graphs and singleton components.

These graphs are the [trivially perfect graphs](https://doi.org/10.1016/0012-365X(78)90178-4). The Lean argument establishes the universal-vertex property directly. A nontrivial connected P₄-free graph has disconnected complement. If it has no universal vertex, two different complement components each contain an edge of the complement. The endpoints of those two nonedges in the original graph induce a four-cycle. This contradicts the literal induced-cycle exclusion for chordality. Taking a universal vertex from every component gives an independent dominating set, and every dominating set meets every component.

The exact exported equality `CographIndependent.normalized_102` and both supporting results pass strict Lean 4.33.1 with only `propext`, `Classical.choice`, and `Quot.sound`.
