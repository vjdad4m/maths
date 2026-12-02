# Normalized row 1152: minimum degree and PSD zero forcing

[Row 1152](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1152) is a special case of the known bound that the minimum degree of a nonempty graph is at most its positive semidefinite zero forcing number. For context on the stronger tree-width bound, see [Barioli et al., Tree-width and positive semidefinite zero forcing](https://www.aimath.org/~hogben/Zplus.pdf). This is an independent mechanization.

The checked direct argument follows the components of uncolored vertices. Every component initially has at most as many boundary vertices as there are seeds. If a parent forces one vertex in the component, it cannot have any neighbor in a surviving child component. Thus the new boundary is contained in the old boundary after removing the parent and possibly inserting the forced vertex. When a last uncolored singleton is reached, its boundary has size equal to its degree. This proves the bound for all nonempty finite graphs, without bipartiteness or regularity. On a regular graph, the average degree is the minimum degree.

`PSDBoundary.lean` checks the component boundary invariant and the forcing bound in strict Lean 4.33.1, with only standard axioms.
