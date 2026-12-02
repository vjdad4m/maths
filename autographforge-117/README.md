# AutoGraphForge normalized row 117: PSD zero forcing on cographs

**Proved for every finite order.** [Normalized row 117](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L117) asks whether vertex cover is at most positive-semidefinite zero forcing on a cograph. The stronger exact result is **PSD zero forcing = vertex cover + number of isolated vertices**.

The lower bound turns every successful PSD forcing trace into an independent set with one vertex per initially uncolored vertex. Lock a singleton target as itself. Otherwise lock its colored parent: within the nontrivial uncolored component it sees only the target, and seeing any other uncolored or already locked vertex would give an induced four-vertex path. The locked set stays independent and has no isolated vertices. Adding the actual isolated vertices and taking the complement gives the vertex-cover bound. Conversely a vertex cover plus the isolated vertices leaves only independent nonisolated vertices uncolored, each of which can be forced as a singleton component.

The exact row and the equality, including isolated vertices, pass strict Lean 4.33.1 with only the standard axioms.
