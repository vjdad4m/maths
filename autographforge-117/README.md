# AutoGraphForge normalized row 117: PSD zero forcing on cographs

**Proved for every finite order.** [Normalized row 117](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L117) asks whether vertex cover is at most positive-semidefinite zero forcing on a cograph. The stronger exact result is **PSD zero forcing = vertex cover + number of isolated vertices**.

The lower bound turns every successful PSD forcing trace into an independent set with one vertex per initially uncolored vertex. Lock a singleton target as itself. Otherwise lock its colored parent: within the nontrivial uncolored component it sees only the target, and seeing any other uncolored or already locked vertex would give an induced four-vertex path. The locked set stays independent and has no isolated vertices. Adding the actual isolated vertices and taking the complement gives the vertex-cover bound. Conversely a vertex cover plus the isolated vertices leaves only independent nonisolated vertices uncolored, each of which can be forced as a singleton component.

The exact row and the equality, including isolated vertices, pass strict Lean 4.33.1 with only the standard axioms.

## k-forcing versus PSD forcing

[Normalized row 472](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L472) holds under a much weaker hypothesis: **for every k≥1 and every graph of maximum degree at most k+1, the k-forcing number is at most the PSD zero-forcing number.** Cographs are not required. In each component, a single low-degree seed or an adjacent pair k-forces the whole component. A PSD forcing set supplies at least one seed per component, and at least two in each component of minimum degree at least two. To see the latter, if only one seed is present, each uncolored component initially has at most one colored boundary vertex. That invariant survives each PSD force, so it cannot clear a last uncolored vertex with two distinct neighbors.

## Exact component costs

On graphs of maximum degree at most \(k+1\), for \(k\ge1\), the \(k\)-forcing number is exactly one seed for each component with a vertex of degree at most \(k\), and two seeds for each \((k+1)\)-regular component. A single seed in a regular component cannot start; an adjacent pair can. In particular every connected cubic graph has 2-forcing number two.

For claw-free triangle-free graphs the maximum degree is at most two, so the 2-forcing number equals the number of components. A total forcing set exists exactly when there are no isolated vertices. When defined it needs exactly two adjacent seeds in each component. This proves [row 490](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L490) and [row 491](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L491) as an equality.
