# AutoGraphForge normalized row 273: connected versus total zero forcing

**Disproved.** [Normalized line 273](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L273) predicts that connected zero forcing is at most total zero forcing on K₄-free Eulerian graphs. Take an even cycle with two antipodal attachment points and attach a private triangle at each point. For parameter k≥0 the cycle has 2(k+3) vertices. Every graph is connected, every vertex has even degree, and no graph has a K₄.

The connected zero forcing number is at least k+6, but a total zero forcing set of five vertices works. Each triangle has two private twin vertices, so every forcing set must meet both triangles. A connected forcing set must also contain a path between the two hits; this path has length at least k+5. A total forcing set does not have to connect the two seed pairs. The smallest certified member has 10 vertices and gives ≥6 versus ≤5, and the gap is unbounded.

Context: [Brimkov et al., connected zero forcing on cactus graphs](https://www.sciencedirect.com/science/article/pii/S0166218X17302743). The full formal family and numeric failure were independently replayed in strict Lean 4.33.1 with only the standard axioms.

## Sharp values

The additional theorems `total_exact` and `connected_exact` show the two numbers are exactly **5** and **k+6**, respectively, for the entire same family. These strengthen the earlier sufficient bounds.

## Prior public counterexample

The same family, including the 10-vertex witness, was reported by Aarush Bathula in [AutoGraphForge issue #10](https://github.com/JanPastorek/AutoGraphForge/issues/10) on November 29, 2026. This contribution is an independent Lean verification and gives the exact two invariant values for every member; it is not a new counterexample discovery.
