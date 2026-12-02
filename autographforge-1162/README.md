# Three unbounded clique-cover counterexample gaps

Let θ be the vertex clique-cover number and a the annihilation number. For a finite positive-degree regular graph of order n, a = ⌊n/2⌋; all degree budgets are uniform. In a triangle-free graph without isolates, θ equals the minimum edge-cover number. In this domain, 2θ ≤ n holds exactly when the graph has a perfect matching.

The established sharp planar family gives, for every m≥1, a connected planar cubic triangle-free graph of order 30m−2 with
```
θ = 16m−1,   a = 15m−1,   |E| = 45m−3.
```
These exact values refute three AutoGraphForge rows with gaps growing linearly in m:

- [1160](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1160) predicts θ≤a. The gap is m.
- [1161](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1161) predicts 2θ≤n. The gap is 2m.
- [1162](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1162) predicts 3θ≤|E|. The gap is 3m.

`CubicAnnihilation.lean` checks the regular annihilation formula, the matching characterization, and all three gaps. It uses `CliqueCoverEdgeCover` from [the earlier triangle-free cover result](../autographforge-1167) and the [matching and edge-cover toolkit](../autographforge-1165). Replay Lean 4.33.1; the audited theorems use only standard Lean axioms.
