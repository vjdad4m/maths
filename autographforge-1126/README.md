# The forcing numbers of connected claw-free cographs

On every connected claw-free cograph on n ≥ 2 vertices, the connected zero-forcing number, ordinary zero-forcing number, and vertex-cover number are **identical**. They are n−1 for a complete graph and n−2 otherwise. This strengthens normalized rows [684](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L684) and [685](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L685).

There is also a full formula for ordinary k-forcing, for every natural k:

```text
F_k(G) = n − max_v [min(k, deg_G(v)) + min(k, deg_complement(v))].
```

In particular connected zero forcing is at most two above ordinary two-forcing, as in [row 1126](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1126). The constant two is necessary: on the graph of two triangles sharing one vertex, Lean proves connected zero forcing 3 and two-forcing 1. [GraphCalc defines connected zero forcing only on connected inputs](https://graphcalc.readthedocs.io/en/stable/api/graphs/invariants/zero_forcing.html).

## Why the formula holds

The complement of a connected nontrivial cograph is disconnected. For every vertex v, any two of its nonneighbors are adjacent in G: otherwise the three vertices and a vertex in another complement component induce a claw. The two nonneighbors also have identical adjacency to all other vertices, since a difference would induce a four-vertex path. Thus if a k-forcing set leaves more than k nonneighbors of an initial blue vertex white, those twins can never all be forced. An initial force can see at most k adjacent white vertices as well. This gives the upper limit on the size of the initial white set.

Conversely, choose an optimizing vertex v and leave white up to k of its neighbors and up to k of its nonneighbors. Vertex v forces the first group. A vertex from another complement component is now blue, sees every vertex of the second group, and forces it. The connected zero-forcing formula additionally constructs a connected seed whenever leaving two vertices white is possible.

Lean audits `normalized_exact`, `connected_zero_eq_ordinary`, `normalized_685`, `normalized_1126`, and `normalized_1126_sharp` to standard axioms only. They build on the [connected forcing API](../autographforge-1122) and the existing [k-forcing API](../autographforge-166).
