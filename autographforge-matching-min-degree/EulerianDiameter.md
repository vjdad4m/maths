# A sharp diameter bound for Eulerian graphs

If a connected simple graph has even degree at every vertex, then its
order \(n\) and diameter \(d\) satisfy \(3d+2\le 2n\).
This verifies [AutoGraphForge row 5253](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5253).

A cut cannot contain just one edge: the induced graph on its inside
would have exactly one odd-degree vertex. Along the distance layers
rooted at a vertex, a cut between consecutive populated layers
therefore has at least two crossing edges. Consecutive layers require
at least three vertices in total. Pairing layers (and counting the
initial singleton when applicable) gives the bound.

For each \(t\ge0\), chain \(t\) squares by opposite articulation
vertices. There are exactly \(3t+1\) vertices. Every degree is even,
and moving from the first spine endpoint to the last takes \(2t\)
steps since each edge changes the natural coordinate by one. The
diameter bound gives the corresponding upper bound, so the family
attains equality at every even diameter.

The consecutive-layer argument for 2-edge-connected graphs appears in
[Ali, Mukwembi and Munyira, *Degree distance and edge-connectivity*,
Discussion 1 and the proof of Theorem 1](https://ajc.maths.uq.edu.au/pdf/60/ajc_v60_p050.pdf#page=4).
This directory supplies a Lean proof and the exact square-chain family.

## Triameter and the bridgeless extension

The layer bound only requires that no cut consists of a single edge.
Thus it applies to any connected bridgeless graph, not just Eulerian
graphs. For its triameter \(T\), the same hypothesis gives \(3T+2\le4n\),
proving [AutoGraphForge row 5254](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5254).
The Lean theorem in fact bounds the perimeter of each triple separately.

For a triple of vertices with pairwise distances \(p,q,r\), consider
metric tripod leg lengths \((p+q-r)/2,(p+r-q)/2,(q+r-p)/2\).
A tight triangle inequality already reduces to the diameter bound.
Otherwise choose three pairwise disjoint balls by rounding radii down
when the legs are half-integral or reducing two legs by one when they
are integral. Every radius-\(k\) ball under consideration has at least
\(\lceil 3k/2\rceil+1\) vertices. The choice of integral legs preserves
at least one odd radius, which is enough for the constant in the bound.
For related tripod projections and distance-packing results see
[Hak and Kozerenko, *Triameter, distance packings, and vertex connectivity*](https://arxiv.org/abs/2611.17259).

The same \(t\)-square chain has exact triameter \(4t\) for \(t\ge1\).
Consequently the coefficient \(4/3\) in the order bound for triameter
cannot be lowered, even with an arbitrary fixed additive term.
