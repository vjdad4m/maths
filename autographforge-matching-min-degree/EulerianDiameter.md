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
