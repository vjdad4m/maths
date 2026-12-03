# One-edge maximal matchings and cubic PSD forcing

A maximal matching of size at most one either has no edges and the
graph is edgeless, or its single edge meets every other edge.
The resulting graph is \(K_4\)-free and chordal. It is also planar:
place the central endpoints at \((-1,0)\), \((1,0)\), and put all
other vertices at distinct positive heights on the vertical axis.
The Lean drawing verifies vertex avoidance and nonintersection of
different edge interiors, including both orientations.
This gives [rows 5219–5225](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5219-L5225).

For [row 5227](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5227),
attach to each vertex of a cycle of length \(t\ge3\) one subdivided
\(K_4\), by a bridge to its unique subdivision vertex. The resulting
graph is connected and cubic on \(6t\) vertices. Each attached copy
has three white sets that remain unforceable while wholly white,
and no vertex belongs to all three sets. Every positive-semidefinite
forcing set must meet each of them, using at least two seeds per
copy. Thus the PSD forcing number is at least \(2t\). At \(t=5\)
it is at least 10 while three times the minimum degree is 9,
refuting the row. This extends the construction from
[CubicPortPower.lean](CubicPortPower.lean) with a new PSD bound.
