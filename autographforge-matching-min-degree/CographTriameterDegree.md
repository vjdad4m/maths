# A triameter bound for connected cographs

[Normalized row 5115](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5115)
holds on the catalogue's connected domain. More precisely, the
triameter of a finite connected cograph is at most twice its
maximum degree.

A connected cograph has diameter at most two. If the maximum
degree is at least three, this already gives the bound. If it
is at most one, a connected graph has no distinct vertex triple.
In the remaining case, a vertex cannot have two distinct
nonneighbors: choosing a common neighbor for each pair would
give either a vertex of degree three or an induced four-vertex
path. Hence any distinct triple has at most one nonedge and its
three pair distances sum to at most four.

[CographTriameterDegree.lean](CographTriameterDegree.lean) checks
all three cases and the induced-path step with only the standard
kernel axioms.
