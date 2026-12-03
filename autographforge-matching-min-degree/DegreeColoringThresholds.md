# Degree, coloring, and disconnected triameter

A vertex of degree at most two cannot be the center of a claw or a
member of a four-clique. This proves [5120–5122](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5120-L5122)
and the conjunctions in 5127–5128, where subcubicity is immediate. Such
a nonempty graph is not cubic (5129); the nonempty condition avoids
vacuous cubicity on the empty vertex type.

Greedy coloring gives `χ≤Δ+1`. Thus `3Δ≤2χ` forces `Δ≤2`,
proving the conclusions not involving planarity in rows 5146–5148 and
5153–5155. Similarly `4Δ≤3χ` implies `Δ≤3`, proving
[5156](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5156).
No planarity conclusion is claimed by this Lean module.

[5159–5160](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5159-L5160)
are false if disconnected graphs are admissible and triameter uses
all triples with finite pairwise distances, or uses Mathlib's natural
distance (zero for inaccessible pairs). The four-vertex path plus an
isolate is disconnected, has maximum degree two, and has triameter
at least six already within the path. The formal witness does not
assign or rely on distances across components. If a separate convention
leaves triameter entirely undefined off connected graphs, those two
rows instead need an explicit domain restriction.
