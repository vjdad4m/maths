# Maximal matching size, forcing, and burning

## A sharp edge budget

If a graph has maximum degree at most d, each edge of a maximal matching
meets at most 2d−1 edges, counting itself. As every edge meets the matching,
`|E| ≤ (2d−1)|M|`. In particular this proves [5180–5181](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5180-L5181).
For cubic graphs it also resolves 5171 using the exact Havel–Hakimi residue,
and 5186 since every feasible annihilation set uses three units per vertex
from the edge budget.

In a d-regular graph with maximum matching N, it follows that
`d|N| ≤ (2d−1)|M|`. The ratio 3/5 thus works for regular degrees at
most three, but [5187](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5187)
is false in degree four. Take disjoint groups A,B of four vertices each
and X,Y of three each, a perfect matching between A and B, and all
A–Y and B–X edges. The A–B matching is maximal and has four edges; no
smaller maximal matching exists by the edge budget. There is also a
perfect matching of size seven, so 4<3·7/5.

## Forcing and burning

* In a cubic graph the two-forcing number is twice the number of
  connected components, never three. This proves [5142](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5142).
* A 28-vertex tree refutes [5157](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5157).
  Start with a four-vertex spine, attach six vertices as in the earlier
  cherry tree (two at each endpoint and one at each interior vertex),
  and give each attachment three private leaves. Any two-forcing
  set must contain one vertex from each private triple, or the three
  leaves would remain white. Thus the maximum degree is four and the
  two-forcing number is at least six.
* The 37-vertex path plus three new leaves at an endpoint refutes
  [5158](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5158).
  Its maximum degree is four. Retracting the three leaves to the
  endpoint turns any burning sequence into one on the 37-vertex path,
  which needs at least seven fires.
* Color every matching endpoint plus every isolate. The remaining
  vertices are independent, and each can be PSD-forced by a neighbor
  outside its singleton white component. Thus `Z₊≤2|M|+#isolates`,
  proving [5175–5176](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5175-L5176)
  when connected/Eulerian graphs are nontrivial and Eulerian is defined
  to be connected. A singleton has Z₊=1 and matching size zero, so
  the nontrivial qualification matters.

Each result has a separate Lean axiom audit with only the standard axioms.
