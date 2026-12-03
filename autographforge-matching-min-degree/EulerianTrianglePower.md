# A 15-vertex Eulerian counterexample to the power-domination row

[Normalized row 5113](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5113)
is false. At each vertex of a five-cycle attach one private triangle,
sharing just that vertex with the cycle. Every cycle vertex has
degree four and the ten new vertices have degree two. The graph is
connected, and an Euler tour follows the five-cycle, making each
triangle detour before moving to the next cycle vertex.

The power-domination number is exactly five. If the seed misses
all three vertices of a private triangle, neither private vertex
is observed initially. Neither can be the first observed private
vertex in that triangle, since every force from outside the pair
would require the other private vertex already observed. At least
one seed is therefore needed in each of the five disjoint triples.
The five cycle vertices themselves dominate the whole graph.

Consequently `4 < (2/3)·5 + 4/3`, yet the graph is Eulerian.
[EulerianTrianglePower.lean](EulerianTrianglePower.lean) checks the
degree, exact power-domination number, connectedness and the explicit
closed walk traversing every edge exactly once. Only the standard
kernel axioms are used.
