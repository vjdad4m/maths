# Eulerian graphs can require more power-domination seeds than their maximum degree

[Normalized row 5130](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5130)
asserts that `Δ < γ_P` forces a graph not to be Eulerian.

Start with a seven-cycle and attach one private triangle at each cycle
vertex, sharing only that vertex. The graph has 21 vertices, maximum
degree four, and an Euler circuit (take each triangle as a detour
while following the cycle). Each private pair of non-cycle vertices
cannot be observed when its triangle has no seed: initial domination
cannot reach the pair, and neither can be the first forced while both
are unobserved. The seven disjoint triangles therefore require seven
seeds; their cycle vertices give a dominating set of size seven.

Thus this graph is Eulerian and `Δ = 4 < 7 = γ_P`. Lean checks the exact
power-domination number and verifies that the explicit closed walk uses
every edge exactly once.
