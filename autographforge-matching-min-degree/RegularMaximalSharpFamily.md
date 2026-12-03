# The sharp ratio between maximal and maximum matchings in regular graphs

For every positive degree d, there is a connected bipartite d-regular
graph on 4d−2 vertices whose smallest maximal matching has size d and
whose maximum matching has size 2d−1. This attains the general lower
bound `d/(2d−1)` for the ratio of these two numbers.
 
The sharp bipartite bound and this construction already appear in
[Alon Eden, Uriel Feige and Michal Feldman, *Max-Min Greedy Matching*
(2022), Proposition 3.1 and Remark 3.2](https://theoryofcomputing.org/articles/v018a006/v018a006.pdf#page=15).
The contribution here is the Lean verification and its application
to the AutoGraphForge row.

Make the graph from two central groups of d vertices and two outer
groups of d−1 vertices. Pair the two central groups by a matching.
Join each outer group to the central group in the opposite bipartition
class. The central matching is maximal because there are no edges
between the outer groups. Both bipartition classes have 2d−1 vertices,
so regularity and Hall's theorem give a perfect matching. The general
edge budget proves that no maximal matching is smaller than d.

This strengthens the single degree-four counterexample to
[AutoGraphForge row 5187](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5187):
every d≥4 gives a counterexample, and the ratio approaches one half.
Lean checks connectivity, regularity, and the exact two matching sizes
uniformly in d.
