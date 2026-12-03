# The cubic radius counterexample grows without bound

For every integer t≥2, put 3t diamonds in a ring. The graph is connected
and cubic, with 12t vertices. Its radius is at least ⌊9t/2⌋, by mapping
each diamond to a length-two segment of a cycle of length 9t and using
the antipode of each projected vertex. Every graph edge changes the
cycle coordinate by at most one step.

There is a maximal matching with 4t edges. In each three-diamond group,
use the center edge of the first diamond, pair the left port of the
middle diamond with a middle vertex, use the bridge from the middle
to the third diamond, and pair the right port of the third diamond
with a middle vertex. The edges between groups are covered by the
last port in each group.

Thus the radius exceeds the smallest maximal matching size by at
least ⌊t/2⌋. This gives an infinite connected cubic disproof of
[AutoGraphForge row 5197](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5197).
The finite t=2 instance has radius exactly nine and saturation
number exactly eight; the family proof needs only the indicated bounds.

## Cograph and Slater rows

On a connected nontrivial cograph, every maximal matching has at least
as many edges as the radius. The only possible exception would be
radius two with a one-edge maximal matching. Its endpoints cover
every edge. If neither endpoint were universal, each would have a
private neighbor, and the two neighbors and the matched edge would
induce a four-vertex path. This proves [5196](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5196).
The diameter-at-most-two theorem also settles [5209](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5209)
on that same domain.

For [5198](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5198),
attach three private leaves to every vertex of K₃,₃. The graph is
connected, and the central three-edge perfect matching is maximal in
the whole graph. Its Slater number is four. The K₃,₃ is an explicit
subgraph; the formal nonplanarity conclusion is stated in the
repository's independent-straight-edge drawing model, using the
checked subdivision obstruction. The Lean source does not prove a
general conversion from topological drawings to straight-line drawings.
