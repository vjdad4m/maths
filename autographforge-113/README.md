# AutoGraphForge normalized rows 112 and 113: diameter and Roman domination

Both catalogue inequalities are proved in their integer-scaled form:

- [Row 112](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L112): diameter + 1 ≤ double Roman domination.
- [Row 113](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L113): 2(diameter + 1) ≤ 3·Roman domination.

The proof works more generally with the number of vertices on **any geodesic**. A fixed closed neighborhood meets a shortest path in at most three positions: joining two such positions through the neighborhood center uses at most two edges, so a farther span would contradict shortestness. For ordinary Roman labels, label 2 pays for at most three positions and label 1 for its own position. For double Roman labels, each path position needs two credits; a label 3 supplies two to its closed neighborhood, a label 2 supplies one to its closed neighborhood and one more to itself, and a label 1 supplies two only to itself. This covers all positions and costs at most twice the labeling weight. The formal diameter is the ordinary finite graph distance diameter, and the stronger geodesic statements do not require connectivity.

The four exported results pass strict Lean 4.33.1 with only the standard axioms.

## Total domination and sharp path families

[Normalized row 108](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L108) is also proved: **diameter + 1 ≤ twice total domination** on its defined domain. Separate a total dominating set into connected components of its induced graph. Every such component contains at least two selected vertices. A component of size s can cover geodesic positions spanning at most s+2 vertices, because two of its selected vertices can reach each other in at most s−1 edges. Since s+2≤2s, summing over the cover gives the claimed inequality.

All three constants are sharp on infinite path families. On a path with 3k vertices, the diameter plus one is 3k and the ordinary and double Roman numbers are exactly 2k and 3k. On a path with 4k vertices, diameter plus one is 4k and total domination is exactly 2k. These exact families have been checked in Lean as well.
