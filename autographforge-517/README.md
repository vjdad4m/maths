# Normalized row 517: connected forcing versus total forcing

[Row 517](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L517) is false. The graph in `ChordalForces.lean` has 10 vertices, is connected and chordal, and has even degrees at all vertices, hence is Eulerian. Its total zero forcing number is exactly 5 and its connected zero forcing number is exactly 6.

Both upper bounds use explicit chronological forcing traces. Lower bounds use forts, nonempty vertex sets such that every vertex outside sees either zero or at least two vertices inside. A forcing set must meet each fort. A connected seed set must cross the cut separating vertices 3, 4 and 6 from the rest, because it meets forts on both sides. A finite Lean certificate checks that every size-at-most-five candidate satisfying the connected seed set's necessary conditions misses one of eleven explicit forts. Another certificate rules out size-at-most-four total forcing sets using only three of those forts. The potential seed checks are kernel reduction, not native execution or external solver results.

The connectedness, chordality, parity and exact optima all pass strict Lean 4.33.1 with only standard axioms.

## An exact unbounded-gap family

For every $t\ge2$, identify vertex 1 of $t$ copies of the ten-vertex gadget. This produces a connected Eulerian chordal graph on $9t+1$ vertices with **total forcing number $4t+1$ and connected forcing number $5t+1$**. The gap is exactly $t$.

The lower-bound forts of a local gadget all avoid the shared vertex and remain forts globally. Thus each local seed projection needs at least five vertices for total forcing. A connected seed set must include the shared vertex to join different copies; on each copy it satisfies the same local cardinality and cut conditions that force at least six seeds. The shared vertex is counted just once.

For the matching upper bounds use the local size-five or size-six seeds. The adjusted explicit traces never use the shared vertex as a forcing parent: vertex 2 forces vertex 8. Therefore forces in one copy are unaffected by other copies. Lean also verifies the inherited chordality, connectedness and degree parity.

With pinned Mathlib and this directory on `LEAN_PATH`, run:

```sh
lean -DwarningAsError=true -o ChordalForces.olean ChordalForces.lean
lean -DwarningAsError=true WedgeForces.lean
```
