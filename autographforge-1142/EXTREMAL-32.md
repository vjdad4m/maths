# The five extremal separator profiles at order 30m+2

Let G be connected, planar, cubic, and triangle-free with 30m+2 vertices, m≥1. Its minimum edge-cover number is 16m+1 exactly when it has a separator of the form checked in `Shape32.lean` and `Extremal32.lean`.

The separator is independent. All remaining components have odd order. Exactly 3m pieces have one boundary edge; each other piece has three boundary edges. Relative to the base sizes 9 for a one-exit piece and 1 for a three-exit piece, the available surplus is determined by the separator size:

| Separator size | Structure of the quotient | Surplus pieces |
| --- | --- | --- |
| 2m−1 | Tree | One 5-vertex three-exit piece, or two 11-vertex one-exit pieces, or one 13-vertex one-exit piece |
| 2m | One extra edge over a spanning tree | One 11-vertex one-exit piece |
| 2m+1 | Two extra edges over a spanning tree | None |

All unlisted pieces have their base sizes. Every nine-vertex piece is a cube with one edge subdivided. A five-vertex three-exit piece is necessarily K₂,₃, with one exit attached at each of its three vertices of internal degree two. These rows classify the possible separator profiles and do not claim that every row is realizable for every small m. The 11- and 13-vertex pieces are not asserted to be unique up to isomorphism.

The key count is that there are 3m one-exit pieces: the edge budget gives the lower bound and one additional one-exit piece would exceed the available vertex budget by at least two. Every remaining edge of the boundary budget must then give exactly three exits per other component, excluding even components and edges inside the separator. The vertex surplus is 4, 2, or 0; a three-vertex three-exit component is excluded by triangle-freeness. Conversely, odd components impose an edge-cover lower bound equal to the planar upper bound.

Lean 4.33.1 modules (build in order): `Shape32`, `Extremal32`, `FivePort`, `ExtremalCycle32`. The top-level theorems use only standard Lean axioms.
