# The next order: equality on (30m) vertices

For a connected planar triangle-free cubic graph on (30m) vertices, (mge1), the minimum edge cover has size (16m) if and only if an independent separator (S) has one of the following two profiles.

| Profile | (|S|) | Singleton pieces | Nine-vertex pieces | Eleven-vertex pieces | Quotient |
|---|---:|---:|---:|---:|---|
| A | (2m-1) | (m-1) | (3m-1) | 1 | Tree |
| B | (2m) | (m) | (3m) | 0 | Connected with one cycle |

Every singleton has three edges to (S). Every larger piece has a single edge to (S). An edge-subdivided cube is the only possible nine-vertex piece, by [the exact classification](NINE-POINT.md). The eleven-vertex piece in profile A is constrained by its size, planarity, triangle-freeness and its unique exit; no claim is made that its graph is unique.

Compared with the first extremal order (30m-2), there are two extra vertices. The saturated Tutte count forces these either into one larger pendant piece, or into one additional separator vertex and one additional singleton component. Triangle-freeness eliminates the possibility of replacing a singleton by a three-vertex piece with three exits. In the second profile the quotient really has one cycle: no parallel edges are lost when contracting the pieces, its number of vertices equals its number of edges, and deleting an edge outside a spanning tree makes it a tree.

The checked theorem is `CubicExtremalCut.complete_profile_at_30`. Both directions and the quotient statements depend only on standard Lean axioms.
