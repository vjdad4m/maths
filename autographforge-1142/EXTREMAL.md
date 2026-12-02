# Which planar graphs attain the sharp edge-cover bound?

Let (G) be a connected planar triangle-free cubic graph on (30m-2) vertices, (m\ge1). Its minimum edge-cover size is (16m-1) if and only if there is an independent set (S) of (2m-1) vertices with the following profile:

- (G-S) has exactly (m-1) singleton components and (3m) nine-vertex components.
- Each nine-vertex component has exactly one edge to (S); each singleton has three.
- Contract each component and retain the vertices of (S): the quotient is a tree.

In the necessity proof, if padding by (2m-2) universal vertices admitted a perfect matching, its restriction would extend to an edge cover with at most (16m-2) edges. Tutte's theorem and even parity therefore give a cut of deficit at least (2m); the sharp cut bound makes it exactly (2m). Counting edges and vertices forces every inequality to be tight. Sufficiency follows directly: each singleton requires one covering edge and each nine-vertex component requires at least five, with no covering edge counted for two different components.

The Lean statement `CubicExtremalCut.attained_iff` uses the geometric planarity predicate from [the sharp bound](README.md). `ExtremalCut` derives the Tutte witness, `ExtremalShape` forces the separator structure, and `ExtremalPlanar` proves both directions. The audit uses only standard Lean axioms. The [nine-vertex classification](NINE-POINT.md) further identifies every nine-vertex component as the cube with one edge subdivided. Its attachment edge meets the subdivision vertex.
