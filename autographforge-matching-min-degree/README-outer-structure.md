# Outer-connected domination and the structure of the complement

A dominating set is **outer-connected** when its complement induces a
nonempty connected graph. If that complement has at least two vertices,
it has no isolated vertices, so the set is also restrained. The two
minimum numbers can therefore be strictly ordered in the other direction
only when the optimum outer-connected set leaves a single vertex out
and the restrained number equals the entire order.

The converse also holds whenever an outer-connected set exists.
Thus outer-connected domination is smaller than restrained domination
exactly when every edge has a degree-one endpoint. This is precisely a
disjoint union of stars and isolated vertices. The Lean proof packages
the chordal, planar, bipartite, cograph, triangle-free, and (K_4)-free
consequences, resolving [rows 5370–5384](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5370).

In a tree, each vertex of an outer-connected dominating set has at most
one neighbor outside the set. Restricting the resulting injection to
the outside vertices of a maximum independent set proves that the
outer-connected domination number is at least the independence number,
settling row 5364. The order bound also settles row 5390: twice the
outer-connected domination number is strictly larger than the edge count
of a tree.

Finally, any vertex of degree (d) belongs to a maximal independent
set omitting all (d) neighbors. Thus order minus the independent
domination number is at least the maximum degree, proving row 5323.

Two more arguments use different invariants:

- **5316:** In a connected graph with a vertex of degree at least three, one can meet the Slater degree-sum criterion with at most (lfloor(n+1)/3floor) vertices. If there are enough vertices of degree at least two, include the degree-three vertex; otherwise include all vertices of degree at least two and use the connected graph’s total degree sum. The catalogue hypothesis therefore forces maximum degree two, stronger than subcubic and (K_4)-free.
- **5331–5332:** If at most two adjacency eigenvalues are nonzero, pick any edge (uv). The determinant of the submatrix with rows (u,v,x) and columns (u,v,y) vanishes. It expresses every entry (A_{xy}) as (A_{ux}A_{vy}+A_{vx}A_{uy}). Taking (x=y) shows that the two neighborhoods are disjoint, and the general identity shows all edges form a complete bipartite graph plus isolated vertices. The edgeless case is immediate.
