# Normalized row 520: an octahedral incidence counterexample

[Row 520](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L520) is false. Use the connected bipartite graph whose two sides are the six vertices and eight triangular faces of the octahedron. Two vertices are adjacent exactly when the corresponding vertex lies on the corresponding face.

* The edge cover number is eight. Every edge covers just one face, and an explicit choice of eight edges covers all vertices.
* Singleton 3-rainbow domination is exactly six. Color the six octahedron vertices, using the same color on each pair of opposite vertices. Every face sees three different colors. Conversely, an uncolored face of degree three needs every neighbor colored. If some octahedron vertex is uncolored then the four faces incident to it must be colored; any remaining uncolored face adds three colored octahedron vertices, requiring at least seven colored vertices in total. If no faces remain uncolored there are already eight. The upper bound six also refutes the row for the usual set-valued convention.

`RadialRainbow.lean` checks the graph, both exact optima for the singleton convention, and a straight-line planar drawing on integer coordinates. The plane argument certifies all points of each real segment, not only integer samples. The final declaration uses only standard axioms in strict Lean 4.33.1.
