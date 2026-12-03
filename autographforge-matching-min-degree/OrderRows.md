# Order, domination, and edge-cover rows

These Lean modules verify the following normalized AutoGraphForge
entries ([5255–5277](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5255-L5277)).

- **5255–5257:** A five-vertex path with two private leaves per vertex
  gives a 15-vertex tree requiring at least five power-domination
  seeds. The five-cycle with a private triangle at each vertex gives
  the Eulerian example, with power-domination number exactly five.
- **5258–5260:** The edge bound follows from the degree sum. A
  bipartite graph has chromatic number at most two and at most its
  order.
- **5262:** Three pentagons whose distinguished vertices form a
  triangle constitute a connected Eulerian graph on 15 vertices,
  with domination number exactly six. Two vertices are needed in
  each pentagon to dominate its four private vertices.
- **5263:** A 20-vertex graph consisting of a four-clique and an
  attached path has sub-total domination number at least eight.
  Every set of size \(s\) has degree sum at most \(2s+5\).
- **5264–5265:** The minimum edge-cover number in any claw-free or
  regular graph with an edge cover is at most \(2n/3\), using the
  bound on unmatched vertices in a maximum matching.
- **5272–5273:** The four-clique plus eight disjoint edges has order
  20 and sub-total domination number at least 12, refuting the
  claims as written without a connectedness hypothesis.
- **5275:** Every finite tree has exactly one fewer edge than vertex.
- **5277:** The Eulerian square chain on \(3t+1\) vertices has
  triameter \(4t\); every \(t\ge4\) violates the proposed implication.

The Lean builds use only standard axioms.

**5261:** Every triangle-free graph on \(n\) vertices satisfies
\(3\chi\le n+4\). For \(n\ge6\), a vertex with at least three
neighbors gives an independent triple. Otherwise a vertex has at least
three non-neighbors, two of which are not adjacent, giving an
independent triple together with the vertex. Remove that triple and
induct; the four-vertex base case is checked by enumerating the 64
possible adjacency masks. A five-vertex graph needs at most one more
color than an induced four-vertex subgraph.
