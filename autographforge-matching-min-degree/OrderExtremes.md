# Extremes of restrained and rainbow domination

This bundle addresses [normalized AutoGraphForge rows 5270–5310](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5270-L5310).

- **5270:** The previously checked nonplanar \(K_{3,3}\) with three
  private leaves at each core vertex has restrained domination number
  exactly 18 on 24 vertices. Every leaf must be selected, and selecting
  the leaves is sufficient. The geometric certificate excludes even
  an independent straight-edge drawing.
- **5276:** A connected cograph has diameter at most two and hence
  triameter at most six. For order three, any distinct triple spans
  at least one edge, reducing its total distance to at most five.
  Together these give the proposed order bound, including small orders.
- **5285:** A four-cycle with a private triangle at each of three
  vertices gives a connected Eulerian graph on ten vertices with
  power-domination number exactly three. It attains \(n+2=4\gamma_P\).
- **5286:** A nonempty regular graph cannot have order four times the
  size of a maximal matching; the exact regular matching edge defect
  forbids equality.
- **5287–5300:** Restrained domination equals the order if and only
  if each edge meets a vertex of degree one, equivalently the graph
  is a forest of stars and isolated vertices. If an edge has two
  endpoints of degree at least two, remove them from the all-vertex
  restrained set. The Lean proofs check bipartiteness, chordality,
  planarity, exclusion of \(K_4\), exclusion of induced \(P_4\),
  and absence of triangles. The planar proof includes a straight-line
  construction with a separate horizontal strip for each star.
- **5301–5310:** If the singleton-label three-rainbow domination number
  equals the order, then the maximum degree is at most two. A vertex
  with three neighbors could otherwise be uncolored while its three
  neighbors carry the three colors. The already checked degree-two
  drawing proves planarity; no graph of maximum degree two contains a
  claw or a four-clique. These implications also use a valid
  construction when set-valued rainbow labels are allowed.

All Lean modules in this bundle use only standard axioms.
