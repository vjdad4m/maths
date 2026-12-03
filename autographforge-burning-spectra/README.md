# Burning number does not force low-degree graphs

Four implications at [physical rows 5018–5021](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5018-L5021) share the hypothesis
`largest_laplacian_eigenvalue < (5/6) * burning_number`.
Two connected simple graphs give counterexamples.

* **Rows 5019 and 5020:** attach a 211-vertex path to a degree-three
  vertex of the fixed seven-vertex subdivision of K₃,₃. The resulting
  218-vertex graph has maximum degree four. Its Laplacian roots are
  at most 8 and its burning number is at least 11. Thus the hypothesis
  holds but the subcubic conclusion (and any conjunction containing it)
  fails.
* **Row 5021:** the prism on two 224-cycles has degree exactly three,
  so its Laplacian roots are at most 6. Its burning number is at least 8,
  giving the hypothesis despite the graph being cubic.
* **Row 5018:** the 218-vertex graph contains the specified K₃,₃
  subdivision as an induced subgraph. Lean checks the stronger statement
  that it has no straight-line drawing even under the weak requirement
  that only edges with disjoint endpoints must avoid intersecting.
  The classical nonplanarity of a subdivision of K₃,₃ also excludes
  arbitrary embedded arcs; this latter topological step isn't replayed
  in this directory.

The same counting lemma supplies both burning estimates. A height
function changes by at most one along edges. If b+1 vertices have heights
0, 2b+1, 2(2b+1), …, b(2b+1), no ball of radius at most b covers two
of them. A schedule of at most b rounds uses at most b such balls.
For the path use its index; for the prism use cyclic distance along
one cycle from the zero rung.

[The path results](BurningObstructionResults.lean) and
[the prism result](BurningPrism.lean) check in Lean with only
`propext`, `Classical.choice`, and `Quot.sound`.
