# Private complete multipartite forcing

Take any number of parts, at least two, each with at least four
vertices. Use one generator per vertex, consisting of its own
gate and all incident edges of the complete multipartite graph.
Each edge is a private coordinate: exterior generators can reuse
gates arbitrarily but cannot use edge coordinates. The resulting
union-closed family has a cardinality-weighted witness at any
ambient order. The same theorem allows every coordinate to be
an indivisible block of arbitrary unequal size.

The complete bipartite theorem is the special case of two parts.
The bounds on the part sizes are sufficient, not claimed sharp.

## Proof idea

A part is called active if some vertex in it is not selected.
When at least two parts are active, every unselected vertex
is incident to a missing edge, so the missing edges recover
the selected vertices. When at most one part is active all
private edges are present and the trace contributes nonnegatively.

Fix the set of active parts. The reference selects each vertex
independently with probability one third, then conditions on
each part's fixed active status. The choices remain independent
between parts. Within each part the probability that a given
vertex is unselected is at most (27/40), including zero for
a full part. Thus the expected missing private-edge fraction
is at most ((27/40)^2\le 11/24). The reference ordinary
imbalance is at least one twelfth of the edge count.

Multiplying the actual number of gate patterns by (2^{|S|})
makes it monotone under adding selected vertices. The proof
uses positive covariance on the product, comparing this
inclusion-monotone count against the rank-only score. The
single-part covariance follows from regular incidence between
Boolean layers. The product version follows by conditioning on
one part at a time. The factors (2^{|S|}) cancel the reference
mass's powers of two, so the resulting inequality is exactly
about actual trace counts. A centered square bound gives the
weighted score from the same ordinary reference reserve.

The main Lean declarations are
`cardinalityWeighted_generated_private_multipartite` and
`cardinalityWeighted_generated_tied_private_multipartite`.
