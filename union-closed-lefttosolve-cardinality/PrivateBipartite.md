# Private complete bipartite forcing

Let (a,b\ge 4). Take one generator for each vertex of (K_{a,b}),
one private coordinate for each edge, and one gate for each vertex.
A generator contains its own gate and the private coordinates of all
incident edges. Exterior generators may use the gates freely but
cannot use the private edge coordinates. There is a
cardinality-weighted witness, with no restriction on the number or
size of exterior generators. The result also holds when the
coordinates are disjoint indivisible blocks of arbitrary unequal
sizes and the score uses the physical set sizes.

This applies to systems with no cliques of size three in their
internal intersection graph. The bound of four on the two part
sizes is sufficient, not claimed sharp.

## Proof

If the selected generators have sizes (s,t) in the two parts, the
missing private edges form the rectangle of unselected vertices,
with ((a-s)(b-t)) entries. When neither part is fully selected, the
rectangle recovers both selected sets. All other traces contain every
private edge and contribute nonnegatively.

Adding a selected vertex can identify at most two gate patterns.
Multiplying the gate-pattern count by (2^{s+t}) makes it increasing
under inclusion. Averaging over subsets of the same size preserves
monotonicity in each part. The product-rank covariance inequality
then compares the observed score to the reference where each vertex
is selected independently with probability (1/3), conditioned on
neither part being fully selected.

Write (P=ab), (M=(3^a-1)(3^b-1)), and (D=P-2(a-s)(b-t)).
The unnormalized ordinary reference moment is at least (PM/12).
With (A=3^{a-1}), (B=3^{b-1}), the needed estimate reduces to
(11(3A-1)(3B-1)-96AB=3(A-11)(B-11)-352\ge 0).
Set (n=a+b). Centering the gate count at (n/2) and completing the
square gives the bound (4(P+1+n)D-4P-n^2) on eight times the
weighted score. The reference moment is nonnegative by (2n\le P)
and (P\ge16).
The same ordinary law applies after conditioning on the presence of
any one coordinate, which accounts for the additional points in the
tied blocks.

Lean declarations:
`cardinalityWeighted_generated_private_bipartite` and
`cardinalityWeighted_generated_tied_private_bipartite`.
