# Private dense-graph forcing

Let (G) be a simple graph on (n\ge48) vertices. Suppose it has
at least 95% of all possible edges and minimum degree at least
(2\lfloor n/3\rfloor). Form a union-closed family from one
generator per vertex, with one gate unique to the vertex among
those generators and one private coordinate for each edge. Each
generator contains its gate and all the private edges incident to
its vertex. Exterior generators may reuse gates arbitrarily,
but may not use the private edge coordinates.

Then the family has a cardinality-weighted witness. There are no
bounds on the vertex count or the ambient order. The result also
holds when every coordinate is an indivisible nonempty block and
the blocks have arbitrary unequal physical sizes.

## Why the density and minimum degree suffice

Write (S) for the selected vertices. Each private edge is
present just when it meets (S). For (|S|<2\lfloor n/3\rfloor),
every unselected vertex belongs to some wholly unselected edge.
Thus the absent edges recover (S), while the gates recover the
other part of the trace. At larger selection sizes the edge
imbalance is strictly positive, so those traces may be omitted
from the lower bound.

For the remaining ranks, the proof compares the missing edge
count to that of the complete graph. Multiplying the number of
possible gate sets by (2^{|S|}) gives a monotone layer count.
Two-way counting in the Boolean lattice lets the proof compare
the observed rank densities to independent selection at rate
one third. Before truncation that reference has ordinary
imbalance at least ((19/20-8/9)\binom n2) in expectation.
The discarded tail has reference mass at most one percent, so
the remaining imbalance reserves at least (inom n2/25)
times the original total reference mass. Centering the gate
counts at half their full range and completing the square yields
the weighted bound from the same reserve.

The last step is the ambient trace transfer; the ordinary law
also survives conditioning on the presence of a coordinate,
paying for any extra points of its tied block.

These constants are sufficient, not claimed sharp. For instance,
the theorem applies to a complete graph with an arbitrary perfect
matching removed whenever (n\ge48) is even. No ambient family
enumeration is performed.

Lean declarations:
`cardinalityWeighted_generated_private_dense_graph` and
`cardinalityWeighted_generated_tied_private_dense_graph`.
